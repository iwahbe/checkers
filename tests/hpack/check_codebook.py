"""Check every Appendix B symbol at every bit alignment through the CLI."""
import subprocess
import sys
from pathlib import Path

from generate_codes import HERE


def check(program):
    rows = (HERE / "rfc7541-huffman.txt").read_text().splitlines()
    words = {int(i): f"{int(h, 16):0{int(w)}b}"
             for i, h, w in (line.split() for line in rows if not line.startswith("#"))}
    frames, expected = [], []
    # The code for 'a' is five bits; eight prefix lengths cover every offset.
    for count in range(8):
        for sym in range(256):
            raw = b"a" * count + bytes([sym])
            bits = "".join(words[b] for b in raw)
            bits += "1" * (-len(bits) % 8)
            encoded = int(bits, 2).to_bytes(len(bits) // 8, "big")
            # Literal without indexing, indexed name 1 (:authority).
            wire = bytes([1, 128 + len(encoded)]) + encoded
            frames.append(wire.hex())
            expected.append(b":authority".hex() + " " + raw.hex() + "\n.\n")
        eos = words[ord("a")] * count + words[256]
        eos += "1" * (-len(eos) % 8)
        encoded = int(eos, 2).to_bytes(len(eos) // 8, "big")
        wire = bytes([1, 128 + len(encoded)]) + encoded
        proc = subprocess.run([program], input=wire.hex() + "\n", text=True, capture_output=True, timeout=10)
        if proc.returncode != 1 or "EndOfStreamSymbol" not in proc.stderr:
            raise ValueError(f"EOS accepted or wrong diagnostic at alignment {5 * count % 8}")
    run = subprocess.run([program], input="\n".join(frames) + "\n", capture_output=True,
                         text=True, check=True, timeout=60)
    if run.stdout != "".join(expected):
        raise ValueError("RFC codebook replay mismatch")
    print("257 symbols checked at all 8 bit alignments")


if __name__ == "__main__":
    check(str(Path(sys.argv[1]).resolve()))
