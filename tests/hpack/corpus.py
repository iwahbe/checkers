"""Replay the public http2jp/hpack-test-case stories against a built decoder."""
import json
import subprocess
import sys
from pathlib import Path


def replay(program, path):
    commands, expected = [], []
    for number, case in enumerate(json.loads(path.read_bytes())["cases"]):
        assert case["seqno"] == number, (path, number)
        if case.get("header_table_size") is not None:
            commands.append(f"+{case['header_table_size']:08x}")
        commands.append(case["wire"])
        lines = []
        for header in case["headers"]:
            (name, value), = header.items()
            lines.append(name.encode().hex() + " " + value.encode().hex())
        expected.append("\n".join([*lines, ".", ""]))
    proc = subprocess.run([program], input="\n".join(commands) + "\n",
                          capture_output=True, text=True, timeout=90)
    offset = 0
    for number, block in enumerate(expected):
        if not proc.stdout.startswith(block, offset):
            raise ValueError(f"{path} block {number}: output mismatch; {proc.stderr.strip()}")
        offset += len(block)
    if proc.returncode or offset != len(proc.stdout):
        raise ValueError(f"{path}: unexpected trailing output or exit {proc.returncode}: {proc.stderr}")
    return len(expected)


if __name__ == "__main__":
    program, corpus = sys.argv[1:]
    stories = sorted(p for p in Path(corpus).glob("*/story_*.json") if p.parent.name != "raw-data")
    if not stories:
        sys.exit("no encoded stories found")
    count = sum(replay(program, path) for path in stories)
    print(f"{len(stories)} stories, {count} blocks")
