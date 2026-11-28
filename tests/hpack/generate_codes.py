"""Regenerate the Checkers decoding automaton and encoding codewords from RFC 7541 Appendix B."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUTPUT = HERE.parents[1] / "stdlib" / "http" / "hpack"


def load_tree():
    nodes = [{}]
    entries = [s.split() for s in (HERE / "rfc7541-huffman.txt").read_text().splitlines()
               if s and not s.startswith("#")]
    if len(entries) != 257:
        raise ValueError("expected 256 octets and EOS")
    for expected, (symbol, hex_code, width) in enumerate(entries):
        bits = f"{int(hex_code, 16):0{int(width)}b}"
        if int(symbol) != expected or len(bits) != int(width):
            raise ValueError(f"invalid RFC row for {symbol}")
        node = 0
        for index, bit in enumerate(bits):
            if node >= 256:
                raise ValueError("an existing codeword is a prefix")
            if index == len(bits) - 1:
                if bit in nodes[node]:
                    raise ValueError("duplicate codeword or prefix")
                nodes[node][bit] = 256 + expected
            else:
                if bit not in nodes[node]:
                    nodes[node][bit] = len(nodes)
                    nodes.append({})
                node = nodes[node][bit]
    if len(nodes) != 256 or any(len(children) != 2 for children in nodes):
        raise ValueError("incomplete Huffman tree")
    return nodes


def packed(name, values):
    rows = ['b"' + ''.join(f'\\x{v:02x}' for v in values[i:i + 24]) + '"'
            for i in range(0, len(values), 24)]
    return 'let ' + name + ' = ' + ' ++ '.join(rows)


def generate():
    nodes = load_tree()
    edges = [node[bit] for node in nodes for bit in "01"]
    padding = [0]
    for _ in range(7):
        padding.append(nodes[padding[-1]]["1"])
    return '\n'.join([
        '# Generated from RFC 7541 Appendix B by generate_codes.py.',
        '# Two edges per node. Tag 0 branches, 1 emits an octet, 2 means EOS.',
        'module std.http.hpack.codes', '', packed('TAG', [e // 256 for e in edges]), '',
        packed('VALUE', [e % 256 for e in edges]), '',
        'export fn edge node bit -> r : node~U8, bit~Nat, bit <= 1, r~(U8, U8)',
        '    let i = node * 2 + bit', '    (TAG[i], VALUE[i])', '',
        '# Root or a prefix of EOS of at most seven one bits.',
        'export fn padded node -> b : node~U8, b~Bool',
        '    ' + ' or '.join(f'node == {n}' for n in padding), ''])


def generate_words():
    rows = [line.split() for line in (HERE / 'rfc7541-huffman.txt').read_text().splitlines()
            if line and not line.startswith('#')]
    source = [
        '# Generated from the octet rows of RFC 7541 Appendix B.',
        'module std.http.hpack.words', '', 'import std.http.hpack.bits (Bit)', 'import std.http.hpack.codes', '',
        '# Exactly one leaf is reached, on the final bit, emitting symbol.',
        'export transparent fn leaf node xs -> symbol : node~U8, xs~List Bit, symbol~Nat',
        '    match xs',
        '        []        -> 256',
        '        b :: rest ->',
        '            let (tag, v) = codes.edge node b',
        '            if tag == 0 then leaf v rest else if tag == 1 and rest == [] then v else 256',
        '',
        'export transparent fn spells node xs symbol -> ok : node~U8, xs~List Bit, symbol~U8, ok~Bool',
        '    leaf node xs == symbol',
        '',
        'export fn word symbol -> xs : symbol~U8, xs~List Bit, spells 0 xs symbol',
        '    match symbol',
    ]
    for i, h, w in rows[:256]:
        bits = ', '.join(f"{int(h, 16):0{int(w)}b}")
        pattern = i if i != '255' else '_'
        source.extend([f"        {pattern:<3} ->",
                       f"            have leaf 0 [{bits}] == {i}", f"            [{bits}]"])
    return '\n'.join(source) + '\n'


if __name__ == '__main__':
    (OUTPUT / 'codes.ck').write_text(generate())
    (OUTPUT / 'words.ck').write_text(generate_words())
