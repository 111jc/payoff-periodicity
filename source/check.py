"""Independent integer backward induction and regeneration of the Lean witness.

Python 3.10+; only the standard library. The four columns are AA, AF, FA, FF.
The row is ordered by the identity of the player to move, then the responder.
"""
from argparse import ArgumentParser
from itertools import combinations
from pathlib import Path


def next_row(moves, rows):
    h = len(rows)
    offers = [[] for _ in range(4)]
    for s in moves:
        if s > h:
            break
        for i, child in zip(range(4), (rows[h-s][j] for j in (0, 2, 1, 3))):
            offers[i].append((s + child[1], child[0]))
    result = []
    for i, options in enumerate(offers):
        if not options:
            result.append((0, 0))
            continue
        own = max(p[0] for p in options)
        others = [p[1] for p in options if p[0] == own]
        result.append((own, (max if i >= 2 else min)(others)))
    return tuple(result)


def diff(row):
    return tuple(x-y for x, y in zip(row[3], row[0]))


def cycle(moves):
    M = moves[-1]
    rows = []
    consecutive = 0
    for h in range(4*M*M + 4*M + 100):
        row = next_row(moves, rows)
        rows.append(row)
        if h < 2*M:
            continue
        ok = all(x == u+M and y == v+M for (x, y), (u, v) in zip(row, rows[h-2*M]))
        consecutive = consecutive+1 if ok else 0
        if consecutive == M:
            start = h-2*M-M+1
            ds = [diff(t) for t in rows]
            onset = 1 + max((i for i in range(start) if ds[i] != ds[i+2*M]), default=-1)
            word = ds[start:start+2*M]
            period = next(p for p in range(1, 2*M+1)
                          if all(word[i] == word[(i+p) % (2*M)] for i in range(2*M)))
            return rows, (start, onset, period)
    raise RuntimeError(f"no translation certificate within the search budget for {moves}")


def certificate():
    moves = (2, 23, 25)
    rows = []
    packed = []
    for h in range(1105):
        row = next_row(moves, rows)
        rows.append(row)
        numbers = []
        for x, y in row:
            z, r = 2*x + 1-h, h-x-y
            assert 0 <= z <= 27 and r in (0, 1)
            numbers.append(2*z+r)
        packed.append(sum(v*64**i for i, v in enumerate(numbers)))
    chunks = []
    for i in range(0, len(packed), 32):
        payload = sum(v << (24*j) for j, v in enumerate(packed[i:i+32]))
        chunks.append(f"  | {i//32} => 0x{payload:x}")
    return ("import Std\n\nnamespace PayoffPeriod.Data\n\n"
            "/-- Candidate rows from independent Python backward induction. The Lean\n"
            "    certificate checks every row against the literal game recurrence. -/\n"
            "private def chunk : Nat → Nat\n" + "\n".join(chunks) + "\n  | _ => 0\n\n"
            "def packed (n : Nat) := (chunk (n/32) >>> (24*(n%32))) % 16777216\n"
            "\nend PayoffPeriod.Data\n")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--write-certificate", action="store_true")
    args = ap.parse_args()
    target = Path(__file__).with_name("PayoffData.lean")
    if args.write_certificate:
        target.write_text(certificate(), encoding="utf-8")
        return
    if target.read_text(encoding="utf-8") != certificate():
        raise AssertionError("regenerated payoff table differs from the Lean witness")
    print("Exact regeneration of the 1,105-row Lean input: passed.")
    covers = 0
    maximum = (-1, ())
    for k in range(1, 13):
        for moves in combinations(range(1, 13), k):
            _, (_, onset, _) = cycle(moves)
            covers += 1
            if onset > maximum[0]:
                maximum = onset, moves
    print(f"All {covers} nonempty subsets of 1..12 admitted the 2M window certificate.")
    print(f"Largest exact FF-AA preperiod in that census: {maximum[0]}, e.g. {maximum[1]}.")
    print("M,common_affine_onset,FF_minus_AA_onset,least_FF_minus_AA_period")
    for M in range(7, 102, 2):
        rows, (affine, onset, least) = cycle((2, M-2, M))
        if onset != 2*M*M-9*M+5 or least != 2*M:
            raise AssertionError((M, onset, least))
        print(f"{M},{affine},{onset},{least}")
        if M == 25:
            for n in (1029, 1030, 1054, 1079, 1080, 1104):
                print(f"# h={n} AA={rows[n][0]} FF={rows[n][3]}")


if __name__ == "__main__":
    main()
