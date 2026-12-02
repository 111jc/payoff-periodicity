"""Independent checks with named players and with arbitrary equilibrium ties."""
import re
from itertools import product
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def named_game(moves, limit, alice_friendly, bob_friendly):
    # Both tables store (Alice's receipts, Bob's receipts), including on Bob's turn.
    history = [[], []]
    for h in range(limit + 1):
        for turn, friendly in enumerate((alice_friendly, bob_friendly)):
            choices = []
            for s in moves:
                if s <= h:
                    x, y = history[1-turn][h-s]
                    choices.append((x+s, y) if turn == 0 else (x, y+s))
            def order(pair):
                return pair[turn], pair[1-turn] * (1 if friendly else -1)
            history[turn].append(max(choices, key=order, default=(0, 0)))
    return history[0]


def verify_witness():
    source = Path(__file__).with_name("PayoffData.lean").read_text(encoding="utf-8")
    chunks = {int(i): int(v, 16) for i, v in re.findall(r"\| (\d+) => 0x([a-f0-9]+)", source)}
    require(len(chunks) == 35, "unexpected number of certificate chunks")
    fixed = {}
    for slot, (fa, fb) in enumerate(product((False, True), repeat=2)):
        vals = named_game((2, 23, 25), 1104, fa, fb)
        for n, pair in enumerate(vals):
            digit = chunks[n//32] >> (24*(n%32)+6*slot) & 63
            x = (n+digit//2-1)//2
            require(pair == (x, n-x-digit%2), f"packed row mismatch at {n}, slot {slot}")
        fixed[fa, fb] = vals
    def difference(n):
        return tuple(f-a for f,a in zip(fixed[True, True][n], fixed[False, False][n]))
    for h in range(1030, 1080):
        word = (0,1) if h%50 in range(4,25,2) else (1,0) if h%50 in range(29,50,2) else (0,0)
        require(word == difference(h), f"published cyclic word fails at {h}")
    require(difference(1029) == (0,0) and difference(1079) == (1,0), "onset mismatch")
    print("1,105 heaps x four fixed profiles: all 4,420 named-player payoffs match the supplied certificate.")
    return fixed


def verify_unrestricted_ties():
    cases = outcomes = 0
    for mask in range(1, 256):
        S = tuple(i+1 for i in range(8) if mask & (1 << i))
        equilibrium = []
        for h in range(65):
            legal = tuple(s for s in S if s <= h)
            # Each action's child continuation can select its ties independently.
            lists = [{(s+y, x) for x, y in equilibrium[h-s]} for s in legal]
            if lists:
                threshold = max(min(x for x,y in ds) for ds in lists)
                result = {(x,y) for ds in lists for x,y in ds if x >= threshold}
            else:
                result = {(0,0)}
            if h <= 10 and lists:
                direct = set()
                for choices in product(*lists):
                    best = max(x for x,y in choices)
                    direct.update(p for p in choices if p[0] == best)
                require(result == direct, "tie enumeration disagreement")
            equilibrium.append(result)
            for x,y in result:
                C = min(S)-1
                L = max(legal, default=0)
                require(0 <= h-x-y <= C and h <= 2*x+C and h <= 2*y+C+L, "guarantee failed")
                outcomes += 1
            cases += 1
    print(f"Arbitrary ties: both payoff guarantees hold for {outcomes} outcomes in {cases} set/heap cases.")


def verify_scaled(base):
    for k in (2, 3, 5, 8):
        for (fa, fb), vals in base.items():
            scaled = named_game((2*k,23*k,25*k), 1105*k-1, fa, fb)
            for i, pair in enumerate(scaled):
                x,y = vals[i//k]
                require(pair == (k*x,k*y), f"dilation failed at heap {i}, scale {k}")
    print("Named-player block dilation checked separately at factors 2, 3, 5 and 8.")


if __name__ == "__main__":
    base = verify_witness()
    verify_unrestricted_ties()
    verify_scaled(base)
