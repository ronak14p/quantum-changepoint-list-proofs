"""Exact independent finite checks, with no optimized-mode assertions."""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys


def require(value, msg):
    if not value:
        raise ValueError(msg)


def patterns(n, k, *, tail=True, all_cuts=True):
    # Left endpoints, in contrast to the reflected anchors used in Lean.
    r = Q(k - 1, k + 1)
    cuts = range(1, k) if all_cuts else [1]
    out = defaultdict(Q)
    for h in range(n + int(tail)):
        weight = r**h * (1 - r if h < n else 1) / (k * len(cuts))
        for j in cuts:
            offsets = [a if a < j else a + h for a in range(k)]
            for start in range(-offsets[-1], n):
                labels = tuple(start + a for a in offsets if 0 <= start + a < n)
                if labels:
                    out[labels] += weight
    return out


def attenuate(rows, q):
    # Split a row by each possible maximal run of uncut edges in its support.
    out = defaultdict(Q)
    for labels, w in rows.items():
        for a, i in enumerate(labels):
            for b in range(a, len(labels)):
                j = labels[b]
                left = 1 - q**(i - labels[a-1]) if a else 1
                right = 1 - q**(labels[b+1] - j) if b+1 < len(labels) else 1
                mass = w * left * right * q**(j-i)
                if mass:
                    out[labels[a:b+1]] += mass
    return out


def verify(n, k, r, rows):
    gram = [[Q(0) for _ in range(n)] for _ in range(n)]
    for labels, w in rows.items():
        require(0 < len(labels) <= k and tuple(sorted(set(labels))) == labels
                and 0 <= labels[0] <= labels[-1] < n and w > 0, "invalid support or weight")
        for i, j in product(labels, repeat=2):
            gram[i][j] += w
    require(all(gram[i][j] == r**abs(i-j) for i, j in product(range(n), repeat=2)),
            "Gram mismatch")
    # On the orthonormal innovation basis psi_0, (psi_i-r psi_(i-1))/sqrt(1-r^2),
    # verify completeness, clearing the normalization radicals.
    for i in range(n):
        for j in range(i+1):
            a = gram[i][j]
            if i:
                a -= r * gram[i-1][j]
            if j:
                a -= r * gram[i][j-1]
            if i and j:
                a += r*r * gram[i-1][j-1]
            require(a == ((1 if i == 0 else 1-r*r) if i == j else 0), "completeness")


def mass(n, r):
    return n + 2 * sum((n-d) * r**d for d in range(1, n))


def certificate():
    return {"n": 8, "k": 3, "overlap": "1/2",
            "incidence_weights": [[list(s), str(w)] for s, w in sorted(patterns(8, 3).items())]}


def main():
    path = Path(__file__).with_name("certificate.json")
    if sys.argv[1:] == ["--emit"]:
        path.write_text(json.dumps(certificate(), separators=(",", ":")) + "\n")
    data = json.loads(path.read_text())
    require(data == certificate(), "certificate drift")
    verify(data["n"], data["k"], Q(data["overlap"]),
           {tuple(s): Q(w) for s, w in data["incidence_weights"]})
    print("Certificate n=8 k=3 r=1/2:", len(data["incidence_weights"]), "weighted supports")
    total = 0
    for n in (1, 2, 3, 4, 6, 8, 11, 17):
        verify(n, 1, Q(0), {(i,): Q(1) for i in range(n)})
        total += 1
        for k in (2, 3, 4, 5, 6, 7, 10):
            b = Q(k-1, k+1)
            base = patterns(n, k)
            for q in (Q(0), Q(2, 5), Q(19, 20), Q(1)):
                r = b*q
                verify(n, k, r, base if q == 1 else attenuate(base, q))
                require((1-r)**2 * mass(n,r) == n*(1-r)*(1+r) - 2*r*(1-r**n), "mass")
                total += 1
    print(total, "exact Gram and completeness tests passed")
    for mutation in ({"tail": False}, {"all_cuts": False}):
        try:
            verify(9, 5, Q(2, 3), patterns(9, 5, **mutation))
        except ValueError as e:
            require(str(e) == "Gram mismatch", "unexpected failure")
        else:
            raise ValueError("mutant escaped")
    print("Rejected missing tail and fixed cut")
    require(mass(8, Q(1, 4)) - 8 > Q(8*2, 8-3+1), "old sufficient bound")
    require(mass(53, Q(51,100)) > 53*3, "strict finite converse")
    verify(3, 2, Q(1, 2), {(0, 1): Q(1, 2), (1, 2): Q(1, 2), (0, 2): Q(1, 4),
                           (0,): Q(1, 4), (2,): Q(1, 4)})
    print("Checked JLRS sufficient-test miss, above-threshold failure and short-length exception")
    near = Q(1, 2) + Q(1, 10**20)
    require(float(near) == float(Q(1, 2)) and 4*near > 2, "binary64 trap")
    n = 10**20
    require(n * ((1+near) - 3*(1-near)) * (1-near) > 2*near, "large-n witness")
    print("Binary64 conflates 1/2 and 1/2 + 10^-20. Exact converse separates them at n=10^20.")


if __name__ == "__main__":
    main()
