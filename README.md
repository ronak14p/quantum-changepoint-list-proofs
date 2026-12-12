# Verification packet

Read [PROOF.md](PROOF.md) for the two statements, hypotheses, derivations and classical comparison. [PRIOR.md](PRIOR.md) records the candidate choice, closest results and limits of the novelty search. The central result gives an exact uniform list size for a single quantum change point. General finite-length optimality remains open here. This packet has no independent review or priority certification.

## Offline replay

Use Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) on PATH and a built mathlib checkout at 0df444a360eaa60ab8c11dca51a86af692955474 with dependencies. Set PACKAGES to the existing directory containing mathlib and its sibling dependencies, or provide a validated LEAN_PATH. The former option checks the mathlib commit. Python uses the standard library only, tested on 3.14.8. From this directory run

```sh
sha256sum -c SHA256SUMS
PACKAGES=/path/to/.lake/packages ./replay.sh
```

The replay compiles sequentially with one Lean worker into a new temporary subdirectory, checks the axiom inventory, then runs the exact examples. It neither fetches packages nor invokes Lake. Compare with [REPLAY.txt](REPLAY.txt). A measured clean build on the original machine peaked at 2,175,028 KiB child RSS. The prebuilt toolchain and dependencies are trusted. No compiled local objects are needed.

## Checked statements

| Module | What the Lean kernel checks |
| --- | --- |
| Pattern | slot monotonicity, crossing counts, finite clipped-gap law for every lag through the clipping point |
| Width | translated finite sparse atoms, exact endpoint normalization, masking, subcritical thinning and orthogonality |
| Bound | Cauchy obstruction for the generated cone, finite mass formula, necessity for all lengths including overlap one |
| Window | from the real quadratic tests, for any finite reports, the sum and maximum error bounds and impossibility at zero error |
| Realization | equivalence to explicit finite real amplitudes with bounded row supports, all_lengths, one, zero, and product_tests |
| Audit | 15 transitive axiom inventories, checked by replay.sh against propext, Classical.choice and Quot.sound |

Width uses only upper-triangular entries interpreted symmetrically. Its atom, add, nonnegative scale and restricted equality constructors are a finite inductive presentation. Realizes explicitly quantifies a finite outcome count and lists. The index n=0 is a harmless extra empty instance. Tests abstracts real matrix elements of effects on binary words. ProductTests adds site-factorized probabilities and a positive minor test. The formal theorems contain no assumption of sparsity for the target Gram except on the necessity side.

**Outside Lean.** The tensor-product overlap calculation, Hilbert-space interpretation of the amplitude model, physical implication from PPT to Tests, refinement of separable operators, classical comparison, eventual ceiling corollary and compressed enumeration are proved in writing. No Lean theorem here constructs a complex Hilbert-space POVM directly. No circuit depth, experimental practicality, optimal restricted error rate or priority is claimed.

## Independent arithmetic

Run `python3 check.py` to verify [certificate.json](certificate.json) and all other examples, or `python3 check.py --emit` to regenerate the certificate. Each entry is a zero-based label support and a rational weight multiplying its incidence outer product. The checker constructs rows using left endpoints, checks each Gram entry and tests completeness in orthogonalized coordinates with denominators cleared. It checks missing-tail and fixed-cut mutations and a short-length counterexample to the stronger finite-size interpretation. The one binary64 comparison illustrates rounding only. All decisive checks use exact arithmetic. The theorem uses no numerical inference.
