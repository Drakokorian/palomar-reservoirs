# A normal limit for permutation reservoirs

**Daniel Cahill** · [Preprint](https://hexagonmath.org/2612.12304v1) · [Statement](Challenge.lean) · [Proof](Solution.lean)

For a uniformly random permutation, the number of reservoirs, centered by its mean and divided by its standard deviation, converges in distribution to a standard Gaussian.

## What the proof covers

Reservoirs are maximal runs of columns with a taller column on each side. The standard deviation is positive from length three. The values used for smaller lengths do not affect the limit. The compared claims include the exact uniform weighting and the variance normalization.

- `Reservoir.conjecture` — Weak convergence to the standard Gaussian
- `Reservoir.atLength` — Law with the second central moment in the denominator under the square root
- `Reservoir.cardPerm` — Cardinality of the permutation sample space
- `Reservoir.varPositive` — Positive variance from length three

## Proof outline

An insertion bijection on permutations yields the generating-function recurrence. The proof controls the first two moments, bounds the generating function near one and uses Lévy’s continuity theorem on characteristic functions.

## Sources and earlier work

- [Counting Reservoirs in Permutations](https://arxiv.org/abs/2612.43688v1). Theorem 1 gives the recurrence. Remark 1 conjectures the normal limit after evidence through 28 moments.
- [Reservoirs in Permutations](https://doi.org/10.47443/dml.2026.111). Earlier work on the mean.
- [Two marked bijections for permutation reservoirs](https://worldresearchstate.com/research/papers/WRS-P007699/v/1/). Bijections for aggregate identities.
- [Earlier Lean work](https://hexagonmath.org/src/2612.12304v1). The original Lean 4.37.1 files are combined into one module with explicit public imports and scoped sections. The theorem statements retain the original definitions.

## Reproduction

Lean 4.37.1 with Mathlib at 58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf. Use the pinned toolchain and committed Lake manifest. With Lean installed, run the following from the repository root on Linux with bubblewrap available.

```sh
lake build
lake comparator --config comparator.json
```

The theorem statements in `Challenge.lean` use deliberate proof placeholders. It imports no project code. The separate `Solution.lean` supplies complete proofs and prints their axiom dependencies. The permitted axioms are propositional extensionality, classical choice and quotient soundness.

Local builds and Comparator checks passed with the Lean and Nanoda kernels on macOS, where the Linux sandbox was unavailable. The [Comparator configuration](comparator.json) lists the claims being compared. Local checks do not constitute Palomar registration.

## Authorship and licence

The preprint credits OpenAI GPT-6.2 Astra and GPT-6.3 Astra for research, proof development, Lean formalization, verification and writing. OpenAI Codex (GPT-6) packaged the proof for Lean 4.37.1, prepared the standalone statement and ran local checks. Daniel Cahill directed the research. No independent human peer review or priority determination is claimed.

[MIT](LICENSE), copyright 2026 Daniel Cahill. Cited works and dependencies retain their own licences.
