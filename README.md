# Finitistic Dimension Realisation by Two-Sided-Basic Indecomposable Bimodules

Lean 4 and Mathlib formalization resolving MathOverflow question 320543
(*Finitistic dimension via a bimodule*, posed by Mare on January 10, 2019;
<https://mathoverflow.net/questions/320543>) in the negative over every field.

## Summary

For integers `d_1, d_2, q_1, q_2 >= 1` and any field `k`, `Mathoverflow320543.lean`
constructs the connected split-basic radical-square-zero bound quiver algebra
`ChainAlg k d_1 d_2 q_1 q_2` of dimension `2 * (d_1 + d_2) + 3 + q_1 + q_2` on
`d_1 + d_2 + 2` vertices, proves opposite-algebra duality
`(ChainAlg k d_1 d_2 q_1 q_2)^op ~= ChainAlg k d_2 d_1 q_2 q_1`, and shows that
its little and big finitistic dimensions equal `d_1` on the left and `d_2` on the
right (`chainAlg_finitisticDimension`).

Classifying all left modules of finite projective dimension of arbitrary cardinality
into `2 * d_1 + d_2 + 4` pairwise non-isomorphic finite-dimensional indecomposables
when `d_1 >= 2` (`chainAlg_finPd_classification`), the formalization establishes:

- For `d_1, d_2 >= 2` and `q_1, q_2 >= 1`, an indecomposable two-sided-basic
  `(A, A)`-bimodule realising `(findim A, findim A^op)` as `(pd_A W, pd_{A^op} W)`
  exists if and only if `q_1 = q_2` (`chainAlg_direct_realising_iff`), and one with
  `(pd_{A^op} W, pd_A W) = (findim A, findim A^op)` exists if and only if
  `d_1 = d_2` and `q_1 = q_2` (`chainAlg_cross_realising_iff`).
- Over every field `k`, the `14`-dimensional algebra `ChainAlg k 2 2 2 1` has
  little and big finitistic dimensions equal to `2` on both sides and admits no
  indecomposable two-sided-basic realising bimodule under either pairing
  (`minimalWitness_counterexample`, `not_every_connected_basic_algebra_realises`).
- For `d_1, d_2, q >= 2`, every direct-paired realising bimodule over
  `ChainAlg k d_1 d_2 q q` (including the self-opposite case `d_1 = d_2`) has
  dimension `1 + q`, is indecomposable on each side, and is neither faithful nor a
  generalised tilting module on either side (`chainAlg_corner_rigidity`).
- Sharpness of all hypotheses: the regular bimodule for `findim A = findim A^op = 0`
  (`regularBimodule_realises_zero`), a `(2 + q_1 + q_2)`-dimensional decomposable
  two-sided-basic realiser (`decomposableRealiser_exists`), a
  `(1 + q_1) * (1 + q_2)`-dimensional indecomposable non-basic tensor realiser
  (`rickardTensorRealiser_exists`), and a `(10 + q_1 + q_2)`-dimensional
  indecomposable two-sided-basic bridge bimodule over `ChainAlg k 1 1 q_1 q_2` for
  all `q_1, q_2 >= 1` (`thresholdOne_bridgeBimodule_exists`).

## Layout

- `Mathoverflow320543.lean`: self-contained definitions and proofs (no `sorry`,
  standard axioms `propext`, `Classical.choice`, `Quot.sound`).
- `Challenge.lean`, `Solution.lean`, `comparator.json`: standalone theorem
  interface and kernel verification configuration for the 19 exported theorems.
- `paper/mathoverflow_320543.tex`, `paper/mathoverflow_320543.pdf`: companion
  mathematical exposition.
- `formalization.yaml`: Palomar `v0.4` formalization metadata
  (<https://submit.palomar-registry.org/>).

## Building

Requires Lean `v4.35.0-rc2` (`lean-toolchain`):

```sh
lake exe cache get
lake build
```

## License

Apache-2.0 (`LICENSE`).
