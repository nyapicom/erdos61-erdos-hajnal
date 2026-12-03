# The Erdős–Hajnal bound exp(c √log n) (Erdős Problem 61)

[![CI](https://github.com/nyapicom/erdos61-erdos-hajnal/actions/workflows/ci.yml/badge.svg)](https://github.com/nyapicom/erdos61-erdos-hajnal/actions/workflows/ci.yml)

A Lean 4 + Mathlib proof of the theorem of Erdős and Hajnal (*Ramsey-type theorems*, Discrete Appl.
Math. 25 (1989), 37–52): for every graph `H` there is `c > 0` such that, for all large `n`, every
graph on `n` vertices with no induced copy of `H` has a clique or an independent set of size at
least

```text
exp(c √(log n))
```

| Lean | Statement | Source |
|---|---|---|
| `Erdos61EH.erha89` | the bound above, for every finite `H` | Erdős, Hajnal, *Discrete Appl. Math.* (1989) |

The statement is `erdos_61.variants.erha89` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/61.lean),
with that repository's `IsErdosHajnalLowerBound` repeated in `Challenge.lean` so that the statement
depends on Mathlib only.

## Files

- `Challenge.lean`: the definition (`IsErdosHajnalLowerBound`) and the statement, with `sorry`.
- `Solution.lean`: the same statement, proved.
- `Erdos61EH/Lemmas.lean`: the lemmas (bipartite lemma, density recursion, Turán-type bound and
  the numerical bound).
- `comparator.json`: the declarations that `lake comparator` checks between Challenge and Solution.
- `formalization.yaml`: provenance, sources, automation and fidelity notes.

## Proof outline

The argument follows Fox and Sudakov (*Induced Ramsey-type theorems*, Adv. Math. 219 (2008),
arXiv:0706.4112, §2), ending with a Turán-type bound instead of the Erdős–Szemerédi theorem.
Densities count ordered pairs: `pairs G S = #{(x, y) ∈ S × S | G.Adj x y}`.

1. **Bipartite lemma.** If `G` has no induced `H` (`k ≥ 2` vertices) inside `S`, there are
   disjoint `A, B ⊆ S` with `|A|, |B| ≥ ε^(k-1)|S|/k` such that every vertex of `A` has at most
   `ε|B|` neighbours in `B` in `G`, or in the complement of `G` (greedy embedding of `H`, with a
   pigeonhole step when it fails).
2. **Density recursion.** `DensityProp ε₁ ε₂ δ` says every `S` has a subset of size `≥ δ|S|` of
   density `≤ ε₁` in `G` or `≤ ε₂` in its complement. From the bipartite lemma,
   `DensityProp (3ε₁/2) ε₂ δ₁ ∧ DensityProp ε₁ (3ε₂/2) δ₂` gives
   `DensityProp ε₁ ε₂ ((min ε₁ ε₂ / 4)^k / k · min δ₁ δ₂)`; iterating from
   `DensityProp ε₁ ε₂ 1` (`ε₁ + ε₂ ≥ 1`) gives `DensityProp ε ε (((ε/4)^k/k)^(2M))` for
   `ε = (2/3)^M`.
3. **Turán-type bound.** A set `T` of density `≤ ε` has an independent set of size at least
   `min(|T|/4, 1/(8ε))`.
4. **Numerics.** With `M = ⌈√(log n)/(2k)⌉` the resulting clique or independent set has size at
   least `exp(√(log n)/(10k))` for large `n`. For `k ≤ 1` the hypothesis is never satisfied.

## Provenance

Written by Claude Opus 5.5 (Anthropic), as an agent in Claude Code, while dogfooding Aquifer,
a store of Lean-verified results for AI provers; the repository is maintained by nyapicom.
See `formalization.yaml` for details. No human has reviewed the proof mathematically; Lean's kernel
checks it, and Comparator checks that the solution proves exactly the statement of
`Challenge.lean` with the standard axioms only.

## Building

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh   # Linux with bubblewrap
```

Lean `v4.36.0`, Mathlib `v4.36.0`. The layout and checks come from
[PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). Submission form:
https://submit.palomar-registry.org/

## License

Apache-2.0 (see `LICENSE`).
