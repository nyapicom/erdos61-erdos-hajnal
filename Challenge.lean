module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Erdős Problem 61: the Erdős–Hajnal bound `exp(c √log n)`

Erdős and Hajnal (*Ramsey-type theorems*, Discrete Appl. Math. 25 (1989), 37–52) proved that for
every graph `H` there is `c > 0` such that every graph on `n` vertices with no induced copy of `H`
has a clique or an independent set of size at least `exp(c √(log n))` (erdosproblems.com/61).

The statement is `Erdos61.erdos_61.variants.erha89` of google-deepmind/formal-conjectures, with
that repository's `Erdos61.IsErdosHajnalLowerBound` repeated below so that it depends on Mathlib
only.
-/

@[expose] public section

open Filter SimpleGraph Real

namespace Erdos61EH

/-- `f` is an Erdős–Hajnal lower bound for `H`: for all large `n`, every graph on `Fin n` with
no induced copy of `H` has a clique or an independent set of size at least `f n`. -/
def IsErdosHajnalLowerBound {α : Type*} [Fintype α] [DecidableEq α]
  (H : SimpleGraph α) (f : ℕ → ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n),
    (¬∃ g : α ↪ Fin n, H = G.comap g) → G.indepNum ≥ f n ∨ G.cliqueNum ≥ f n

/-- **Erdős–Hajnal (1989).** For every graph `H` there is `c > 0` such that `exp(c √(log n))` is
an Erdős–Hajnal lower bound for `H`. -/
theorem erha89 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H (fun n : ℕ => exp (c * sqrt (log n))) := by
  sorry

end Erdos61EH
