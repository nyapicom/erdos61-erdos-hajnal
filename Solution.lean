module

public import Erdos61EH

/-!
# Proof of the statement in `Challenge.lean`

For `H` on `k ≥ 2` vertices take `c = 1/(10k)`, `s = √(log n)`, `M = ⌈s/(2k)⌉` and
`ε = (2/3)^M`. Iterating the density recursion `M`-fold in each coordinate
(`indepNum_or_cliqueNum_ge`) gives a clique or an independent set of size at least
`min(δn/4, 1/(8ε))` with `δ = ((ε/4)^k/k)^(2M)`, and `exp_le_min_bound` shows this is at least
`exp(s/(10k))` once `s ≥ 400k`. For `k ≤ 1` every graph on a nonempty vertex set contains `H`.
-/

public section

open SimpleGraph Finset Real Filter

namespace Erdos61EH

/-- Erdős–Hajnal: every `H` has an Erdős–Hajnal lower bound `exp(c √(log n))` with `c > 0`. -/
theorem erha89 :
    ∀ {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α),
      ∃ c > (0 : ℝ), IsErdosHajnalLowerBound H
        (fun n : ℕ => exp (c * sqrt (log n))) := by
  intro α _ _ H
  by_cases hk : 2 ≤ Fintype.card α
  · refine ⟨1 / (10 * Fintype.card α), by positivity, ?_⟩
    have hs : Tendsto (fun n : ℕ => sqrt (log n)) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop
    filter_upwards [hs.eventually_ge_atTop (400 * Fintype.card α), eventually_ge_atTop 1]
      with n hn hn1 G hG
    have hkR : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hk
    set s := sqrt (log n) with hsdef
    set M := ⌈s / (2 * Fintype.card α)⌉₊ with hM
    have hM2 : 2 ≤ M := by
      have : (2 : ℝ) ≤ M := le_trans (by rw [le_div_iff₀ (by positivity)]; nlinarith)
        (Nat.le_ceil _)
      exact_mod_cast this
    have hε0 : 0 < (2 / 3 : ℝ) ^ M := by positivity
    have hε : (2 / 3 : ℝ) ^ M ≤ 1 / 2 :=
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hM2).trans (by norm_num)
    have hN : 1 ≤ (3 / 2 : ℝ) ^ M * (2 / 3) ^ M := by rw [← mul_pow]; norm_num
    have hn' : (Fintype.card (Fin n) : ℝ) = exp (s ^ 2) := by
      rw [Fintype.card_fin, hsdef, sq_sqrt (log_nonneg (by exact_mod_cast hn1)),
        exp_log (by positivity)]
    have hb := exp_le_min_bound hk hn
    have hcomb := indepNum_or_cliqueNum_ge hk H G hG hε0 hε M hN
    rw [hn'] at hcomb
    have heq : exp (1 / (10 * Fintype.card α) * s) = exp (s / (10 * Fintype.card α)) := by
      ring_nf
    rcases hcomb with h | h
    · left; rw [ge_iff_le, heq]; exact hb.trans h
    · right; rw [ge_iff_le, heq]; exact hb.trans h
  · refine ⟨1, one_pos, ?_⟩
    have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    filter_upwards [eventually_ge_atTop 1] with n hn G hG
    exfalso
    apply hG
    refine ⟨⟨fun _ => ⟨0, hn⟩, fun a b _ => Subsingleton.elim a b⟩, ?_⟩
    ext a b
    simp [Subsingleton.elim a b]

end Erdos61EH
