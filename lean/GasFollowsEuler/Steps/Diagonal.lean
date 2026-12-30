-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic

public import Mathlib.Analysis.Calculus.Deriv.Basic

public import GasFollowsEuler.Steps.DiagonalAuxB

public import GasFollowsEuler.Steps.DiagonalAuxC

public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

namespace GasFollowsEuler

open Set

/-- An integral along a segment, by a primitive in the first variable. -/
private theorem segInt_eq_sub {f g : ℝ × ℝ → ℝ} (hg : Continuous g)
    (hd : ∀ a b, HasDerivAt (fun x => f (x, b)) (g (a, b)) a) (a b : ℝ) : segInt g (a, b) = f (b, b) - f (a, b) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => f (x, b)) (fun x _ => hd x b)
    ((hg.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)

/-- The nearest point of `[-L, L]`. -/
private noncomputable def clampL (L y : ℝ) : ℝ := max (-L) (min L y)

private theorem clampL_cases {L : ℝ} (hL : 0 ≤ L) (y : ℝ) :
    (|y| < L ∧ clampL L y = y) ∨ (L ≤ y ∧ clampL L y = L) ∨ (y ≤ -L ∧ clampL L y = -L) := by
  unfold clampL
  rcases lt_or_ge (|y|) L with h | h
  · rw [abs_lt] at h
    exact Or.inl ⟨abs_lt.2 h, by rw [min_eq_right h.2.le, max_eq_right h.1.le]⟩
  · rcases le_abs'.1 h with h | h
    · exact Or.inr (Or.inr ⟨h, by rw [min_eq_right (by linarith), max_eq_left h]⟩)
    · exact Or.inr (Or.inl ⟨h, by rw [min_eq_left h, max_eq_right (by linarith)]⟩)

private theorem clampL_mem {L : ℝ} (hL : 0 ≤ L) (y : ℝ) : clampL L y ∈ Icc (-L) L :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem deriv_clampL {f : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hf : ∀ y, L ≤ |y| → deriv f y = 0) (y : ℝ) :
    deriv f y = deriv f (clampL L y) := by
  rcases clampL_cases hL y with ⟨_, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
  · rw [h]
  · rw [h, hf y (h1.trans (le_abs_self y)), hf L (le_abs_self L)]
  · rw [h, hf y (le_abs.2 (Or.inr (by linarith))), hf (-L) (le_abs.2 (Or.inr (by linarith)))]

private theorem eq_clampL {f : ℝ → ℝ} (hd : Differentiable ℝ f) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ y, L ≤ |y| → deriv f y = 0) (y : ℝ) : f y = f (clampL L y) := by
  have hconst : ∀ u v, u ≤ v → (∀ x ∈ Icc u v, L ≤ |x|) → f v = f u := by
    intro u v huv hx
    have h1 := mul_sub_le_of_hasDerivAt (C := 0) huv (fun x => (hd x).hasDerivAt) fun x hxx => (hf x (hx x hxx)).ge
    have h2 := mul_sub_le_of_hasDerivAt (C := 0) huv (fun x => (hd x).hasDerivAt.neg) fun x hxx => by
      rw [hf x (hx x hxx), neg_zero]
    simp only [Pi.neg_apply] at h2
    linarith
  rcases clampL_cases hL y with ⟨_, h⟩ | ⟨h1, h⟩ | ⟨h1, h⟩
  · rw [h]
  · rw [h]
    exact hconst L y h1 fun x hx => hx.1.trans (le_abs_self x)
  · rw [h]
    exact (hconst y (-L) h1 fun x hx => le_abs.2 (Or.inr (by linarith [hx.2]))).symm

private theorem bounded_of_clampL {k : ℝ × ℝ → ℝ} (hk : Continuous k) {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ z, k z = k (clampL L z.1, clampL L z.2)) : ∃ K, ∀ z, |k z| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (-L) L ×ˢ Icc (-L) L) hk.continuousOn
  exact ⟨K, fun z => by rw [hc z]; exact hK _ ⟨clampL_mem hL _, clampL_mem hL _⟩⟩

end GasFollowsEuler
