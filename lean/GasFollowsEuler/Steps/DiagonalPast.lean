-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.Diagonal

public import GasFollowsEuler.Steps.DiagonalPastCoordAux

@[expose] public section

namespace GasFollowsEuler

open Set

/-- The solution exists for all times `t ≥ 0` and for a short time before `t = 0` too, and it takes only values of the data. -/
theorem diagonal_global_past {F : ℝ → ℝ} {c₀ V L : ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc₀ : 0 < c₀) (hl : ∀ c, c₀ ≤ F c)
    (hu : ∀ c, F c ≤ V) {r₀ s₀ : ℝ → ℝ} (hr : ContDiff ℝ (⊤ : ℕ∞) r₀) (hs : ContDiff ℝ (⊤ : ℕ∞) s₀) (hrm : Monotone r₀)
    (hsm : Monotone s₀) (hL : ∀ y, L ≤ |y| → deriv r₀ y = 0 ∧ deriv s₀ y = 0)
    (hF' : ∀ y y' : ℝ, 0 ≤ deriv F ((r₀ y - s₀ y') / 6)) :
    ∃ δ > (0 : ℝ), ∃ r s : ℝ → ℝ → ℝ, r 0 = r₀ ∧ s 0 = s₀ ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry r) (Ioi (-δ) ×ˢ univ) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry s) (Ioi (-δ) ×ˢ univ) ∧
      (∀ t > -δ, ∀ y,
        HasDerivAt (fun t' => r t' y) (-(F ((r t y - s t y) / 6) * deriv (r t) y)) t ∧
        HasDerivAt (fun t' => s t' y) (F ((r t y - s t y) / 6) * deriv (s t) y) t) ∧
      ∀ t > -δ, ∀ y, (∃ x, r t y = r₀ x) ∧ ∃ x, s t y = s₀ x := by
  obtain ⟨T, Y, P, N, δ, η, h⟩ := diagonal_charCoordX hF hc₀ hl hu hr hs hrm hsm hL hF'
  obtain ⟨Ψ, hΨ0, hΨ⟩ := h.exists_inverse
  have hrd : Differentiable ℝ r₀ := hr.differentiable (by simp)
  have hsd : Differentiable ℝ s₀ := hs.differentiable (by simp)
  refine ⟨δ * η / 2, half_pos (mul_pos h.δpos h.ηpos), fun t y => r₀ (Ψ (t, y)).1, fun t y => s₀ (Ψ (t, y)).2,
    funext fun y => by simp only [hΨ0], funext fun y => by simp only [hΨ0],
    fun w hw => (hr.contDiffAt.comp w (contDiffAt_fst.comp w (hΨ w hw.1).2.2.1)).contDiffWithinAt,
    fun w hw => (hs.contDiffAt.comp w (contDiffAt_snd.comp w (hΨ w hw.1).2.2.1)).contDiffWithinAt,
    fun t ht y => ?_, fun t _ y => ⟨⟨_, rfl⟩, _, rfl⟩⟩
  obtain ⟨hP, hN, _, hd⟩ := hΨ (t, y) ht
  have hcp := h.cpos (Ψ (t, y))
  have ht0 : HasDerivAt (fun t' : ℝ => ((t', y) : ℝ × ℝ)) (1, 0) t := (hasDerivAt_id' t).prodMk (hasDerivAt_const t y)
  have hy0 : HasDerivAt (fun y' : ℝ => ((t, y') : ℝ × ℝ)) (0, 1) y := (hasDerivAt_const y t).prodMk (hasDerivAt_id' y)
  have hdt := HasFDerivAt.comp_hasDerivAt (f := fun t' : ℝ => ((t', y) : ℝ × ℝ)) t hd ht0
  have hdy := HasFDerivAt.comp_hasDerivAt (f := fun y' : ℝ => ((t, y') : ℝ × ℝ)) y hd hy0
  have hry := HasDerivAt.comp y (hrd (Ψ (t, y)).1).hasDerivAt (hasFDerivAt_fst.comp_hasDerivAt y hdy)
  have hsy := HasDerivAt.comp y (hsd (Ψ (t, y)).2).hasDerivAt (hasFDerivAt_snd.comp_hasDerivAt y hdy)
  have hrt := HasDerivAt.comp t (hrd (Ψ (t, y)).1).hasDerivAt (hasFDerivAt_fst.comp_hasDerivAt t hdt)
  have hst := HasDerivAt.comp t (hsd (Ψ (t, y)).2).hasDerivAt (hasFDerivAt_snd.comp_hasDerivAt t hdt)
  constructor
  · refine hrt.congr_deriv ?_
    have e := hry.deriv
    simp only [Function.comp_def] at e
    rw [e]
    simp [lin2_apply]
    field_simp
  · refine hst.congr_deriv ?_
    have e := hsy.deriv
    simp only [Function.comp_def] at e
    rw [e]
    simp [lin2_apply]
    field_simp

end GasFollowsEuler
