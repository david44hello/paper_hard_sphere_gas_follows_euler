-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxE

@[expose] public section

/-!
# The flow in the mass coordinate: the equations and the second derivatives
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

theorem second_comp_le {Φ : ℝ → ℝ} {c : ℝ → ℝ → ℝ} {t y : ℝ} (hc : ContDiffAt ℝ 2 (Function.uncurry c) (t, y))
    (hΦ : ContDiffAt ℝ 2 Φ (c t y)) :
    Ref.second (fun t y => Φ (c t y)) t y ≤ |deriv Φ (c t y)| * Ref.second c t y +
      |deriv (deriv Φ) (c t y)| * (deriv (fun t' => c t' y) t ^ 2 + |deriv (fun t' => c t' y) t * deriv (c t) y| +
        deriv (c t) y ^ 2) := by
  have s1 : ContDiffAt ℝ 2 (fun t' => c t' y) t :=
    ContDiffAt.comp (g := Function.uncurry c) (f := fun t' : ℝ => ((t', y) : ℝ × ℝ)) t hc (by fun_prop)
  have s2 : ContDiffAt ℝ 2 (c t) y :=
    ContDiffAt.comp (g := Function.uncurry c) (f := fun y' : ℝ => ((t, y') : ℝ × ℝ)) y hc (by fun_prop)
  have e1 := deriv2_comp s1 hΦ
  have e2 := deriv2_comp s2 hΦ
  have hΦe : ∀ᶠ x in 𝓝 (c t y), DifferentiableAt ℝ Φ x := by
    filter_upwards [hΦ.eventually (by simp)] with s hs using hs.differentiableAt (by simp)
  have hce : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (c s) y := by
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, y), ContDiffAt ℝ 2 (Function.uncurry c) q := hc.eventually (by simp)
    have h2 : Tendsto (fun t' : ℝ => ((t', y) : ℝ × ℝ)) (𝓝 t) (𝓝 (t, y)) :=
      (by fun_prop : Continuous fun t' : ℝ => ((t', y) : ℝ × ℝ)).tendsto t
    filter_upwards [h2.eventually h1] with s hs
    exact (ContDiffAt.comp (g := Function.uncurry c) (f := fun y' : ℝ => ((s, y') : ℝ × ℝ)) y hs
      (by fun_prop)).differentiableAt (by simp)
  have e3 : deriv (fun s => deriv (fun y' => Φ (c s y')) y) t =
      deriv (deriv Φ) (c t y) * deriv (fun t' => c t' y) t * deriv (c t) y +
        deriv Φ (c t y) * deriv (fun s => deriv (c s) y) t := by
    have h1 : (fun s => deriv (fun y' => Φ (c s y')) y) =ᶠ[𝓝 t] fun s => deriv Φ (c s y) * deriv (c s) y := by
      filter_upwards [hce, s1.continuousAt.eventually hΦe] with s h1 h2
      exact (h2.hasDerivAt.comp y h1.hasDerivAt).deriv
    have h2 : HasDerivAt (fun s => deriv Φ (c s y)) (deriv (deriv Φ) (c t y) * deriv (fun t' => c t' y) t) t :=
      HasDerivAt.comp (h₂ := deriv Φ) (h := fun s => c s y) t (differentiableAt_deriv_of_contDiffAt hΦ).hasDerivAt
        (s1.differentiableAt (by simp)).hasDerivAt
    rw [h1.deriv_eq, (h2.fun_mul (hasDerivAt_mixed hc).1.differentiableAt.hasDerivAt).deriv]
  have e1' : deriv (fun s => deriv (fun s' => Φ (c s' y)) s) t =
      deriv (deriv Φ) (c t y) * deriv (fun t' => c t' y) t ^ 2 +
        deriv Φ (c t y) * deriv (fun s => deriv (fun s' => c s' y) s) t := e1
  have e2' : deriv (deriv fun y' => Φ (c t y')) y =
      deriv (deriv Φ) (c t y) * deriv (c t) y ^ 2 + deriv Φ (c t y) * deriv (deriv (c t)) y := e2
  unfold Ref.second
  rw [e1', e2', e3]
  have a1 := abs_add_le (deriv (deriv Φ) (c t y) * deriv (fun t' => c t' y) t ^ 2)
    (deriv Φ (c t y) * deriv (fun s => deriv (fun s' => c s' y) s) t)
  have a2 := abs_add_le (deriv (deriv Φ) (c t y) * deriv (c t) y ^ 2) (deriv Φ (c t y) * deriv (deriv (c t)) y)
  have a3 := abs_add_le (deriv (deriv Φ) (c t y) * deriv (fun t' => c t' y) t * deriv (c t) y)
    (deriv Φ (c t y) * deriv (fun s => deriv (c s) y) t)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (deriv (fun t' => c t' y) t))] at a1
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (deriv (c t) y))] at a2
  have a4 : |deriv (deriv Φ) (c t y) * deriv (fun t' => c t' y) t * deriv (c t) y| =
      |deriv (deriv Φ) (c t y)| * |deriv (fun t' => c t' y) t * deriv (c t) y| := by rw [mul_assoc, abs_mul]
  rw [a4, abs_mul (deriv Φ (c t y))] at a3
  linarith

theorem second_linear_le {f g : ℝ → ℝ → ℝ} {t y : ℝ} (α β : ℝ) (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, y))
    (hg : ContDiffAt ℝ 2 (Function.uncurry g) (t, y)) :
    Ref.second (fun t y => α * f t y + β * g t y) t y ≤ |α| * Ref.second f t y + |β| * Ref.second g t y := by
  have slt : ∀ {k : ℝ → ℝ → ℝ}, ContDiffAt ℝ 2 (Function.uncurry k) (t, y) →
      (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (fun t' => k t' y) s) ∧ (∀ᶠ s in 𝓝 t, DifferentiableAt ℝ (k s) y) ∧
      (∀ᶠ z in 𝓝 y, DifferentiableAt ℝ (k t) z) ∧ DifferentiableAt ℝ (deriv fun t' => k t' y) t ∧
      DifferentiableAt ℝ (deriv (k t)) y ∧ DifferentiableAt ℝ (fun s => deriv (k s) y) t := by
    intro k hk
    have s1 : ContDiffAt ℝ 2 (fun t' => k t' y) t :=
      ContDiffAt.comp (g := Function.uncurry k) (f := fun t' : ℝ => ((t', y) : ℝ × ℝ)) t hk (by fun_prop)
    have s2 : ContDiffAt ℝ 2 (k t) y :=
      ContDiffAt.comp (g := Function.uncurry k) (f := fun y' : ℝ => ((t, y') : ℝ × ℝ)) y hk (by fun_prop)
    refine ⟨?_, ?_, ?_, differentiableAt_deriv_of_contDiffAt s1, differentiableAt_deriv_of_contDiffAt s2,
      (hasDerivAt_mixed hk).1.differentiableAt⟩
    · filter_upwards [s1.eventually (by simp)] with s hs using hs.differentiableAt (by simp)
    · have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, y), ContDiffAt ℝ 2 (Function.uncurry k) q := hk.eventually (by simp)
      have h2 : Tendsto (fun t' : ℝ => ((t', y) : ℝ × ℝ)) (𝓝 t) (𝓝 (t, y)) :=
        (by fun_prop : Continuous fun t' : ℝ => ((t', y) : ℝ × ℝ)).tendsto t
      filter_upwards [h2.eventually h1] with s hs
      exact (ContDiffAt.comp (g := Function.uncurry k) (f := fun y' : ℝ => ((s, y') : ℝ × ℝ)) y hs
        (by fun_prop)).differentiableAt (by simp)
    · filter_upwards [s2.eventually (by simp)] with s hs using hs.differentiableAt (by simp)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := slt hf
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := slt hg
  have e1 : deriv (fun s => deriv (fun s' => α * f s' y + β * g s' y) s) t =
      α * deriv (fun s => deriv (fun s' => f s' y) s) t + β * deriv (fun s => deriv (fun s' => g s' y) s) t := by
    have h1 : (fun s => deriv (fun s' => α * f s' y + β * g s' y) s) =ᶠ[𝓝 t]
        fun s => α * deriv (fun s' => f s' y) s + β * deriv (fun s' => g s' y) s := by
      filter_upwards [f1, g1] with s h1 h2
      exact ((h1.hasDerivAt.const_mul α).fun_add (h2.hasDerivAt.const_mul β)).deriv
    rw [h1.deriv_eq]
    exact ((f4.hasDerivAt.const_mul α).fun_add (g4.hasDerivAt.const_mul β)).deriv
  have e2 : deriv (fun s => deriv (fun y' => α * f s y' + β * g s y') y) t =
      α * deriv (fun s => deriv (f s) y) t + β * deriv (fun s => deriv (g s) y) t := by
    have h1 : (fun s => deriv (fun y' => α * f s y' + β * g s y') y) =ᶠ[𝓝 t]
        fun s => α * deriv (f s) y + β * deriv (g s) y := by
      filter_upwards [f2, g2] with s h1 h2
      exact ((h1.hasDerivAt.const_mul α).fun_add (h2.hasDerivAt.const_mul β)).deriv
    rw [h1.deriv_eq]
    exact ((f6.hasDerivAt.const_mul α).fun_add (g6.hasDerivAt.const_mul β)).deriv
  have e3 : deriv (deriv fun y' => α * f t y' + β * g t y') y = α * deriv (deriv (f t)) y + β * deriv (deriv (g t)) y := by
    have h1 : (deriv fun y' => α * f t y' + β * g t y') =ᶠ[𝓝 y] fun z => α * deriv (f t) z + β * deriv (g t) z := by
      filter_upwards [f3, g3] with s h1 h2
      exact ((h1.hasDerivAt.const_mul α).fun_add (h2.hasDerivAt.const_mul β)).deriv
    rw [h1.deriv_eq]
    exact ((f5.hasDerivAt.const_mul α).fun_add (g5.hasDerivAt.const_mul β)).deriv
  unfold Ref.second
  rw [e1, e2, e3]
  have a1 := abs_add_le (α * deriv (fun s => deriv (fun s' => f s' y) s) t) (β * deriv (fun s => deriv (fun s' => g s' y) s) t)
  have a2 := abs_add_le (α * deriv (fun s => deriv (f s) y) t) (β * deriv (fun s => deriv (g s) y) t)
  have a3 := abs_add_le (α * deriv (deriv (f t)) y) (β * deriv (deriv (g t)) y)
  rw [abs_mul, abs_mul] at a1 a2 a3
  linarith

theorem second_reflect (f : ℝ → ℝ → ℝ) (t y : ℝ) : Ref.second (fun t y => -f t (-y)) t y = Ref.second f t (-y) := by
  unfold Ref.second
  have e1 : (fun s => deriv (fun s' => -f s' (-y)) s) = fun s => -deriv (fun s' => f s' (-y)) s := by
    funext s; exact deriv.fun_neg
  have e2 : (fun s => deriv (fun y' => -f s (-y')) y) = fun s => deriv (f s) (-y) := by
    funext s; exact deriv_neg_reflect (f s) y
  have e3 : (deriv fun y' => -f t (-y')) = fun y' => deriv (f t) (-y') := by
    funext y'; exact deriv_neg_reflect (f t) y'
  rw [e1, e2, e3, deriv.fun_neg, abs_neg, deriv_comp_neg, abs_neg]

/-- Bounds of the first two derivatives on a compact interval. -/
theorem exists_deriv_bounds {Φ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S) (hΦ : ContDiffOn ℝ (⊤ : ℕ∞) Φ S) {a b : ℝ}
    (hab : Icc a b ⊆ S) : ∃ B : ℝ, 0 ≤ B ∧ ∀ c ∈ Icc a b, |deriv Φ c| ≤ B ∧ |deriv (deriv Φ) c| ≤ B := by
  have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv Φ) S := hΦ.deriv_of_isOpen hS (by simp)
  have h2 : ContDiffOn ℝ (⊤ : ℕ∞) (deriv (deriv Φ)) S := h1.deriv_of_isOpen hS (by simp)
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn (h1.continuousOn.mono hab)
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn (h2.continuousOn.mono hab)
  exact ⟨|B₁| + |B₂|, by positivity, fun c hc =>
    ⟨(hB₁ c hc).trans ((le_abs_self _).trans (by linarith [abs_nonneg B₂])),
      (hB₂ c hc).trans ((le_abs_self _).trans (by linarith [abs_nonneg B₁]))⟩⟩

section

variable {F : ℝ → ℝ} {c₀ V K₀ a b L δ : ℝ} {r s : ℝ → ℝ → ℝ}

theorem ExpSol.neg_lt (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : 0 ≤ t) : t > -δ :=
  (neg_lt_zero.2 h.δ_pos).trans_le ht

theorem ExpSol.second_r (h : ExpSol F c₀ V K₀ a b L δ r s) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ y,
    Ref.second r t y ≤ B * (|deriv (deriv (r t)) y| + deriv (r t) y ^ 2 + deriv (s t) y ^ 2) := by
  obtain ⟨K₁, hK₁0, hK₁⟩ := exists_deriv_bounds isOpen_univ h.speed.smooth.contDiffOn (a := a) (b := b) (subset_univ _)
  have hV := h.speed.V_pos.le
  refine ⟨2 * K₁ * V + K₁ + V ^ 2 + V + 1, by positivity, fun t ht y => ?_⟩
  have ht' := h.neg_lt ht
  have hr : SmO δ r := h.sol.smooth_r
  have hs : SmO δ s := h.sol.smooth_s
  have hFd : ∀ c, HasDerivAt F (deriv F c) c := fun c => ((h.speed.smooth.differentiable (by simp)) c).hasDerivAt
  set c := (r t y - s t y) / 6 with hc
  have hcab : c ∈ Icc a b := Ioo_subset_Icc_self (h.rangeT t ht' y)
  set p := deriv (r t) y with hp
  set σ := deriv (s t) y with hσ
  set q := deriv (deriv (r t)) y with hq
  have hF0 : |F c| ≤ V := h.speed.abs_le c
  have hF1 : |deriv F c| ≤ K₁ := (hK₁ c hcab).1
  have m1 : deriv (fun s' => deriv (r s') y) t = -(deriv F c * ((p - σ) / 6) * p + F c * q) := by
    have e1 := (hasDerivAt_mixed ((hr.at ht' y).of_le two_le_infty)).1
    rw [e1.deriv]
    have e2 : (fun y' => deriv (fun t' => r t' y') t) = fun y' => -(F ((r t y' - s t y') / 6) * deriv (r t) y') :=
      funext fun y' => (h.sol.eq_r t ht' y').deriv
    rw [e2]
    have e3 : HasDerivAt (fun y' => F ((r t y' - s t y') / 6)) (deriv F c * ((p - σ) / 6)) y :=
      (hFd c).comp y (((hr.hasDerivAt_y ht' y).fun_sub (hs.hasDerivAt_y ht' y)).div_const 6)
    exact ((e3.fun_mul (hr.dy.hasDerivAt_y ht' y)).fun_neg).deriv
  have m2 : deriv (fun s' => deriv (fun s'' => r s'' y) s') t =
      -(deriv F c * ((-(F c * p) - F c * σ) / 6) * p + F c * deriv (fun s' => deriv (r s') y) t) := by
    have e2 : (fun s' => deriv (fun s'' => r s'' y) s') =ᶠ[𝓝 t] fun s' => -(F ((r s' y - s s' y) / 6) * deriv (r s') y) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht'] with s' hs' using (h.sol.eq_r s' hs' y).deriv
    rw [e2.deriv_eq]
    have e3 : HasDerivAt (fun s' => F ((r s' y - s s' y) / 6)) (deriv F c * ((-(F c * p) - F c * σ) / 6)) t :=
      (hFd c).comp t (((h.sol.eq_r t ht' y).fun_sub (h.sol.eq_s t ht' y)).div_const 6)
    exact ((e3.fun_mul (hr.dy.hasDerivAt_t ht' y)).fun_neg).deriv
  have hmax : |p| * |p| = p ^ 2 := abs_mul_abs_self p |>.trans (sq p).symm
  have hmaxσ : |σ| * |σ| = σ ^ 2 := abs_mul_abs_self σ |>.trans (sq σ).symm
  have hps : (|p| + |σ|) / 6 * |p| ≤ p ^ 2 + σ ^ 2 := by
    nlinarith [abs_nonneg p, abs_nonneg σ, sq_nonneg (|p| - |σ|)]
  have b1 : |deriv (fun s' => deriv (r s') y) t| ≤ K₁ * (p ^ 2 + σ ^ 2) + V * |q| := by
    rw [m1, abs_neg]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), mul_assoc]
      have : |p - σ| / 6 * |p| ≤ p ^ 2 + σ ^ 2 := by
        refine le_trans ?_ hps
        have := abs_sub p σ
        gcongr
      gcongr
    · rw [abs_mul]; gcongr
  have b2 : |deriv (fun s' => deriv (fun s'' => r s'' y) s') t| ≤
      K₁ * V * (p ^ 2 + σ ^ 2) + V * (K₁ * (p ^ 2 + σ ^ 2) + V * |q|) := by
    rw [m2, abs_neg]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have e1 : |-(F c * p) - F c * σ| ≤ V * (|p| + |σ|) := by
        have : -(F c * p) - F c * σ = -(F c * (p + σ)) := by ring
        rw [this, abs_neg, abs_mul]
        exact mul_le_mul hF0 (abs_add_le _ _) (abs_nonneg _) hV
      calc |deriv F c| * (|-(F c * p) - F c * σ| / 6) * |p| ≤ K₁ * (V * (|p| + |σ|) / 6) * |p| := by gcongr
        _ = K₁ * V * ((|p| + |σ|) / 6 * |p|) := by ring
        _ ≤ _ := by gcongr
    · rw [abs_mul]; gcongr
  unfold Ref.second
  have b3 : 0 ≤ |q| := abs_nonneg q
  have b4 : 0 ≤ p ^ 2 + σ ^ 2 := by positivity
  have b5 : 0 ≤ K₁ * V * |q| := by positivity
  have b6 : 0 ≤ K₁ * |q| := by positivity
  have b7 : 0 ≤ (V ^ 2 + V + 1) * (p ^ 2 + σ ^ 2) := by positivity
  nlinarith

theorem ExpSol.second_s (h : ExpSol F c₀ V K₀ a b L δ r s) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ y,
    Ref.second s t y ≤ B * (|deriv (deriv (s t)) y| + deriv (r t) y ^ 2 + deriv (s t) y ^ 2) := by
  obtain ⟨B, hB, h1⟩ := h.mirror.second_r
  refine ⟨B, hB, fun t ht y => ?_⟩
  have := h1 t ht (-y)
  rw [second_reflect, neg_neg, deriv_neg_reflect, deriv_neg_reflect, neg_neg] at this
  have e3 : (deriv fun y' => -s t (-y')) = fun y' => deriv (s t) (-y') := by
    funext y'; exact deriv_neg_reflect (s t) y'
  rw [e3, deriv_comp_neg, neg_neg, abs_neg] at this
  linarith

/-- The flow in the mass coordinate as a function of `r` and `s`. -/
noncomputable def expRef (K₀ : ℝ) (r s : ℝ → ℝ → ℝ) : Ref where
  τ := fun t y => (K₀ * ((r t y - s t y) / 6) ^ 3)⁻¹
  u := fun t y => (r t y + s t y) / 2
  θ := fun t y => 3 / 5 * ((r t y - s t y) / 6) ^ 2

theorem ExpSol.smooth_c (h : ExpSol F c₀ V K₀ a b L δ r s) : SmO δ fun t y => (r t y - s t y) / 6 :=
  (ContDiffOn.sub h.sol.smooth_r h.sol.smooth_s).div_const 6

theorem ExpSol.smooth_τ (h : ExpSol F c₀ V K₀ a b L δ r s) : SmO δ (expRef K₀ r s).τ := by
  refine h.smooth_c.comp (Φ := fun c => (K₀ * c ^ 3)⁻¹) (S := Ioi 0) isOpen_Ioi ?_ fun t ht y =>
    h.a_pos.trans (h.rangeT t ht y).1
  exact ContDiffOn.inv (by fun_prop) fun c hc => mul_ne_zero h.K_pos.ne' (pow_ne_zero 3 (ne_of_gt hc))

theorem ExpSol.smooth_u (h : ExpSol F c₀ V K₀ a b L δ r s) : SmO δ (expRef K₀ r s).u :=
  (ContDiffOn.add h.sol.smooth_r h.sol.smooth_s).div_const 2

theorem ExpSol.smooth_θ (h : ExpSol F c₀ V K₀ a b L δ r s) : SmO δ (expRef K₀ r s).θ :=
  h.smooth_c.comp (Φ := fun c => 3 / 5 * c ^ 2) (S := univ) isOpen_univ (by fun_prop) fun _ _ _ => mem_univ _

/-- The derivatives in the mass coordinate. -/
theorem ExpSol.derivs (h : ExpSol F c₀ V K₀ a b L δ r s) {t : ℝ} (ht : t > -δ) (y : ℝ) :
    HasDerivAt ((expRef K₀ r s).u t) ((deriv (r t) y + deriv (s t) y) / 2) y ∧
    HasDerivAt ((expRef K₀ r s).τ t)
      (-(K₀ * (3 * ((r t y - s t y) / 6) ^ 2 * ((deriv (r t) y - deriv (s t) y) / 6))) /
        (K₀ * ((r t y - s t y) / 6) ^ 3) ^ 2) y ∧
    HasDerivAt ((expRef K₀ r s).θ t) (3 / 5 * (2 * ((r t y - s t y) / 6) * ((deriv (r t) y - deriv (s t) y) / 6))) y ∧
    HasDerivAt (fun t' => (expRef K₀ r s).τ t' y) ((deriv (r t) y + deriv (s t) y) / 2) t ∧
    HasDerivAt (fun t' => (expRef K₀ r s).θ t' y)
      (-(2 / 3) * (expRef K₀ r s).pres t y * ((deriv (r t) y + deriv (s t) y) / 2)) t ∧
    HasDerivAt ((expRef K₀ r s).pres t)
      (3 * (K₀ * ((r t y - s t y) / 6) ^ 4) * ((deriv (r t) y - deriv (s t) y) / 6)) y ∧
    HasDerivAt (fun t' => (expRef K₀ r s).u t' y)
      (-(3 * (K₀ * ((r t y - s t y) / 6) ^ 4) * ((deriv (r t) y - deriv (s t) y) / 6))) t := by
  have hr : SmO δ r := h.sol.smooth_r
  have hs : SmO δ s := h.sol.smooth_s
  have hc0 : 0 < (r t y - s t y) / 6 := h.a_pos.trans (h.rangeT t ht y).1
  have hlaw := h.law _ (h.rangeT t ht y)
  have hK := h.K_pos
  have cy : HasDerivAt (fun y => (r t y - s t y) / 6) ((deriv (r t) y - deriv (s t) y) / 6) y :=
    ((hr.hasDerivAt_y ht y).fun_sub (hs.hasDerivAt_y ht y)).div_const 6
  have rt := h.sol.eq_r t ht y
  have st := h.sol.eq_s t ht y
  rw [hlaw] at rt st
  have ct := (rt.fun_sub st).div_const 6
  set c := (r t y - s t y) / 6 with hc
  have hne : K₀ * c ^ 3 ≠ 0 := by positivity
  refine ⟨((hr.hasDerivAt_y ht y).fun_add (hs.hasDerivAt_y ht y)).div_const 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (((cy.fun_pow 3).const_mul K₀).fun_inv hne).congr_deriv ?_
    push_cast; ring
  · refine ((cy.fun_pow 2).const_mul (3 / 5)).congr_deriv ?_
    push_cast; ring
  · refine (((ct.fun_pow 3).const_mul K₀).fun_inv hne).congr_deriv ?_
    push_cast
    rw [← hc]
    clear_value c
    field_simp
    ring
  · refine ((ct.fun_pow 2).const_mul (3 / 5)).congr_deriv ?_
    simp only [Ref.pres, expRef]
    push_cast
    field_simp
    ring
  · have e : (expRef K₀ r s).pres t = fun y => 3 / 5 * K₀ * ((r t y - s t y) / 6) ^ 5 := by
      funext y'
      simp only [Ref.pres, expRef, div_inv_eq_mul]
      ring
    rw [e]
    refine ((cy.fun_pow 5).const_mul (3 / 5 * K₀)).congr_deriv ?_
    push_cast; ring
  · refine ((rt.fun_add st).div_const 2).congr_deriv ?_
    ring

set_option maxHeartbeats 2000000 in
/-- All second derivatives of the flow. -/
theorem ExpSol.second_le (h : ExpSol F c₀ V K₀ a b L δ r s) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ≥ 0, ∀ y,
    (expRef K₀ r s).a t y ^ 2 + Ref.second (expRef K₀ r s).τ t y + Ref.second (expRef K₀ r s).u t y +
      Ref.second (expRef K₀ r s).θ t y ≤
      B * ((|deriv (deriv (r t)) y| + deriv (r t) y ^ 2) + (|deriv (deriv (s t)) y| + deriv (s t) y ^ 2)) := by
  obtain ⟨B₁, hB₁0, hB₁⟩ := h.second_r
  obtain ⟨B₂, hB₂0, hB₂⟩ := h.second_s
  have hsub : Icc a b ⊆ Ioi 0 := fun c hc => h.a_pos.trans_le hc.1
  have hT : ContDiffOn ℝ (⊤ : ℕ∞) (fun c => (K₀ * c ^ 3)⁻¹) (Ioi 0) :=
    ContDiffOn.inv (by fun_prop) fun c hc => mul_ne_zero h.K_pos.ne' (pow_ne_zero 3 (ne_of_gt hc))
  have hΘ : ContDiffOn ℝ (⊤ : ℕ∞) (fun c : ℝ => 3 / 5 * c ^ 2) (Ioi 0) := by fun_prop
  obtain ⟨B₃, hB₃0, hB₃⟩ := exists_deriv_bounds isOpen_Ioi hT hsub
  obtain ⟨B₄, hB₄0, hB₄⟩ := exists_deriv_bounds isOpen_Ioi hΘ hsub
  have hV := h.speed.V_pos.le
  refine ⟨1 + (B₃ + B₄) * (B₁ + B₂ + 2 * V ^ 2 + 2) + (B₁ + B₂), by positivity, fun t ht y => ?_⟩
  have ht' := h.neg_lt ht
  have hr : SmO δ r := h.sol.smooth_r
  have hs : SmO δ s := h.sol.smooth_s
  have hr2 := (hr.at ht' y).of_le two_le_infty
  have hs2 := (hs.at ht' y).of_le two_le_infty
  have hc2 := (h.smooth_c.at ht' y).of_le two_le_infty
  have hcI := h.rangeT t ht' y
  have hcI' := Ioo_subset_Icc_self hcI
  have hn : Ioi (0 : ℝ) ∈ 𝓝 ((r t y - s t y) / 6) := isOpen_Ioi.mem_nhds (hsub hcI')
  have s1 := second_comp_le (Φ := fun c => (K₀ * c ^ 3)⁻¹) hc2 ((hT.contDiffAt hn).of_le two_le_infty)
  have s2 := second_comp_le (Φ := fun c => 3 / 5 * c ^ 2) hc2 ((hΘ.contDiffAt hn).of_le two_le_infty)
  have s3 : Ref.second (fun t y => (r t y - s t y) / 6) t y ≤ Ref.second r t y + Ref.second s t y := by
    have e : (fun t y => (r t y - s t y) / 6) = fun t y => 1 / 6 * r t y + (-(1 / 6)) * s t y := by
      funext t y; ring
    rw [e]
    refine (second_linear_le (1 / 6) (-(1 / 6)) hr2 hs2).trans ?_
    have p1 : 0 ≤ Ref.second r t y := by unfold Ref.second; positivity
    have p2 : 0 ≤ Ref.second s t y := by unfold Ref.second; positivity
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    linarith
  have s4 : Ref.second (expRef K₀ r s).u t y ≤ Ref.second r t y + Ref.second s t y := by
    have e : (expRef K₀ r s).u = fun t y => 1 / 2 * r t y + 1 / 2 * s t y := by
      funext t y; simp only [expRef]; ring
    rw [e]
    refine (second_linear_le (1 / 2) (1 / 2) hr2 hs2).trans ?_
    have p1 : 0 ≤ Ref.second r t y := by unfold Ref.second; positivity
    have p2 : 0 ≤ Ref.second s t y := by unfold Ref.second; positivity
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hct : deriv (fun t' => (r t' y - s t' y) / 6) t =
      -(F ((r t y - s t y) / 6)) * (deriv (r t) y + deriv (s t) y) / 6 := by
    rw [(((h.sol.eq_r t ht' y).fun_sub (h.sol.eq_s t ht' y)).div_const 6).deriv]; ring
  have hcy : deriv (fun y => (r t y - s t y) / 6) y = (deriv (r t) y - deriv (s t) y) / 6 :=
    (((hr.hasDerivAt_y ht' y).fun_sub (hs.hasDerivAt_y ht' y)).div_const 6).deriv
  have ha : (expRef K₀ r s).a t y = (deriv (r t) y + deriv (s t) y) / 2 := (h.derivs ht' y).1.deriv
  have b1 := hB₁ t ht y
  have b2 := hB₂ t ht y
  have b3 := hB₃ _ hcI'
  have b4 := hB₄ _ hcI'
  rw [hct, hcy] at s1 s2
  rw [ha]
  set p := deriv (r t) y
  set σ := deriv (s t) y
  set F₀ := F ((r t y - s t y) / 6)
  have hF0 : |F₀| ≤ V := h.speed.abs_le _
  have hF2 : F₀ ^ 2 ≤ V ^ 2 := sq_le_sq' (abs_le.1 hF0).1 (abs_le.1 hF0).2
  set Q := p ^ 2 + σ ^ 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hE : (-F₀ * (p + σ) / 6) ^ 2 + |-F₀ * (p + σ) / 6 * ((p - σ) / 6)| + ((p - σ) / 6) ^ 2 ≤ (2 * V ^ 2 + 2) * Q := by
    have g1 : (-F₀ * (p + σ) / 6) ^ 2 ≤ V ^ 2 * Q := by
      have : (p + σ) ^ 2 / 36 ≤ Q := by rw [hQ]; nlinarith [sq_nonneg (p - σ)]
      calc (-F₀ * (p + σ) / 6) ^ 2 = F₀ ^ 2 * ((p + σ) ^ 2 / 36) := by ring
        _ ≤ V ^ 2 * Q := by gcongr
    have g2 : ((p - σ) / 6) ^ 2 ≤ Q := by rw [hQ]; nlinarith [sq_nonneg (p + σ)]
    have g3 : |-F₀ * (p + σ) / 6 * ((p - σ) / 6)| ≤ (-F₀ * (p + σ) / 6) ^ 2 + ((p - σ) / 6) ^ 2 := by
      rw [abs_le]; constructor <;>
        nlinarith [sq_nonneg (-F₀ * (p + σ) / 6 + (p - σ) / 6), sq_nonneg (-F₀ * (p + σ) / 6 - (p - σ) / 6)]
    linarith
  set E := (-F₀ * (p + σ) / 6) ^ 2 + |-F₀ * (p + σ) / 6 * ((p - σ) / 6)| + ((p - σ) / 6) ^ 2 with hEdef
  have hE0 : 0 ≤ E := by positivity
  set R := |deriv (deriv (r t)) y| with hR
  set S := |deriv (deriv (s t)) y| with hS
  have hR0 : 0 ≤ R := abs_nonneg _
  have hS0 : 0 ≤ S := abs_nonneg _
  have p1 : 0 ≤ Ref.second r t y := by unfold Ref.second; positivity
  have p2 : 0 ≤ Ref.second s t y := by unfold Ref.second; positivity
  set W := (R + p ^ 2) + (S + σ ^ 2) with hW
  have hQW : Q ≤ W := by rw [hQ, hW]; linarith
  have hW0 : 0 ≤ W := hQ0.trans hQW
  have t1 : Ref.second r t y + Ref.second s t y ≤ (B₁ + B₂) * W := by
    have i1 : R + p ^ 2 + σ ^ 2 ≤ W := by rw [hW]; linarith
    have i2 : S + p ^ 2 + σ ^ 2 ≤ W := by rw [hW]; linarith
    have i3 := mul_le_mul_of_nonneg_left i1 hB₁0
    have i4 := mul_le_mul_of_nonneg_left i2 hB₂0
    linarith
  have t2 : ∀ B' x x' : ℝ, |x| ≤ B' → |x'| ≤ B' → 0 ≤ B' →
      |x| * Ref.second (fun t y => (r t y - s t y) / 6) t y + |x'| * E ≤ B' * (B₁ + B₂ + 2 * V ^ 2 + 2) * W := by
    intro B' x x' hx hx' hB'
    have p3 : 0 ≤ Ref.second (fun t y => (r t y - s t y) / 6) t y := by unfold Ref.second; positivity
    calc _ ≤ B' * ((B₁ + B₂) * W) + B' * ((2 * V ^ 2 + 2) * W) := by
          refine add_le_add (mul_le_mul hx (s3.trans t1) p3 hB') (mul_le_mul hx' (hE.trans ?_) hE0 hB')
          gcongr
      _ = _ := by ring
  have t3 := s1.trans (t2 B₃ _ _ b3.1 b3.2 hB₃0)
  have t4 := s2.trans (t2 B₄ _ _ b4.1 b4.2 hB₄0)
  have t5 : ((p + σ) / 2) ^ 2 ≤ W := by
    refine le_trans ?_ hQW
    rw [hQ]; nlinarith [sq_nonneg (p - σ)]
  have t6 := s4.trans t1
  change ((p + σ) / 2) ^ 2 + Ref.second (fun t y => (K₀ * ((r t y - s t y) / 6) ^ 3)⁻¹) t y + Ref.second (expRef K₀ r s).u t y +
    Ref.second (fun t y => 3 / 5 * ((r t y - s t y) / 6) ^ 2) t y ≤ _
  linarith

end

end GasFollowsEuler.XFlow
