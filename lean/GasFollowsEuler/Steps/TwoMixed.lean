-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.TwoBulk

public import GasFollowsEuler.Steps.FlowRefAux

import Mathlib.Tactic

@[expose] public section

/-!
# The mixed reference (Section 8.1)

The density and the temperature of the reference are taken at the mass coordinate `y(t, x)` of the gas, but its velocity is
taken at the point `x` itself. All statements are in the units of the mean free path: the flow varies on the length `1/ε`, and
the time runs from `0` to `T/ε`. The entropy `s̄(y)` of the reference may be another function than the entropy of the flow, and
the flow may have contact discontinuities (Section 12.5): this is why `IsMixRef` asks only for the properties that
Lemmas 8.2 and 8.3 use.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Definitions -/

/-- The data of a mixed reference: the pressure `p̄(t, y)` as a function of the mass coordinate, an entropy `s̄(y)` that does not
depend on the time, the velocity `u^E(t, x)` of the flow at the point `x`, and the mass coordinate `y^E(t, x)` of the flow. -/
structure MixRef where
  p : ℝ → ℝ → ℝ
  s : ℝ → ℝ
  u : ℝ → ℝ → ℝ
  yE : ℝ → ℝ → ℝ

namespace MixRef

/-- The temperature `θ̄ = p̄^{2/5} e^{2 s̄ / 5}` with the pressure `p̄` and the entropy `s̄`. -/
noncomputable def θ (M : MixRef) (t y : ℝ) : ℝ := M.p t y ^ (2 / 5 : ℝ) * Real.exp (2 * M.s y / 5)

/-- The density `ρ̄ = p̄ / θ̄`. -/
noncomputable def ρ (M : MixRef) (t y : ℝ) : ℝ := M.p t y / M.θ t y

/-- `𝖻 = -(3/5) ∂_t p̄ / p̄`, so that `∂_t p̄ = -(5/3) p̄ 𝖻`. For a flow `𝖻(t, y^E(t, x)) = ∂_x u^E(t, x)`. -/
noncomputable def b (M : MixRef) (t y : ℝ) : ℝ := -(3 / 5) * deriv (fun r => M.p r y) t / M.p t y

/-- `π = ∂_y p̄`. -/
noncomputable def dp (M : MixRef) (t y : ℝ) : ℝ := deriv (M.p t) y

/-- `∂_x u^E`. -/
noncomputable def ux (M : MixRef) (t x : ℝ) : ℝ := deriv (M.u t) x

/-- The state of the mixed reference at the time `t` and the point `x`, if `y'` is the mass coordinate of the gas there. -/
noncomputable def state (M : MixRef) (t x y' : ℝ) : State := ⟨M.ρ t y', M.u t x, M.θ t y'⟩

/-- `M̂(t, x, v)`, the Maxwellian of the mixed reference. Here `y` is the mass coordinate of the gas. -/
noncomputable def gas (M : MixRef) (y : ℝ → ℝ → ℝ) (t : ℝ) (z : Phase) : ℝ := (M.state t z.1 (y t z.1)).gas z.2

/-- The density `θ̄ h[f | M̂]` of the entropy. -/
noncomputable def entDens (M : MixRef) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  M.θ t (y t z.1) * relDensity (f t z) (M.gas y t z)

/-- The entropy `𝓔(t) = ∫∫ θ̄ h[f | M̂] dv dx` relative to the mixed reference, with the weight `θ̄`. -/
noncomputable def ent (M : MixRef) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : Phase, ENNReal.ofReal (M.entDens y f t z)

/-- `𝗓 = min {1, ε |𝖸|}`, where `y'` is the mass coordinate of the gas at `(t, x)`. -/
noncomputable def z (M : MixRef) (ε t x y' : ℝ) : ℝ := min 1 (ε * |y' - M.yE t x|)

end MixRef

/-! ### The macroscopic quantities of the gas -/

/-! ### The properties of the reference -/

/-- `M` is a mixed reference on `[0, T]` in the units of the mean free path, where the flow varies on the length `1/ε`: the bounds for the
pressure, the entropy and the velocity, the equations (8.2), and `𝖻`, `π` are at most `C ε`, Lipschitz continuous in `y` with the constant `C ε²`,
and zero for `|y| ≥ C₀/ε`; the functions `∂_xu^E` and `π^E` are zero for `|x| ≥ C₀/ε`. The entropy `s̄` is any bounded function of class
`C¹` that is constant for large `y` and for large `-y`. No bound for its derivative enters in the constants. -/
structure IsMixRef (C C₀ ε T : ℝ) (M : MixRef) : Prop where
  one_le_C : 1 ≤ C
  C₀_pos : 0 < C₀
  ε_pos : 0 < ε
  smooth_p : ∀ t ∈ Icc 0 T, ∀ y, ContDiffAt ℝ 1 (Function.uncurry M.p) (t, y)
  smooth_s : ContDiff ℝ 1 M.s
  smooth_u : ∀ t ∈ Icc 0 T, ∀ x, ContDiffAt ℝ 1 (Function.uncurry M.u) (t, x)
  box_p : ∀ t ∈ Icc 0 T, ∀ y, C⁻¹ ≤ M.p t y ∧ M.p t y ≤ C
  box_s : ∀ y, |M.s y| ≤ C
  box_u : ∀ t ∈ Icc 0 T, ∀ x, |M.u t x| ≤ C
  b_le : ∀ t ∈ Icc 0 T, ∀ y, |M.b t y| ≤ C * ε
  dp_le : ∀ t ∈ Icc 0 T, ∀ y, |M.dp t y| ≤ C * ε
  b_lip : ∀ t ∈ Icc 0 T, ∀ y y', |M.b t y - M.b t y'| ≤ C * ε ^ 2 * |y - y'|
  dp_lip : ∀ t ∈ Icc 0 T, ∀ y y', |M.dp t y - M.dp t y'| ≤ C * ε ^ 2 * |y - y'|
  far_y : ∀ t ∈ Icc 0 T, ∀ y, C₀ / ε ≤ |y| → M.b t y = 0 ∧ M.dp t y = 0
  far_x : ∀ t ∈ Icc 0 T, ∀ x, C₀ / ε ≤ |x| → M.b t (M.yE t x) = 0 ∧ M.dp t (M.yE t x) = 0
  u_x : ∀ t ∈ Icc 0 T, ∀ x, M.ux t x = M.b t (M.yE t x)
  u_t : ∀ t ∈ Icc 0 T, ∀ x, deriv (fun r => M.u r x) t + M.u t x * M.ux t x = -M.dp t (M.yE t x)
  far_s : ∃ L : ℝ, (∀ y y', L ≤ y → L ≤ y' → M.s y = M.s y') ∧ ∀ y y', y ≤ -L → y' ≤ -L → M.s y = M.s y'

/-- The flow in the units of the mean free path: the function `U(ε t, ε x)`. Its Maxwellian is `flowGas (scaleFlow ε U)`. -/
def scaleFlow (ε : ℝ) (U : ℝ → ℝ → State) (t x : ℝ) : State := U (ε * t) (ε * x)

/-! ### Tools for the existence -/

/-! ### First consequences -/

section

variable {C C₀ ε T : ℝ} {M : MixRef}

theorem IsMixRef.C_pos (h : IsMixRef C C₀ ε T M) : 0 < C := by linarith [h.one_le_C]

theorem IsMixRef.p_pos (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) : 0 < M.p t y :=
  (inv_pos.mpr h.C_pos).trans_le (h.box_p t ht y).1

theorem IsMixRef.θ_pos (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) : 0 < M.θ t y :=
  mul_pos (Real.rpow_pos_of_pos (h.p_pos ht y) _) (Real.exp_pos _)

theorem IsMixRef.ρ_pos (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) : 0 < M.ρ t y :=
  div_pos (h.p_pos ht y) (h.θ_pos ht y)

/-- The pressure is `ρ̄ θ̄`. -/
theorem IsMixRef.pres (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) : M.ρ t y * M.θ t y = M.p t y :=
  div_mul_cancel₀ _ (h.θ_pos ht y).ne'

/-- The entropy is `s̄ = -log ρ̄ + (3/2) log θ̄`. -/
theorem IsMixRef.entropy (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    M.s y = -Real.log (M.ρ t y) + 3 / 2 * Real.log (M.θ t y) := by
  have hp := h.p_pos ht y
  have hθ := h.θ_pos ht y
  have h1 : Real.log (M.θ t y) = 2 / 5 * Real.log (M.p t y) + 2 * M.s y / 5 := by
    unfold MixRef.θ
    rw [Real.log_mul (Real.rpow_pos_of_pos hp _).ne' (Real.exp_pos _).ne', Real.log_rpow hp, Real.log_exp]
  unfold MixRef.ρ
  rw [Real.log_div hp.ne' hθ.ne', h1]
  ring

/-- The states of the reference lie in a box that depends only on `C`. -/
theorem IsMixRef.box (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (x y : ℝ) :
    (M.state t x y).InBox (C * Real.exp C)⁻¹ (C * Real.exp C) := by
  have hC := h.one_le_C
  have hC0 := h.C_pos
  have hp := h.p_pos ht y
  obtain ⟨p1, p2⟩ := h.box_p t ht y
  obtain ⟨s1, s2⟩ := abs_le.mp (h.box_s y)
  have hE : 1 ≤ Real.exp C := Real.one_le_exp hC0.le
  -- a power of the pressure and an exponential
  have key : ∀ a ∈ Icc (0 : ℝ) 1, ∀ e : ℝ, |e| ≤ C → (C * Real.exp C)⁻¹ ≤ M.p t y ^ a * Real.exp e ∧
      M.p t y ^ a * Real.exp e ≤ C * Real.exp C := by
    intro a ha e he
    obtain ⟨e1, e2⟩ := abs_le.mp he
    have q1 : M.p t y ^ a ≤ C := by
      calc M.p t y ^ a ≤ C ^ a := Real.rpow_le_rpow hp.le p2 ha.1
        _ ≤ C ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hC ha.2
        _ = C := Real.rpow_one C
    have q2 : C⁻¹ ≤ M.p t y ^ a := by
      calc C⁻¹ = (C⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (C⁻¹) ^ a := Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hC0) (inv_le_one_of_one_le₀ hC) ha.2
        _ ≤ M.p t y ^ a := Real.rpow_le_rpow (inv_pos.mpr hC0).le p1 ha.1
    constructor
    · rw [mul_inv, ← Real.exp_neg]
      exact mul_le_mul q2 (Real.exp_le_exp.mpr e1) (Real.exp_pos _).le (Real.rpow_nonneg hp.le _)
    · exact mul_le_mul q1 (Real.exp_le_exp.mpr e2) (Real.exp_pos _).le hC0.le
  have hθ := key (2 / 5) ⟨by norm_num, by norm_num⟩ (2 * M.s y / 5) (by rw [abs_le]; constructor <;> linarith)
  have hρ := key (3 / 5) ⟨by norm_num, by norm_num⟩ (-(2 * M.s y / 5)) (by rw [abs_le]; constructor <;> linarith)
  have hρe : M.ρ t y = M.p t y ^ (3 / 5 : ℝ) * Real.exp (-(2 * M.s y / 5)) := by
    unfold MixRef.ρ MixRef.θ
    rw [Real.exp_neg, div_eq_iff (by positivity)]
    have h2 : M.p t y ^ (3 / 5 : ℝ) * M.p t y ^ (2 / 5 : ℝ) = M.p t y := by
      rw [← Real.rpow_add hp]; norm_num
    have h3 := (Real.exp_pos (2 * M.s y / 5)).ne'
    calc M.p t y = M.p t y ^ (3 / 5 : ℝ) * M.p t y ^ (2 / 5 : ℝ) := h2.symm
      _ = _ := by field_simp
  refine ⟨?_, ?_, ?_, hθ.1, hθ.2⟩
  · change _ ≤ M.ρ t y; rw [hρe]; exact hρ.1
  · change M.ρ t y ≤ _; rw [hρe]; exact hρ.2
  · exact (h.box_u t ht x).trans (by nlinarith)

/-- The temperature of the reference is of class `C¹`. -/
theorem IsMixRef.smooth_θ (h : IsMixRef C C₀ ε T M) {t : ℝ} (ht : t ∈ Icc 0 T) (y : ℝ) :
    ContDiffAt ℝ 1 (Function.uncurry M.θ) (t, y) := by
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => M.p q.1 q.2 ^ (2 / 5 : ℝ)) (t, y) :=
    (h.smooth_p t ht y).rpow_const_of_ne (h.p_pos ht y).ne'
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Real.exp (2 * M.s q.2 / 5)) (t, y) := by
    have h3 : ContDiff ℝ 1 fun q : ℝ × ℝ => Real.exp (2 * M.s q.2 / 5) :=
      (((contDiff_const.mul (h.smooth_s.comp contDiff_snd)).div_const 5)).exp
    exact h3.contDiffAt
  exact h1.mul h2

/-- A shorter time interval. -/
theorem IsMixRef.mono (h : IsMixRef C C₀ ε T M) {T' : ℝ} (hT : T' ≤ T) : IsMixRef C C₀ ε T' M := by
  have hs : Icc 0 T' ⊆ Icc 0 T := Icc_subset_Icc_right hT
  exact
    { h with
      smooth_p := fun t ht => h.smooth_p t (hs ht)
      smooth_u := fun t ht => h.smooth_u t (hs ht)
      box_p := fun t ht => h.box_p t (hs ht)
      box_u := fun t ht => h.box_u t (hs ht)
      b_le := fun t ht => h.b_le t (hs ht)
      dp_le := fun t ht => h.dp_le t (hs ht)
      b_lip := fun t ht => h.b_lip t (hs ht)
      dp_lip := fun t ht => h.dp_lip t (hs ht)
      far_y := fun t ht => h.far_y t (hs ht)
      far_x := fun t ht => h.far_x t (hs ht)
      u_x := fun t ht => h.u_x t (hs ht)
      u_t := fun t ht => h.u_t t (hs ht) }

theorem MixRef.z_nonneg (hε : 0 ≤ ε) (t x y' : ℝ) : 0 ≤ M.z ε t x y' := le_min zero_le_one (by positivity)

end

/-! ### The mixed reference of a smooth flow -/

end GasFollowsEuler
