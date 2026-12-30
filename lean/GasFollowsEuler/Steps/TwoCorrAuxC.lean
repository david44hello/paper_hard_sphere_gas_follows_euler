-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoCorrAuxA

import Mathlib.Tactic

@[expose] public section

/-!
# The two identities for the correction of an admissible reference at a point
-/

namespace GasFollowsEuler

/-- The constants of an admissible reference as constants of Part I. The last three numbers are not used. -/
def RefList.toConst (c : RefList) : RefConst := ⟨c.m, c.B, c.C, 1, 2, c.Cl⟩

theorem RefList.Good.toConst {c : RefList} (hc : c.Good) : c.toConst.Good :=
  ⟨hc.m_pos, hc.m_le, hc.one_le_B, hc.one_le_C, one_pos, one_lt_two, hc.Cl_nonneg⟩

theorem AdmAt.gas_facts {c : RefList} (hc : c.Good) {ε : ℝ} {F : Ref} {t y : ℝ} (H : AdmAt c ε F t y) :
    0 < F.θ t y ∧ 0 < (F.τ t y)⁻¹ ∧ (F.τ t y)⁻¹ ≤ c.m⁻¹ := by
  have hm := hc.m_pos
  have h1 := H.box_θ.1
  have h2 := H.box_τ.1
  exact ⟨by linarith, inv_pos.mpr (by linarith), by gcongr⟩

namespace CorrTwo

open MeasureTheory Set Filter BoltzmannRelaxation CorrAux

open scoped ENNReal Topology

lemma corrD_split (χ₁ χ₄ : Vec3 → ℝ) (ρ a b θ lam a' b' θ' u' : ℝ) (w : Vec3) :
    corrD χ₁ χ₄ ρ a b θ lam a' b' θ' u' w =
      (-(θ' / (2 * Real.sqrt θ) * a + Real.sqrt θ * a') * cutAt ρ χ₁ w +
        Real.sqrt θ * a * (θ' / (2 * θ)) * cutDir ρ χ₁ w w + Real.sqrt θ * a * (u' / Real.sqrt θ) * cutDir ρ χ₁ w e1 +
        Real.sqrt θ * a * lam * cutG ρ χ₁ w) +
      (-b' * cutAt ρ χ₄ w + b * (θ' / (2 * θ)) * cutDir ρ χ₄ w w + b * (u' / Real.sqrt θ) * cutDir ρ χ₄ w e1 +
        b * lam * cutG ρ χ₄ w) := by
  unfold corrD
  ring

lemma corrD_split0 (χ₁ χ₄ : Vec3 → ℝ) (ρ a b θ a' b' θ' u' : ℝ) (w : Vec3) :
    corrD χ₁ χ₄ ρ a b θ 0 a' b' θ' u' w =
      (-(θ' / (2 * Real.sqrt θ) * a + Real.sqrt θ * a') * cutAt ρ χ₁ w +
        Real.sqrt θ * a * (θ' / (2 * θ)) * cutDir ρ χ₁ w w + Real.sqrt θ * a * (u' / Real.sqrt θ) * cutDir ρ χ₁ w e1) +
      (-b' * cutAt ρ χ₄ w + b * (θ' / (2 * θ)) * cutDir ρ χ₄ w w + b * (u' / Real.sqrt θ) * cutDir ρ χ₄ w e1) := by
  rw [corrD_split]
  ring

/-- All coefficients in the derivative of the correction are at most `2 L² K² (A + r)`. -/
lemma coeff_bounds {L K A r a b θ lam a' b' θ' u' : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hA : 0 ≤ A) (hAr : A ^ 2 ≤ r)
    (hθ : |Real.sqrt θ| ≤ L ∧ ∀ x X : ℝ, |x| ≤ X → |x / (2 * Real.sqrt θ)| ≤ L * X ∧ |x / (2 * θ)| ≤ L * X ∧
      |x / Real.sqrt θ| ≤ L * X)
    (ha : |a| ≤ K * A) (hb : |b| ≤ K * A) (hθ' : |θ'| ≤ K * A) (hu' : |u'| ≤ K * A) (ha' : |a'| ≤ r) (hb' : |b'| ≤ r)
    (hlam : |lam| ≤ 1) {B : ℝ} (hB : B = 2 * L ^ 2 * K ^ 2 * (A + r)) :
    (|-(θ' / (2 * Real.sqrt θ) * a + Real.sqrt θ * a')| ≤ B ∧ |Real.sqrt θ * a * (θ' / (2 * θ))| ≤ B ∧
      |Real.sqrt θ * a * (u' / Real.sqrt θ)| ≤ B ∧ |Real.sqrt θ * a * lam| ≤ B) ∧
    |-b'| ≤ B ∧ |b * (θ' / (2 * θ))| ≤ B ∧ |b * (u' / Real.sqrt θ)| ≤ B ∧ |b * lam| ≤ B := by
  have hr : 0 ≤ r := (sq_nonneg A).trans hAr
  obtain ⟨hs, hθ⟩ := hθ
  have hL2 : L ≤ L ^ 2 := le_self_pow₀ hL (by norm_num)
  have hK2 : K ≤ K ^ 2 := le_self_pow₀ hK (by norm_num)
  have hL1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hK1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have q1 : L ^ 2 * K ^ 2 * A ^ 2 ≤ L ^ 2 * K ^ 2 * (A + r) := by gcongr; linarith
  have q2 : L * K ^ 2 * A ^ 2 ≤ L ^ 2 * K ^ 2 * (A + r) := by gcongr; linarith
  have q3 : L * r ≤ L ^ 2 * K ^ 2 * (A + r) := by
    calc L * r = L * 1 * r := by ring
      _ ≤ _ := by gcongr; linarith
  have q4 : r ≤ L ^ 2 * K ^ 2 * (A + r) := by
    calc r = 1 * 1 * r := by ring
      _ ≤ _ := by gcongr; linarith
  have q5 : L * K * A ≤ L ^ 2 * K ^ 2 * (A + r) := by gcongr; linarith
  have q6 : K * A ≤ L ^ 2 * K ^ 2 * (A + r) := by
    calc K * A = 1 * K * A := by ring
      _ ≤ _ := by gcongr; linarith
  have h0 : 0 ≤ L ^ 2 * K ^ 2 * (A + r) := by positivity
  have hB' : B = 2 * (L ^ 2 * K ^ 2 * (A + r)) := by rw [hB]; ring
  rw [hB']
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · refine (aneg (aadd (amul (hθ θ' _ hθ').1 ha) (amul hs ha'))).trans ?_
    linarith
  · refine (amul (amul hs ha) (hθ θ' _ hθ').2.1).trans ?_
    linarith
  · refine (amul (amul hs ha) (hθ u' _ hu').2.2).trans ?_
    linarith
  · refine (amul (amul hs ha) hlam).trans ?_
    linarith
  · refine (aneg hb').trans ?_
    linarith
  · refine (amul hb (hθ θ' _ hθ').2.1).trans ?_
    linarith
  · refine (amul hb (hθ u' _ hu').2.2).trans ?_
    linarith
  · refine (amul hb hlam).trans ?_
    linarith

/-- The quadratic form of the correction. -/
lemma quad_eq {m : ℝ} (hm : 0 ≤ m) {ζ₁ ζ₄ χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m ζ₁ χ₁)
    (h₄ : IsLinSolution m ζ₄ χ₄) (F : Ref) {ρ t y : ℝ} {δ : ℝ} (hδ : 0 < δ) (hρ : δ ≤ ρ) (hθ : 0 < F.θ t y)
    (hτ : 0 < (F.τ t y)⁻¹)
    (i11 : Integrable (fun w => stdGas w * (cutAt ρ χ₁ w * linL stdGas (cutAt ρ χ₁) w)))
    (i14 : Integrable (fun w => stdGas w * (cutAt ρ χ₁ w * linL stdGas (cutAt ρ χ₄) w)))
    (i41 : Integrable (fun w => stdGas w * (cutAt ρ χ₄ w * linL stdGas (cutAt ρ χ₁) w)))
    (i44 : Integrable (fun w => stdGas w * (cutAt ρ χ₄ w * linL stdGas (cutAt ρ χ₄) w))) :
    quadForm (F.θ t y) (cor F χ₁ χ₄ ρ t y) (F.gas t y) = (F.θ t y)⁻¹ * ((F.τ t y)⁻¹ * ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) *
      ((Real.sqrt (F.θ t y) * F.a t y) ^ 2 *
          (∫ w, stdGas w * (cutAt ρ χ₁ w * linL stdGas (cutAt ρ χ₁) w)) +
        Real.sqrt (F.θ t y) * F.a t y * F.b t y *
          (∫ w, stdGas w * (cutAt ρ χ₁ w * linL stdGas (cutAt ρ χ₄) w)) +
        Real.sqrt (F.θ t y) * F.a t y * F.b t y *
          (∫ w, stdGas w * (cutAt ρ χ₄ w * linL stdGas (cutAt ρ χ₁) w)) +
        F.b t y ^ 2 *
          (∫ w, stdGas w * (cutAt ρ χ₄ w * linL stdGas (cutAt ρ χ₄) w))))) := by
  obtain ⟨mφ, Kφ, hφ⟩ := corr_measurable_bdd₂ hδ hm h₁ h₄ F (y := y) hρ
  have iM : Integrable fun v => ang v * |F.gas t y v| := maxwellian_ang_abs hτ hθ _
  have hq := weak_quad (gas_measurable F t y) iM
    (fun v w σ => maxwellian_mul_post (F.τ t y)⁻¹ (F.θ t y) (F.u t y • e1) v w σ) mφ hφ
  unfold quadForm
  rw [hq]
  have e : ∀ v, F.gas t y v * (cor F χ₁ χ₄ ρ t y v * linL (F.gas t y) (cor F χ₁ χ₄ ρ t y) v) =
      maxwellian (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) v * (fun w => ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y)) *
        ((-(Real.sqrt (F.θ t y) * F.a t y) * cutAt ρ χ₁ w + -F.b t y * cutAt ρ χ₄ w) *
        (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt ρ χ₁) w +
          -F.b t y * linL stdGas (cutAt ρ χ₄) w))) (scaledV (F.θ t y) (F.u t y) v) := by
    intro v
    rw [linL_corr₂ hδ hm h₁ h₄ F hρ hθ v, corr_scaled₂, gas_eq]
    ring
  simp_rw [e]
  rw [integral_gas_scaled hθ _ _ (fun w => ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y)) *
        ((-(Real.sqrt (F.θ t y) * F.a t y) * cutAt ρ χ₁ w + -F.b t y * cutAt ρ χ₄ w) *
        (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt ρ χ₁) w +
          -F.b t y * linL stdGas (cutAt ρ χ₄) w)))]
  have e2 := int_comb4 (f := fun w => stdGas w * (((F.τ t y)⁻¹ * Real.sqrt (F.θ t y)) *
        ((-(Real.sqrt (F.θ t y) * F.a t y) * cutAt ρ χ₁ w + -F.b t y * cutAt ρ χ₄ w) *
        (-(Real.sqrt (F.θ t y) * F.a t y) * linL stdGas (cutAt ρ χ₁) w +
          -F.b t y * linL stdGas (cutAt ρ χ₄) w)))) i11 i14 i41 i44
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * (Real.sqrt (F.θ t y) * F.a t y) ^ 2)
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * (Real.sqrt (F.θ t y) * F.a t y * F.b t y))
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * (Real.sqrt (F.θ t y) * F.a t y * F.b t y))
    ((F.τ t y)⁻¹ * Real.sqrt (F.θ t y) * F.b t y ^ 2) (fun w => by ring)
  rw [e2, mul_inv]
  ring

/-- The algebra of the cancellation: the main terms agree. -/
lemma cancel_algebra {p s θ a b I₀ I₁ T₁₁ T₁₄ T₄₁ T₄₄ z₁₁ z₁₄ z₄₁ z₄₄ : ℝ} (hs : 0 < s) (hsθ : s ^ 2 = θ) :
    p * (I₀ + p * s * I₁) - θ⁻¹ * (p * (p * s * ((s * a) ^ 2 * T₁₁ + s * a * b * T₁₄ + s * a * b * T₄₁ + b ^ 2 * T₄₄))) =
      p * I₀ + p * p * s * (I₁ - ((s * a * (b / (2 * θ)) * (2 * z₁₄) + s * a * (a / s) * z₁₁) +
          (b * (b / (2 * θ)) * (2 * z₄₄) + b * (a / s) * z₄₁))) -
        p * p * s * (a * a * (T₁₁ - z₁₁) + a * (b / s) * ((T₁₄ - z₁₄) + (T₄₁ - z₄₁)) +
          b * (b / (2 * θ)) * (2 * (T₄₄ - z₄₄))) := by
  subst hsθ
  field_simp
  ring

/-- The cancellation at a point for any radius `ρ ≥ δ`. -/
theorem cancel_core {c : RefList} (hc : c.Good) {δ : ℝ} (hδ : 0 < δ) {K : ℝ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 ≤ m) {χ₁ χ₄ : Vec3 → ℝ}
    (h₁ : IsLinSolution m zeta₁ χ₁) (h₄ : IsLinSolution m zeta₄ χ₄) :
    ∃ C ≥ (1 : ℝ), ∀ (ε : ℝ) (F : Ref) (t y : ℝ), AdmAt c ε F t y → ∀ ρ ≥ δ, ∀ lam : ℝ, |lam| ≤ 1 → ∀ at' bt θt ut ay by' : ℝ,
      RefAt K F (F.a t y) (F.rr t y) t y at' bt θt ut ay by' →
        |(∫ v, F.gas t y v * (corrD χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) lam at' bt θt ut (scaledV (F.θ t y) (F.u t y) v) +
        (F.τ t y)⁻¹ * (v 0 - F.u t y) * corrD χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) 0 ay by' (F.b t y) (F.a t y)
          (scaledV (F.θ t y) (F.u t y) v))) -
            quadForm (F.θ t y) (cor F χ₁ χ₄ ρ t y) (F.gas t y)| ≤ C * (F.a t y + F.rr t y) * epsR ρ := by
  obtain ⟨L, hL, hθL⟩ := theta_bounds hc.toConst
  obtain ⟨C₁, hC₁, hp₁⟩ := part_facts₂ hδ hm0 h₁
  obtain ⟨C₄, hC₄, hp₄⟩ := part_facts₂ hδ hm0 h₄
  have b1 : ∀ w, |zeta₁ w| ≤ 3 * ang w ^ (3 : ℝ) := fun w => (poly_bounds w).2.2.2.2.2.1
  have b4 : ∀ w, |zeta₄ w| ≤ 3 * ang w ^ (3 : ℝ) := fun w => (poly_bounds w).2.2.2.2.2.2
  obtain ⟨D₁₁, hD₁₁, t₁₁⟩ := pair_err₂ hδ hm0 h₁ h₁ continuous_zeta₁ b1
  obtain ⟨D₁₄, hD₁₄, t₁₄⟩ := pair_err₂ hδ hm0 h₁ h₄ continuous_zeta₄ b4
  obtain ⟨D₄₁, hD₄₁, t₄₁⟩ := pair_err₂ hδ hm0 h₄ h₁ continuous_zeta₁ b1
  obtain ⟨D₄₄, hD₄₄, t₄₄⟩ := pair_err₂ hδ hm0 h₄ h₄ continuous_zeta₄ b4
  have hcm := hc.m_pos
  set P := c.m⁻¹ with hP
  have hP1 : 1 ≤ P := (one_le_inv₀ hcm).mpr hc.m_le
  set N := P * (C₁ + C₄) + P * P * L * (C₁ + C₄) + P * P * L * (D₁₁ + (D₁₄ + D₄₁) + 2 * D₄₄) with hN
  have hN1 : 1 ≤ N := by
    calc (1 : ℝ) ≤ 1 * (1 + 1) + 1 * 1 * 1 * (1 + 1) + 1 * 1 * 1 * (1 + (1 + 1) + 2 * 1) := by norm_num
      _ ≤ _ := by rw [hN]; gcongr
  refine ⟨N * (2 * L ^ 2 * K ^ 2), ?_, ?_⟩
  · have hL1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have hK1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
    calc (1 : ℝ) ≤ 1 * (2 * 1 * 1) := by norm_num
      _ ≤ _ := by gcongr
  intro ε F t y H ρ hρ lam hlam at' bt θt ut ay by' R
  obtain ⟨hθ0, hτ0, hτ1⟩ := H.gas_facts hc
  have hθb := hθL _ H.box_θ.1 H.box_θ.2
  have hA := R.A0
  have hr : 0 ≤ F.rr t y := (sq_nonneg _).trans R.Ar
  have hs0 : 0 < Real.sqrt (F.θ t y) := Real.sqrt_pos.mpr hθ0
  have hsq : Real.sqrt (F.θ t y) ^ 2 = F.θ t y := Real.sq_sqrt hθ0.le
  obtain ⟨i11, u11⟩ := t₁₁ _ hρ
  obtain ⟨i14, u14⟩ := t₁₄ _ hρ
  obtain ⟨i41, u41⟩ := t₄₁ _ hρ
  obtain ⟨i44, u44⟩ := t₄₄ _ hρ
  set B := 2 * L ^ 2 * K ^ 2 * (F.a t y + F.rr t y) with hB
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6, a7, a8⟩ :=
    coeff_bounds hL hK hA R.Ar hθb R.ba R.bb R.bθt R.but R.bat R.bbt hlam hB
  obtain ⟨⟨d1, d2, d3, _⟩, d5, d6, d7, _⟩ :=
    coeff_bounds hL hK hA R.Ar hθb R.ba R.bb R.bb R.ba R.bay R.bby hlam hB
  have hz : |(0 : ℝ)| ≤ B := by rwa [abs_zero]
  obtain ⟨g1, g2, _, _⟩ := hp₁ _ hρ _ _ _ _ B a1 a2 a3 a4
  obtain ⟨g3, g4, _, _⟩ := hp₄ _ hρ _ _ _ _ B a5 a6 a7 a8
  obtain ⟨_, _, g5, g6⟩ := hp₁ _ hρ _ _ _ 0 B d1 d2 d3 hz
  obtain ⟨_, _, g7, g8⟩ := hp₄ _ hρ _ _ _ 0 B d5 d6 d7 hz
  rw [quad_eq hm0 h₁ h₄ F hδ hρ hθ0 hτ0 i11 i14 i41 i44]
  have he := epsR_pos (ρ)
  -- the integral of the derivatives
  set s := Real.sqrt (F.θ t y) with hs
  let D₀ : Vec3 → ℝ := corrD χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) lam at' bt θt ut
  let D₁ : Vec3 → ℝ := corrD χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) 0 ay by' (F.b t y) (F.a t y)
  have j0 : Integrable (fun w => stdGas w * D₀ w) := by
    refine (g1.add g3).congr (Eventually.of_forall fun w => ?_)
    simp only [D₀, Pi.add_apply]
    rw [corrD_split]
    ring
  have j1 : Integrable (fun w => stdGas w * (w 0 * D₁ w)) := by
    refine (g5.add g7).congr (Eventually.of_forall fun w => ?_)
    simp only [D₁, Pi.add_apply]
    rw [corrD_split0]
    ring
  have k0 := integral_add g1 g3
  have k1 := integral_add g5 g7
  have k0' : ∫ w, stdGas w * D₀ w = _ := Eq.trans
    (integral_congr_ae (Eventually.of_forall fun w => by simp only [D₀]; rw [corrD_split]; ring)) k0
  have k1' : ∫ w, stdGas w * (w 0 * D₁ w) = _ := Eq.trans
    (integral_congr_ae (Eventually.of_forall fun w => by simp only [D₁]; rw [corrD_split0]; ring)) k1
  have hI : (∫ v, F.gas t y v * (corrD χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) lam at' bt θt ut (scaledV (F.θ t y) (F.u t y) v) +
        (F.τ t y)⁻¹ * (v 0 - F.u t y) * corrD χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) 0 ay by' (F.b t y) (F.a t y)
          (scaledV (F.θ t y) (F.u t y) v))) =
      (F.τ t y)⁻¹ * ((∫ w, stdGas w * D₀ w) + (F.τ t y)⁻¹ * s * ∫ w, stdGas w * (w 0 * D₁ w)) := by
    have e : ∀ v, F.gas t y v * (corrD χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) lam at' bt θt ut (scaledV (F.θ t y) (F.u t y) v) +
        (F.τ t y)⁻¹ * (v 0 - F.u t y) * corrD χ₁ χ₄ ρ (F.a t y) (F.b t y) (F.θ t y) 0 ay by' (F.b t y) (F.a t y)
          (scaledV (F.θ t y) (F.u t y) v)) =
        maxwellian (F.τ t y)⁻¹ (F.u t y • e1) (F.θ t y) v *
          (fun w => D₀ w + (F.τ t y)⁻¹ * s * (w 0 * D₁ w)) (scaledV (F.θ t y) (F.u t y) v) := by
      intro v
      have e0 : v 0 - F.u t y = s * scaledV (F.θ t y) (F.u t y) v 0 := by
        unfold scaledV e1
        simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, stdBasis_apply]
        rw [← hs]
        field_simp
        simp
      rw [gas_eq]
      simp only [D₀, D₁]
      rw [e0]
      ring
    simp_rw [e]
    rw [integral_gas_scaled hθ0 _ _ (fun w => D₀ w + (F.τ t y)⁻¹ * s * (w 0 * D₁ w))]
    congr 1
    rw [← integral_const_mul, ← integral_add j0 (j1.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    simp only
    ring
  rw [hI, cancel_algebra (z₁₁ := zMom zeta₁ χ₁) (z₁₄ := zMom zeta₄ χ₁) (z₄₁ := zMom zeta₁ χ₄) (z₄₄ := zMom zeta₄ χ₄) hs0 hsq]
  have E0 : |∫ w, stdGas w * D₀ w| ≤ (C₁ + C₄) * B * epsR ρ := by
    rw [k0']
    exact (aadd g2 g4).trans (le_of_eq (by ring))
  have E1 : |(∫ w, stdGas w * (w 0 * D₁ w)) -
      ((s * F.a t y * (F.b t y / (2 * F.θ t y)) * (2 * zMom zeta₄ χ₁) + s * F.a t y * (F.a t y / s) * zMom zeta₁ χ₁) +
        (F.b t y * (F.b t y / (2 * F.θ t y)) * (2 * zMom zeta₄ χ₄) + F.b t y * (F.a t y / s) * zMom zeta₁ χ₄))| ≤
      (C₁ + C₄) * B * epsR ρ := by
    rw [k1', add_sub_add_comm]
    exact (aadd g6 g8).trans (le_of_eq (by ring))
  have hpb : |(F.τ t y)⁻¹| ≤ P := by rw [abs_of_pos hτ0]; exact hτ1
  have v1 : |F.a t y * F.a t y| ≤ B := by
    have e : F.a t y * F.a t y = s * F.a t y * (F.a t y / s) := by field_simp
    rw [e]
    exact d3
  have v2 : |F.a t y * (F.b t y / s)| ≤ B := by
    have e : F.a t y * (F.b t y / s) = F.b t y * (F.a t y / s) := by ring
    rw [e]
    exact d7
  have h2 : |(2 : ℝ)| ≤ 2 := by norm_num
  have fin := asub (aadd (amul hpb E0) (amul (amul (amul hpb hpb) hθb.1) E1))
    (amul (amul (amul hpb hpb) hθb.1) (aadd (aadd (amul v1 u11) (amul v2 (aadd u14 u41))) (amul d6 (amul h2 u44))))
  refine fin.trans (le_of_eq ?_)
  rw [hN, hB]
  ring

lemma chapman_scaled (F : Ref) (t y : ℝ) (hθ : 0 < F.θ t y) (v : Vec3) :
    chapmanSource F t y v = (F.τ t y)⁻¹ * Real.sqrt (F.θ t y) *
      (Real.sqrt (F.θ t y) * F.a t y * zeta₁ (scaledV (F.θ t y) (F.u t y) v) +
        F.b t y * zeta₄ (scaledV (F.θ t y) (F.u t y) v)) := by
  have hs : 0 < Real.sqrt (F.θ t y) := Real.sqrt_pos.mpr hθ
  have hsq : Real.sqrt (F.θ t y) ^ 2 = F.θ t y := Real.sq_sqrt hθ.le
  have e0 : scaledV (F.θ t y) (F.u t y) v 0 = (Real.sqrt (F.θ t y))⁻¹ * (v 0 - F.u t y) := by
    unfold scaledV e1
    simp [stdBasis_apply]
  have e1' : ‖scaledV (F.θ t y) (F.u t y) v‖ ^ 2 = ‖v - F.u t y • e1‖ ^ 2 / F.θ t y := by
    unfold scaledV
    rw [norm_smul, mul_pow, norm_inv, Real.norm_of_nonneg hs.le, inv_pow, hsq]
    ring
  unfold chapmanSource zeta₁ zeta₄
  rw [e0, e1']
  generalize Real.sqrt (F.θ t y) = s at *
  rw [← hsq]
  field_simp

lemma norm_ang_int {p : ℝ} (hp : 6 < p) {G : Vec3 → ℝ} (hG : Measurable G) (h : weightedSupENNVel p G < ⊤) :
    Integrable fun v => ang v * |G v| := by
  set W := (weightedSupENNVel p G).toReal with hW
  have hae : ∀ᵐ v : Vec3, ang v ^ p * |G v| ≤ W := by
    filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
      (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |G v|))] with v hv
    exact (ENNReal.ofReal_le_iff_le_toReal h.ne).mp hv
  refine ((integrable_ang_rpow_neg (by linarith : (3 : ℝ) < p - 1)).const_mul W).mono'
    (continuous_ang.measurable.mul (continuous_abs.measurable.comp hG)).aestronglyMeasurable ?_
  filter_upwards [hae] with v hv
  have ha := ang_pos v
  have hp0 : 0 < ang v ^ (p - 1) := Real.rpow_pos_of_pos ha _
  rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg ha.le, ← div_eq_mul_inv, le_div_iff₀ hp0]
  calc _ = ang v ^ p * |G v| := by
        rw [Real.rpow_sub_one ha.ne']
        field_simp
    _ ≤ W := hv

/-- The equation for the correction at a point for any radius `ρ ≥ δ`. The number `S` bounds the two functions with the cut-off. -/
theorem linear_core {c : RefList} (hc : c.Good) {δ : ℝ} (hδ : 0 < δ) {K : ℝ} (hK : 1 ≤ K) {m : ℝ} (hm0 : 0 ≤ m) (hm3 : m ≤ 3)
    {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution m zeta₁ χ₁) (h₄ : IsLinSolution m zeta₄ χ₄) :
    ∃ C ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ (ε : ℝ) (F : Ref) (t y : ℝ), AdmAt c ε F t y → ∀ ρ ≥ δ, ∀ S : ℝ, (∀ w, |cutAt ρ χ₁ w| ≤ S) →
      (∀ w, |cutAt ρ χ₄ w| ≤ S) → ∀ at' bt θt ut ay by' : ℝ, RefAt K F (F.a t y) (F.rr t y) t y at' bt θt ut ay by' →
      ∃ ζ : Vec3 → ℝ, Measurable ζ ∧
        (∀ v, |ζ v| ≤ C * F.a t y * ang v ^ (m + 1) *
          ((if κ * ρ ≤ ang v then 1 else 0) + Real.exp (-(κ * ρ ^ 2)))) ∧
        (∀ v, |chapmanSource F t y v - ζ v| ≤ C * F.a t y * ang v * S) ∧
        ∀ G : Vec3 → ℝ, Measurable G → (∃ p > (6 : ℝ), weightedSupENNVel p G < ⊤) →
          2 * ∫ v, Qbilin (F.gas t y) G v * cor F χ₁ χ₄ ρ t y v = ∫ v, G v * (chapmanSource F t y v - ζ v) := by
  obtain ⟨E₁, hE₁, hb₁⟩ := linSol_error₂ hδ hm0 h₁
  obtain ⟨E₄, hE₄, hb₄⟩ := linSol_error₂ hδ hm0 h₄
  obtain ⟨Ka, hKa, hang⟩ := scaledV_ang hc.toConst
  obtain ⟨L, hL, hθL⟩ := theta_bounds hc.toConst
  have hcm := hc.m_pos
  have hcm1 : 1 ≤ c.m⁻¹ := (one_le_inv₀ hcm).mpr hc.m_le
  set C := c.m⁻¹ * L * (L * K * E₁ + K * E₄) * Ka ^ 4 with hC
  have hC1 : 1 ≤ C := by
    have h3 : (1 : ℝ) ≤ Ka ^ 4 := one_le_pow₀ (by linarith)
    calc (1 : ℝ) ≤ 1 * 1 * (1 * 1 * 1 + 1 * 1) * 1 := by norm_num
      _ ≤ _ := by rw [hC]; gcongr
  have hKa0 : 0 < Ka := by linarith
  have hE1 := gMom_nonneg (0 + 1)
  set C₂ := c.m⁻¹ * L * (L * K + K) * (16 * gMom (0 + 1)) * Ka with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C + C₂, by linarith, min (2 * Ka)⁻¹ (1 / 16), lt_min (by positivity) (by norm_num), ?_⟩
  intro ε F t y H ρ hρ S hS₁ hS₄ at' bt θt ut ay by' R
  obtain ⟨hθ0, hτ0, hτ1⟩ := H.gas_facts hc
  have hθb := hθL _ H.box_θ.1 H.box_θ.2
  have hA := R.A0
  have hρ0 : 0 < ρ := by linarith
  set s := Real.sqrt (F.θ t y) with hs
  let Z : Vec3 → ℝ := fun w => (F.τ t y)⁻¹ * s * (s * F.a t y * (zeta₁ w - linL stdGas (cutAt ρ χ₁) w) +
    F.b t y * (zeta₄ w - linL stdGas (cutAt ρ χ₄) w))
  have mZ : Measurable Z := by
    have m1 : Measurable zeta₁ := by unfold zeta₁; fun_prop
    have m4 : Measurable zeta₄ := by unfold zeta₄; fun_prop
    have l1 := measurable_linL continuous_stdGas.measurable (cutAt_contDiff hρ0 h₁.smooth).continuous.measurable
    have l4 := measurable_linL continuous_stdGas.measurable (cutAt_contDiff hρ0 h₄.smooth).continuous.measurable
    exact (((m1.sub l1).const_mul _).add ((m4.sub l4).const_mul _)).const_mul _
  have mS : Measurable (scaledV (F.θ t y) (F.u t y)) := by unfold scaledV; fun_prop
  refine ⟨fun v => Z (scaledV (F.θ t y) (F.u t y) v), mZ.comp mS, fun v => ?_, fun v => ?_, fun G hG ⟨p, hp, hGn⟩ => ?_⟩
  · set w := scaledV (F.θ t y) (F.u t y) v with hw
    have hwv : ang w ≤ Ka * ang v := hang _ _ H.box_θ.1 H.box_u v
    have hv := ang_pos v
    have hw0 := ang_pos w
    set I := (if ρ / 2 ≤ ‖w‖ then (1 : ℝ) else 0) + Real.exp (-(ρ ^ 2 / 16)) with hI
    set J := (if min (2 * Ka)⁻¹ (1 / 16) * ρ ≤ ang v then (1 : ℝ) else 0) +
      Real.exp (-(min (2 * Ka)⁻¹ (1 / 16) * ρ ^ 2)) with hJ
    have hI0 : 0 ≤ I := by
      rw [hI]
      have : (0 : ℝ) ≤ if ρ / 2 ≤ ‖w‖ then (1 : ℝ) else 0 := by split_ifs <;> norm_num
      positivity
    have hIJ : I ≤ J := by
      rw [hI, hJ]
      refine add_le_add ?_ ?_
      · by_cases hS : ρ / 2 ≤ ‖w‖
        · have : min (2 * Ka)⁻¹ (1 / 16) * ρ ≤ ang v := by
            calc _ ≤ (2 * Ka)⁻¹ * ρ := by gcongr; exact min_le_left _ _
              _ = Ka⁻¹ * (ρ / 2) := by field_simp
              _ ≤ Ka⁻¹ * (Ka * ang v) := by
                  gcongr
                  exact (hS.trans (norm_le_ang w)).trans hwv
              _ = ang v := by field_simp
          rw [ite_eq_left hS, ite_eq_left this]
        · rw [ite_eq_right hS]
          split_ifs <;> norm_num
      · refine Real.exp_le_exp.mpr (neg_le_neg ?_)
        calc _ ≤ 1 / 16 * ρ ^ 2 := by gcongr; exact min_le_right _ _
          _ = _ := by ring
    have hpow : ang w ^ (m + 1) ≤ Ka ^ 4 * ang v ^ (m + 1) := by
      calc ang w ^ (m + 1) ≤ (Ka * ang v) ^ (m + 1) := by gcongr
        _ = Ka ^ (m + 1) * ang v ^ (m + 1) := Real.mul_rpow hKa0.le hv.le
        _ ≤ Ka ^ (4 : ℝ) * ang v ^ (m + 1) := by
            gcongr
            · linarith
            · linarith
        _ = _ := by
            have : Ka ^ (4 : ℝ) = Ka ^ 4 := by exact_mod_cast Real.rpow_natCast Ka 4
            rw [this]
    have hτb : |(F.τ t y)⁻¹| ≤ c.m⁻¹ := by rw [abs_of_pos hτ0]; exact hτ1
    have t1 := amul (amul hτb hθb.1) (aadd (amul (amul hθb.1 R.ba) (hb₁ ρ hρ w)) (amul R.bb (hb₄ ρ hρ w)))
    refine (t1.trans ?_).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : C ≤ C + C₂) hA) (Real.rpow_nonneg hv.le _)) (hI0.trans hIJ))
    calc _ = c.m⁻¹ * L * (L * K * E₁ + K * E₄) * F.a t y * (ang w ^ (m + 1) * I) := by ring
      _ ≤ c.m⁻¹ * L * (L * K * E₁ + K * E₄) * F.a t y * (Ka ^ 4 * ang v ^ (m + 1) * J) := by gcongr
      _ = _ := by rw [hC]; ring
  · set w := scaledV (F.θ t y) (F.u t y) v with hw
    have hwv : ang w ≤ Ka * ang v := hang _ _ H.box_θ.1 H.box_u v
    have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS₁ 0)
    have hlin : ∀ X : Vec3 → ℝ, Measurable X → (∀ w, |X w| ≤ S) → |linL stdGas X w| ≤ 16 * gMom (0 + 1) * S * ang w := by
      intro X hX hb
      have h1 := linL_tail (m := 0) (K := S) (ρ := 0) le_rfl hS0 le_rfl hX (fun v => by
        rw [ite_eq_left (norm_nonneg v), Real.rpow_zero, mul_one]; exact hb v) w
      refine h1.trans (le_of_eq ?_)
      rw [zero_div, ite_eq_left (norm_nonneg w), zero_add, Real.rpow_one]
      norm_num
      ring
    have n1 := hlin _ (cutAt_contDiff hρ0 h₁.smooth).continuous.measurable hS₁
    have n4 := hlin _ (cutAt_contDiff hρ0 h₄.smooth).continuous.measurable hS₄
    have hτb : |(F.τ t y)⁻¹| ≤ c.m⁻¹ := by rw [abs_of_pos hτ0]; exact hτ1
    have e : chapmanSource F t y v - Z w = (F.τ t y)⁻¹ * s * (s * F.a t y * linL stdGas (cutAt ρ χ₁) w +
        F.b t y * linL stdGas (cutAt ρ χ₄) w) := by
      rw [chapman_scaled F t y hθ0]
      simp only [Z]
      ring
    change |chapmanSource F t y v - Z w| ≤ _
    rw [e]
    refine (amul (amul hτb hθb.1) (aadd (amul (amul hθb.1 R.ba) n1) (amul R.bb n4))).trans ?_
    have hv := ang_pos v
    calc _ = c.m⁻¹ * L * (L * K + K) * (16 * gMom (0 + 1)) * F.a t y * S * ang w := by ring
      _ ≤ c.m⁻¹ * L * (L * K + K) * (16 * gMom (0 + 1)) * F.a t y * S * (Ka * ang v) := by gcongr
      _ = C₂ * F.a t y * ang v * S := by rw [hC₂]; ring
      _ ≤ _ := by gcongr; linarith
  · obtain ⟨mφ, Kφ, hφ⟩ := corr_measurable_bdd₂ hδ hm0 h₁ h₄ F (y := y) hρ
    have iM : Integrable fun v => ang v * |F.gas t y v| := maxwellian_ang_abs hτ0 hθ0 _
    rw [weak_linear (gas_measurable F t y) iM hG (norm_ang_int hp hG hGn) mφ hφ, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    simp only [Z]
    rw [linL_corr₂ hδ hm0 h₁ h₄ F hρ hθ0, chapman_scaled F t y hθ0]
    ring

end CorrTwo

end GasFollowsEuler
