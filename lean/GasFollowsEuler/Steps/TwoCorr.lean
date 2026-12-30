-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoRef

public import GasFollowsEuler.Steps.TwoBulk

public import GasFollowsEuler.Steps.TwoCorrAuxB

public import GasFollowsEuler.Steps.TwoCorrAuxC

public import GasFollowsEuler.Steps.LinInverse

public import GasFollowsEuler.Steps.CorrLinear

public import GasFollowsEuler.Steps.CorrCancel

import Mathlib.Tactic

@[expose] public section

/-!
# The correction for admissible references (Section 10.1)

The radius `R(t)`, the correction `φ` with the cut-off at `δ₂ R(t)`, its bounds (10.6) and (10.7), and the two identities (6.15) and
(6.16) of Chapman and Enskog for this cut-off.

The print takes `R = A^{-b}` with `A = min {ε, 1/t}`. This function has a corner at `t = 1/ε`. We take `R = (ε⁻¹ + t)^b`, which is smooth
and lies between `A^{-b}` and `2^b A^{-b}`, so that `∂_t φ` exists at all times.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Definitions -/

/-- `𝗋_* = 𝗋 + 𝖺 A`. -/
noncomputable def Ref.rs (R : Ref) (ε t y : ℝ) : ℝ := R.rr t y + R.a t y * slopeA ε t

/-- The exponent `b ∈ (0, 1/400]` with `100 b ≤ ϖ`. -/
noncomputable def RefList.b (c : RefList) : ℝ := c.ϖ / 400

/-- The radius `R(t) = (ε⁻¹ + t)^b` for the velocities, up to a factor in `[1, 2^b]` the function `A(t)^{-b}` in (10.3). -/
noncomputable def radR (b ε t : ℝ) : ℝ := (ε⁻¹ + t) ^ b

/-- A solution of `𝓛_M χ = ζ` as in Part I, whose first derivatives are in addition Lipschitz continuous with the same weight. This is
the part of Lemma 6.3 on the second derivatives. -/
structure IsLinSolution₂ (m : ℝ) (ζ χ : Vec3 → ℝ) : Prop extends IsLinSolution m ζ χ where
  lip : ∃ C : ℝ, ∀ v w : Vec3, ‖w - v‖ ≤ 1 → ‖fderiv ℝ χ w - fderiv ℝ χ v‖ ≤ C * ‖w - v‖ * ang v ^ m

/-- The correction `φ` in (6.13) with `ϑ₀(|v| / (δ₂ R(t))) χ_i(v)` in place of `χ_i(v)`. -/
noncomputable def phiII (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (δ₂ b ε t y : ℝ) (v : Vec3) : ℝ :=
  corrector χ₁ χ₄ (δ₂ * radR b ε t) (R.a t y) (R.b t y) (R.θ t y) (R.u t y) v

/-- The derivative `∂_t φ + V ∂_y φ`, where `V(v)` is a function of the velocity. -/
noncomputable def phiIIDeriv (R : Ref) (χ₁ χ₄ : Vec3 → ℝ) (δ₂ b ε t y : ℝ) (V : Vec3 → ℝ) (v : Vec3) : ℝ :=
  deriv (fun s => phiII R χ₁ χ₄ δ₂ b ε s y v) t + V v * deriv (fun y' => phiII R χ₁ χ₄ δ₂ b ε t y' v) y

/-! ### The radius -/

private lemma base_pos {ε t : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) : 0 < ε⁻¹ + t := by
  have := inv_pos.2 hε.1
  linarith

private lemma slope_inv {ε t : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) :
    (slopeA ε t)⁻¹ ≤ ε⁻¹ + t ∧ ε⁻¹ + t ≤ 2 * (slopeA ε t)⁻¹ := by
  have hε0 := hε.1
  have h1 : (slopeA ε t)⁻¹ = max 1 (ε * t) * ε⁻¹ := by unfold slopeA; rw [inv_div, div_eq_mul_inv]
  have h2 : ε⁻¹ + t = (1 + ε * t) * ε⁻¹ := by field_simp
  have h3 : 0 ≤ ε * t := by positivity
  have h4 : 0 < ε⁻¹ := inv_pos.2 hε0
  rw [h1, h2, ← mul_assoc]
  constructor
  · refine mul_le_mul_of_nonneg_right (max_le (by linarith) (by linarith)) h4.le
  · refine mul_le_mul_of_nonneg_right ?_ h4.le
    linarith [le_max_left 1 (ε * t), le_max_right 1 (ε * t)]

theorem radR_bounds {b ε t : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) :
    slopeA ε t ^ (-b) ≤ radR b ε t ∧ radR b ε t ≤ 2 * slopeA ε t ^ (-b) := by
  obtain ⟨h1, h2⟩ := slope_inv hε ht
  have hA := slopeA_pos hε.1 t
  have e : slopeA ε t ^ (-b) = (slopeA ε t)⁻¹ ^ b := by rw [Real.rpow_neg hA.le, Real.inv_rpow hA.le]
  have hx := base_pos hε ht
  have hAi : 0 < (slopeA ε t)⁻¹ := by positivity
  rw [e]
  unfold radR
  refine ⟨Real.rpow_le_rpow hAi.le h1 hb.le, ?_⟩
  calc (ε⁻¹ + t) ^ b ≤ (2 * (slopeA ε t)⁻¹) ^ b := Real.rpow_le_rpow hx.le h2 hb.le
    _ = 2 ^ b * (slopeA ε t)⁻¹ ^ b := Real.mul_rpow (by norm_num) hAi.le
    _ ≤ 2 ^ (1 : ℝ) * (slopeA ε t)⁻¹ ^ b := by gcongr; norm_num
    _ = _ := by rw [Real.rpow_one]

theorem one_le_radR {b ε t : ℝ} (hb : 0 < b) (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) : 1 ≤ radR b ε t := by
  have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε.1).2 hε.2
  exact Real.one_le_rpow (by linarith) hb.le

theorem radR_deriv {b ε t : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) :
    ∃ r' : ℝ, HasDerivAt (radR b ε) r' t ∧ 0 ≤ r' ∧ r' ≤ slopeA ε t * radR b ε t := by
  have hx := base_pos hε ht
  have h1 := (((hasDerivAt_id t).const_add ε⁻¹).rpow_const (p := b) (Or.inl (by simpa using hx.ne')))
  refine ⟨_, h1, by simp only [id]; positivity, ?_⟩
  simp only [id]
  unfold radR
  have hA := slopeA_pos hε.1 t
  have h2 : (ε⁻¹ + t)⁻¹ ≤ slopeA ε t := by
    rw [inv_le_comm₀ hx hA]; exact (slope_inv hε ht).1
  have h3 : 0 < (ε⁻¹ + t) ^ b := by positivity
  rw [Real.rpow_sub_one hx.ne', div_eq_mul_inv]
  calc 1 * b * ((ε⁻¹ + t) ^ b * (ε⁻¹ + t)⁻¹) ≤ 1 * 1 * ((ε⁻¹ + t) ^ b * slopeA ε t) := by gcongr
    _ = _ := by ring

/-! ### The two functions `χ₁`, `χ₄` -/

/-- Lemma 6.3 for the two functions, with the Lipschitz bound for the first derivatives. -/
theorem exists_linSolutions₂ (H : CitedInputs) {m : ℝ} (hm : 2 < m) :
    ∃ χ₁ χ₄ : Vec3 → ℝ, IsLinSolution₂ m zeta₁ χ₁ ∧ IsLinSolution₂ m zeta₄ χ₄ := by
  obtain ⟨o₁, o₄⟩ := LinInv.orth_zeta
  obtain ⟨χ₁, h₁⟩ := LinInv.solution H hm (LinInv.src_zeta₁ (by linarith)) o₁
  obtain ⟨χ₄, h₄⟩ := LinInv.solution H hm (LinInv.src_zeta₄ (by linarith)) o₄
  exact ⟨χ₁, χ₄, ⟨h₁, CorrTwo.lip_of_solution H hm (LinInv.src_zeta₁ (by linarith)) h₁⟩,
    ⟨h₄, CorrTwo.lip_of_solution H hm (LinInv.src_zeta₄ (by linarith)) h₄⟩⟩

/-! ### Bounds for the correction -/

open CorrAux CorrTwo

/-- The two derivatives of the correction at a point. -/
private lemma phiII_partials {χ₁ χ₄ : Vec3 → ℝ} (h₁ : ContDiff ℝ 1 χ₁) (h₄ : ContDiff ℝ 1 χ₄) {δ₂ b ε : ℝ} {R : Ref} {t y : ℝ}
    (hδ : 0 < δ₂) (hb : 0 < b) (hb1 : b ≤ 1) (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) (hθ : 0 < R.θ t y) {K A r at' bt θt ut ay by' : ℝ}
    (H : RefAt K R A r t y at' bt θt ut ay by') :
    ∃ lam : ℝ, |lam| ≤ slopeA ε t ∧ ∀ v, deriv (fun s => phiII R χ₁ χ₄ δ₂ b ε s y v) t =
        corrD χ₁ χ₄ (δ₂ * radR b ε t) (R.a t y) (R.b t y) (R.θ t y) lam at' bt θt ut (scaledV (R.θ t y) (R.u t y) v) ∧
      deriv (fun y' => phiII R χ₁ χ₄ δ₂ b ε t y' v) y =
        corrD χ₁ χ₄ (δ₂ * radR b ε t) (R.a t y) (R.b t y) (R.θ t y) 0 ay by' (R.b t y) (R.a t y) (scaledV (R.θ t y) (R.u t y) v) := by
  obtain ⟨r', hr, hr0, hr1⟩ := radR_deriv hb hb1 hε ht
  have hR1 := one_le_radR hb hε ht
  have hR0 : 0 < radR b ε t := by linarith
  have hx := base_pos hε ht
  let ρ : ℝ → ℝ := fun s => if 0 < ε⁻¹ + s then δ₂ * radR b ε s else 1
  have hρ0 : ∀ s, 0 < ρ s := fun s => by
    simp only [ρ]
    split_ifs with h
    · have : 0 < radR b ε s := Real.rpow_pos_of_pos h _
      positivity
    · exact one_pos
  have hev : ∀ᶠ s in 𝓝 t, ρ s = δ₂ * radR b ε s := by
    have h1 : ∀ᶠ s in 𝓝 t, 0 < ε⁻¹ + s := (by fun_prop : Continuous fun s : ℝ => ε⁻¹ + s).continuousAt.eventually (lt_mem_nhds hx)
    filter_upwards [h1] with s hs
    exact ite_eq_left hs
  have hρt : ρ t = δ₂ * radR b ε t := hev.self_of_nhds
  have hρd : HasDerivAt ρ (δ₂ * r') t := (hr.const_mul δ₂).congr_of_eventuallyEq hev
  refine ⟨δ₂ * r' / (δ₂ * radR b ε t), ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [mul_div_mul_left _ _ hδ.ne', abs_of_nonneg (by positivity), div_le_iff₀ hR0]
    exact hr1
  · have h := corrector_hasDerivAt h₁ h₄ hρd H.dat H.dbt H.dθt H.dut hρ0 hθ v
    rw [hρt] at h
    rw [← h.deriv]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [hev] with s hs
    unfold phiII
    rw [hs]
  · have h := corrector_hasDerivAt h₁ h₄ (hasDerivAt_const y (δ₂ * radR b ε t)) H.day H.dby H.dθy H.duy
      (fun _ => by positivity) hθ v
    rw [zero_div] at h
    exact h.deriv

private lemma phiII_contDiffAt {c : RefList} {χ₁ χ₄ : Vec3 → ℝ} (h₁ : ContDiff ℝ 1 χ₁) (h₄ : ContDiff ℝ 1 χ₄) {δ₂ b ε : ℝ} {F : Ref}
    {t y : ℝ} (hδ : 0 < δ₂) (H : AdmAt c ε F t y) (hθ : 0 < F.θ t y) (v : Vec3) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phiII F χ₁ χ₄ δ₂ b ε q.1 q.2 v) (t, y) := by
  have hx : 0 < ε⁻¹ + t := by have := inv_pos.2 H.ε_pos; linarith [H.t_nonneg]
  have hθ0 : F.θ t y ≠ 0 := hθ.ne'
  have ha : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.a q.1 q.2) (t, y) := slope_contDiffAt H.smooth_u
  have hb : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.b q.1 q.2) (t, y) := slope_contDiffAt H.smooth_θ
  have hθ' : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.θ q.1 q.2) (t, y) := H.smooth_θ.of_le (by norm_num)
  have hu : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.u q.1 q.2) (t, y) := H.smooth_u.of_le (by norm_num)
  have hs : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => Real.sqrt (F.θ q.1 q.2)) (t, y) := hθ'.sqrt hθ0
  have hs0 : Real.sqrt (F.θ t y) ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  have hW : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => (Real.sqrt (F.θ q.1 q.2))⁻¹ • (v - F.u q.1 q.2 • e1)) (t, y) :=
    (hs.inv hs0).smul (contDiffAt_const.sub (hu.smul contDiffAt_const))
  have hρ : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => δ₂ * radR b ε q.1) (t, y) := by
    unfold radR
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => ε⁻¹ + q.1) (t, y) := by fun_prop
    exact contDiffAt_const.mul (h1.rpow_const_of_ne hx.ne')
  have hρ0 : 0 < δ₂ * radR b ε t := mul_pos hδ (Real.rpow_pos_of_pos hx _)
  have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (t, y), 0 < ε⁻¹ + q.1 :=
    (by fun_prop : Continuous fun q : ℝ × ℝ => ε⁻¹ + q.1).continuousAt.eventually (lt_mem_nhds hx)
  have hcut : ∀ χ : Vec3 → ℝ, ContDiff ℝ 1 χ → ContDiffAt ℝ 1 (fun q : ℝ × ℝ =>
      cutAt (δ₂ * radR b ε q.1) χ ((Real.sqrt (F.θ q.1 q.2))⁻¹ • (v - F.u q.1 q.2 • e1))) (t, y) := by
    intro χ hχ
    have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ =>
        ‖(Real.sqrt (F.θ q.1 q.2))⁻¹ • (v - F.u q.1 q.2 • e1)‖ ^ 2 / (δ₂ * radR b ε q.1) ^ 2) (t, y) :=
      (hW.norm_sq ℝ).div (hρ.pow 2) (pow_ne_zero 2 hρ0.ne')
    have h2 := (cutEta_contDiff.contDiffAt.comp (t, y) h1).mul (hχ.contDiffAt.comp (t, y) hW)
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    exact cutAt_eq (mul_pos hδ (Real.rpow_pos_of_pos hq _)) χ _
  unfold phiII corrector
  exact ((hs.mul ha).mul (hcut χ₁ h₁)).neg.sub (hb.mul (hcut χ₄ h₄))

/-- The functions with the cut-off vanish for `|w| ≥ 2 ρ`. -/
private lemma cut_zero (χ : Vec3 → ℝ) {ρ : ℝ} (hρ : 0 < ρ) {w : Vec3} (hw : 2 * ρ ≤ ‖w‖) :
    cutAt ρ χ w = 0 ∧ cutDir ρ χ w w = 0 ∧ cutDir ρ χ w e1 = 0 ∧ cutG ρ χ w = 0 ∧ True := by
  have h : 4 ≤ ‖w‖ ^ 2 / ρ ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc 4 * ρ ^ 2 = (2 * ρ) ^ 2 := by ring
      _ ≤ _ := by gcongr
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · rw [cutAt_eq hρ, cutEta_eq_zero h, zero_mul]
  · unfold cutDir; rw [cutEta_deriv_zero' h, cutEta_eq_zero h]; ring
  · unfold cutDir; rw [cutEta_deriv_zero' h, cutEta_eq_zero h]; ring
  · unfold cutG; rw [cutEta_deriv_zero' h]; ring

/-- Three functions with one bound `S` that are Lipschitz continuous on the scale one with the constant `S`. -/
private def Lip3 (ρ S : ℝ) (χ : Vec3 → ℝ) : Prop :=
  ((∀ v, |cutAt ρ χ v| ≤ S) ∧ ∀ v w, ‖w - v‖ ≤ 1 → |cutAt ρ χ w - cutAt ρ χ v| ≤ S * ‖w - v‖) ∧
  ((∀ v, |cutDir ρ χ v v| ≤ S) ∧ ∀ v w, ‖w - v‖ ≤ 1 → |cutDir ρ χ w w - cutDir ρ χ v v| ≤ S * ‖w - v‖) ∧
  ((∀ v, |cutDir ρ χ v e1| ≤ S) ∧ ∀ v w, ‖w - v‖ ≤ 1 → |cutDir ρ χ w e1 - cutDir ρ χ v e1| ≤ S * ‖w - v‖)

private lemma cut_lip_max {ρ Rc D' D : ℝ} {χ : Vec3 → ℝ} (hR : 1 ≤ Rc) (hD : D' ≤ D) (hD1 : 1 ≤ D')
    (h1 : (∀ v, |cutAt ρ χ v| ≤ D' * Rc ^ 3) ∧ ∀ v w, ‖w - v‖ ≤ 1 → |cutAt ρ χ w - cutAt ρ χ v| ≤ D' * Rc ^ 3 * ‖w - v‖)
    (h2 : (∀ v, |cutDir ρ χ v e1| ≤ D' * Rc ^ 3 * ‖e1‖) ∧
      ∀ v w, ‖w - v‖ ≤ 1 → |cutDir ρ χ w e1 - cutDir ρ χ v e1| ≤ D' * Rc ^ 3 * ‖e1‖ * ‖w - v‖)
    (h3 : (∀ v, |cutDir ρ χ v v| ≤ D' * Rc ^ 3) ∧ ∀ v w, ‖w - v‖ ≤ 1 → |cutDir ρ χ w w - cutDir ρ χ v v| ≤ D' * Rc ^ 4 * ‖w - v‖) :
    Lip3 ρ (D * Rc ^ 4) χ := by
  have hR0 : 0 < Rc := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hR34 : Rc ^ 3 ≤ Rc ^ 4 := pow_le_pow_right₀ hR (by norm_num)
  have q1 : D' * Rc ^ 3 ≤ D * Rc ^ 4 := by gcongr
  have q2 : D' * Rc ^ 4 ≤ D * Rc ^ 4 := by gcongr
  rw [e1_norm, mul_one] at h2
  exact ⟨⟨fun v => (h1.1 v).trans q1, fun v w h => (h1.2 v w h).trans (mul_le_mul_of_nonneg_right q1 (norm_nonneg _))⟩,
    ⟨fun v => (h3.1 v).trans q1, fun v w h => (h3.2 v w h).trans (mul_le_mul_of_nonneg_right q2 (norm_nonneg _))⟩,
    ⟨fun v => (h2.1 v).trans q1, fun v w h => (h2.2 v w h).trans (mul_le_mul_of_nonneg_right q1 (norm_nonneg _))⟩⟩

/-- The coefficients in the derivative in the mass coordinate are at most `2 L² K² r`. -/
private lemma coeff_space {L K A r a b θ a' b' θ' u' : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hA : 0 ≤ A) (hAr : A ^ 2 ≤ r)
    (hθ : |Real.sqrt θ| ≤ L ∧ ∀ x X : ℝ, |x| ≤ X → |x / (2 * Real.sqrt θ)| ≤ L * X ∧ |x / (2 * θ)| ≤ L * X ∧
      |x / Real.sqrt θ| ≤ L * X)
    (ha : |a| ≤ K * A) (hb : |b| ≤ K * A) (hθ' : |θ'| ≤ K * A) (hu' : |u'| ≤ K * A) (ha' : |a'| ≤ r) (hb' : |b'| ≤ r)
    {B : ℝ} (hB : B = 2 * L ^ 2 * K ^ 2 * r) :
    (|-(θ' / (2 * Real.sqrt θ) * a + Real.sqrt θ * a')| ≤ B ∧ |Real.sqrt θ * a * (θ' / (2 * θ))| ≤ B ∧
      |Real.sqrt θ * a * (u' / Real.sqrt θ)| ≤ B) ∧
    |-b'| ≤ B ∧ |b * (θ' / (2 * θ))| ≤ B ∧ |b * (u' / Real.sqrt θ)| ≤ B := by
  have hr : 0 ≤ r := (sq_nonneg A).trans hAr
  obtain ⟨hs, hθ⟩ := hθ
  have hL2 : L ≤ L ^ 2 := le_self_pow₀ hL (by norm_num)
  have hL1 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hK1 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have q1 : L ^ 2 * K ^ 2 * A ^ 2 ≤ L ^ 2 * K ^ 2 * r := by gcongr
  have q2 : L * K ^ 2 * A ^ 2 ≤ L ^ 2 * K ^ 2 * r := by gcongr
  have q3 : L * r ≤ L ^ 2 * K ^ 2 * r := by
    calc L * r = L * 1 * r := by ring
      _ ≤ _ := by gcongr
  have q4 : r ≤ L ^ 2 * K ^ 2 * r := by
    calc r = 1 * 1 * r := by ring
      _ ≤ _ := by gcongr
  have h0 : 0 ≤ L ^ 2 * K ^ 2 * r := by positivity
  have hB' : B = 2 * (L ^ 2 * K ^ 2 * r) := by rw [hB]; ring
  rw [hB']
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (aneg (aadd (amul (hθ θ' _ hθ').1 ha) (amul hs ha'))).trans ?_
    linarith
  · refine (amul (amul hs ha) (hθ θ' _ hθ').2.1).trans ?_
    linarith
  · refine (amul (amul hs ha) (hθ u' _ hu').2.2).trans ?_
    linarith
  · refine (aneg hb').trans ?_
    linarith
  · refine (amul hb (hθ θ' _ hθ').2.1).trans ?_
    linarith
  · refine (amul hb (hθ u' _ hu').2.2).trans ?_
    linarith

/-- The derivative in the mass coordinate is Lipschitz continuous in the velocity. -/
private lemma corrD_lip {L K A r a b θ a' b' θ' u' S : ℝ} {χ₁ χ₄ : Vec3 → ℝ} {ρ : ℝ} (hL : 1 ≤ L) (hK : 1 ≤ K) (hA : 0 ≤ A)
    (hAr : A ^ 2 ≤ r)
    (hθ : |Real.sqrt θ| ≤ L ∧ ∀ x X : ℝ, |x| ≤ X → |x / (2 * Real.sqrt θ)| ≤ L * X ∧ |x / (2 * θ)| ≤ L * X ∧
      |x / Real.sqrt θ| ≤ L * X)
    (ha : |a| ≤ K * A) (hb : |b| ≤ K * A) (hθ' : |θ'| ≤ K * A) (hu' : |u'| ≤ K * A) (ha' : |a'| ≤ r) (hb' : |b'| ≤ r)
    (h₁ : Lip3 ρ S χ₁) (h₄ : Lip3 ρ S χ₄) (v w : Vec3) :
    |corrD χ₁ χ₄ ρ a b θ 0 a' b' θ' u' w - corrD χ₁ χ₄ ρ a b θ 0 a' b' θ' u' v| ≤ 36 * L ^ 2 * K ^ 2 * r * S * ‖w - v‖ := by
  have hr : 0 ≤ r := (sq_nonneg A).trans hAr
  have hS : 0 ≤ S := (abs_nonneg _).trans (h₁.1.1 0)
  obtain ⟨⟨c1, c2, c3⟩, c5, c6, c7⟩ := coeff_space hL hK hA hAr hθ ha hb hθ' hu' ha' hb' rfl
  obtain ⟨⟨p1, p1'⟩, ⟨p2, p2'⟩, ⟨p3, p3'⟩⟩ := h₁
  obtain ⟨⟨q1, q1'⟩, ⟨q2, q2'⟩, ⟨q3, q3'⟩⟩ := h₄
  set B := 2 * L ^ 2 * K ^ 2 * r with hB
  have hB0 : 0 ≤ B := by positivity
  rw [corrD_split0, corrD_split0]
  rcases le_total ‖w - v‖ 1 with hd | hd
  · have e : ∀ x1 x2 x3 x5 x6 x7 a1 a2 a3 a5 a6 a7 b1 b2 b3 b5 b6 b7 : ℝ,
        x1 * b1 + x2 * b2 + x3 * b3 + (x5 * b5 + x6 * b6 + x7 * b7) - (x1 * a1 + x2 * a2 + x3 * a3 + (x5 * a5 + x6 * a6 + x7 * a7)) =
          x1 * (b1 - a1) + x2 * (b2 - a2) + x3 * (b3 - a3) + (x5 * (b5 - a5) + x6 * (b6 - a6) + x7 * (b7 - a7)) := by
      intros; ring
    rw [e]
    refine (aadd (aadd (aadd (amul c1 (p1' v w hd)) (amul c2 (p2' v w hd))) (amul c3 (p3' v w hd)))
      (aadd (aadd (amul c5 (q1' v w hd)) (amul c6 (q2' v w hd))) (amul c7 (q3' v w hd)))).trans ?_
    have h0 : 0 ≤ B * (S * ‖w - v‖) := by positivity
    calc _ = 6 * (B * (S * ‖w - v‖)) := by ring
      _ ≤ 18 * (B * (S * ‖w - v‖)) := by linarith
      _ = _ := by rw [hB]; ring
  · have g : ∀ x : Vec3, _ := fun x => aadd (aadd (aadd (amul c1 (p1 x)) (amul c2 (p2 x))) (amul c3 (p3 x)))
      (aadd (aadd (amul c5 (q1 x)) (amul c6 (q2 x))) (amul c7 (q3 x)))
    refine (asub (g w) (g v)).trans ?_
    have h0 : 0 ≤ B * S := by positivity
    calc _ = 12 * (B * S) * 1 := by ring
      _ ≤ 18 * (B * S) * ‖w - v‖ := by gcongr; norm_num
      _ = _ := by rw [hB]; ring

/-- (10.6) and (10.7). Here `⟨v⟩_R = min {⟨v⟩, R}`. The correction vanishes for `|v - ū e₁| ≥ 2 δ₂ θ̄^{1/2} R`. The constant depends only on the
list, on the two functions and on `δ₂`. -/
theorem phiII_bounds {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄)
    {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y →
      (∀ v, ContDiffAt ℝ 1 (fun q : ℝ × ℝ => phiII R χ₁ χ₄ δ₂ c.b ε q.1 q.2 v) (t, y)) ∧
      (∀ v, |phiII R χ₁ χ₄ δ₂ c.b ε t y v| ≤ C * R.a t y * min (ang v) (radR c.b ε t) ^ 3) ∧
      (∀ v, 2 * δ₂ * Real.sqrt (R.θ t y) * radR c.b ε t ≤ ‖v - R.u t y • e1‖ → phiII R χ₁ χ₄ δ₂ c.b ε t y v = 0 ∧
        deriv (fun s => phiII R χ₁ χ₄ δ₂ c.b ε s y v) t = 0 ∧ deriv (fun y' => phiII R χ₁ χ₄ δ₂ c.b ε t y' v) y = 0) ∧
      (∀ v, |deriv (fun s => phiII R χ₁ χ₄ δ₂ c.b ε s y v) t| ≤ C * R.rs ε t y * min (ang v) (radR c.b ε t) ^ 3) ∧
      (∀ v, |deriv (fun y' => phiII R χ₁ χ₄ δ₂ c.b ε t y' v) y| ≤ C * R.rr t y * min (ang v) (radR c.b ε t) ^ 3) ∧
      (∀ v w, |deriv (fun y' => phiII R χ₁ χ₄ δ₂ c.b ε t y' v) y - deriv (fun y' => phiII R χ₁ χ₄ δ₂ c.b ε t y' w) y| ≤
        C * R.rr t y * radR c.b ε t ^ 4 * ‖v - w‖) ∧
      ∀ (v w : Vec3) (σ : Sphere2), |collDiff (phiII R χ₁ χ₄ δ₂ c.b ε t y) v w σ.1| ≤
        C * R.a t y * radR c.b ε t ^ 3 * min 1 (‖v - w‖ ^ 2) := by
  have hδ0 := hδ.1
  have hδ1 := hδ.2
  have hb0 : 0 < c.b := by unfold RefList.b; have := hc.ϖ_pos; positivity
  have hb1 : c.b ≤ 1 := by unfold RefList.b; have := hc.ϖ_le; linarith
  have hc' := hc.toConst
  obtain ⟨K, hK, hKref⟩ := ref_at₂ hc
  obtain ⟨P₁, hP₁, hb₁⟩ := cut_bounds₂ hδ0 h₁.toIsLinSolution
  obtain ⟨P₄, hP₄, hb₄⟩ := cut_bounds₂ hδ0 h₄.toIsLinSolution
  obtain ⟨Ka, hKa, hang⟩ := scaledV_ang hc'
  obtain ⟨L, hL, hθL⟩ := theta_bounds hc'
  obtain ⟨D₁, hD₁, hl₁⟩ := cut_lip hδ0 hδ1.le h₁.toIsLinSolution h₁.lip
  obtain ⟨D₄, hD₄, hl₄⟩ := cut_lip hδ0 hδ1.le h₄.toIsLinSolution h₄.lip
  set P := max P₁ P₄ with hPdef
  have hP : 1 ≤ P := hP₁.trans (le_max_left _ _)
  set D := max D₁ D₄ with hDdef
  have hD : 1 ≤ D := hD₁.trans (le_max_left _ _)
  have hL2 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ hL
  have hK2 : (1 : ℝ) ≤ K ^ 2 := one_le_pow₀ hK
  set C₀ := 9 * L ^ 2 * K ^ 2 * P * Ka ^ 3 with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  set Cl := 36 * L ^ 3 * K ^ 2 * D with hCl
  have hCl0 : 0 ≤ Cl := by positivity
  set Cc := 10 * L ^ 3 * K * D with hCc
  have hCc0 : 0 ≤ Cc := by positivity
  refine ⟨C₀ + Cl + Cc + 1, by linarith, fun ε R t y H => ?_⟩
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨H.ε_pos, H.ε_le⟩
  have ht := H.t_nonneg
  obtain ⟨hθ0, -, -⟩ := H.gas_facts hc
  obtain ⟨at', bt, θt, ut, ay, by', Rf⟩ := hKref ε R t y H
  obtain ⟨lam, hlam, hpart⟩ := phiII_partials (χ₁ := χ₁) (χ₄ := χ₄) h₁.smooth h₄.smooth hδ0 hb0 hb1 hε ht hθ0 Rf
  have hRc := one_le_radR hb0 hε ht
  have hθb := hθL _ H.box_θ.1 H.box_θ.2
  have hA := Rf.A0
  have hr : 0 ≤ R.rr t y := R.rr_nonneg t y
  have hsl := slopeA_pos H.ε_pos t
  have hrs : 0 ≤ R.rs ε t y := by unfold Ref.rs; positivity
  set Rc := radR c.b ε t with hRcdef
  have hRc0 : 0 < Rc := by linarith
  have hρδ : δ₂ ≤ δ₂ * Rc := le_mul_of_one_le_right hδ0.le hRc
  have hρR : δ₂ * Rc ≤ Rc := mul_le_of_le_one_left hRc0.le hδ1.le
  -- the bounds at a velocity
  have hpt : ∀ v, 0 ≤ cutN 3 (δ₂ * Rc) (scaledV (R.θ t y) (R.u t y) v) ∧
      cutN 3 (δ₂ * Rc) (scaledV (R.θ t y) (R.u t y) v) ≤ Ka ^ 3 * min (ang v) Rc ^ 3 := by
    intro v
    refine ⟨cutN_nonneg _ _ _, ?_⟩
    have h := cutN_le₂ (m := 3) (by norm_num) le_rfl hKa hρR hRc (hang _ _ H.box_θ.1 H.box_u v)
    rwa [show min (ang v) Rc ^ (3 : ℝ) = min (ang v) Rc ^ 3 by exact_mod_cast Real.rpow_natCast (min (ang v) Rc) 3] at h
  have hB₁ : ∀ w, |cutAt (δ₂ * Rc) χ₁ w| ≤ P * cutN 3 (δ₂ * Rc) w ∧ |cutDir (δ₂ * Rc) χ₁ w w| ≤ P * cutN 3 (δ₂ * Rc) w ∧
      |cutDir (δ₂ * Rc) χ₁ w e1| ≤ P * cutN 3 (δ₂ * Rc) w ∧ |cutG (δ₂ * Rc) χ₁ w| ≤ P * cutN 3 (δ₂ * Rc) w := by
    intro w
    obtain ⟨_, x1, x2, x3, x4⟩ := hb₁ _ hρδ w
    have h0 := cutN_nonneg 3 (δ₂ * Rc) w
    have hle : P₁ * cutN 3 (δ₂ * Rc) w ≤ P * cutN 3 (δ₂ * Rc) w := by gcongr; exact le_max_left _ _
    refine ⟨x1.trans hle, x2.trans hle, x3.trans hle, x4.trans (le_trans ?_ hle)⟩
    split_ifs
    · exact le_rfl
    · positivity
  have hB₄ : ∀ w, |cutAt (δ₂ * Rc) χ₄ w| ≤ P * cutN 3 (δ₂ * Rc) w ∧ |cutDir (δ₂ * Rc) χ₄ w w| ≤ P * cutN 3 (δ₂ * Rc) w ∧
      |cutDir (δ₂ * Rc) χ₄ w e1| ≤ P * cutN 3 (δ₂ * Rc) w ∧ |cutG (δ₂ * Rc) χ₄ w| ≤ P * cutN 3 (δ₂ * Rc) w := by
    intro w
    obtain ⟨_, x1, x2, x3, x4⟩ := hb₄ _ hρδ w
    have h0 := cutN_nonneg 3 (δ₂ * Rc) w
    have hle : P₄ * cutN 3 (δ₂ * Rc) w ≤ P * cutN 3 (δ₂ * Rc) w := by gcongr; exact le_max_right _ _
    refine ⟨x1.trans hle, x2.trans hle, x3.trans hle, x4.trans (le_trans ?_ hle)⟩
    split_ifs
    · exact le_rfl
    · positivity
  have hmin : ∀ v, 0 ≤ min (ang v) Rc ^ 3 := fun v => pow_nonneg (le_min (ang_pos v).le hRc0.le) 3
  refine ⟨fun v => phiII_contDiffAt h₁.smooth h₄.smooth hδ0 H hθ0 v, fun v => ?_, fun v hv => ?_, fun v => ?_, fun v => ?_, fun v w => ?_,
    fun v w σ => ?_⟩
  · -- the function
    obtain ⟨n0, n1⟩ := hpt v
    set w := scaledV (R.θ t y) (R.u t y) v with hw
    have e : phiII R χ₁ χ₄ δ₂ c.b ε t y v =
        -(Real.sqrt (R.θ t y) * R.a t y * cutAt (δ₂ * Rc) χ₁ w) - R.b t y * cutAt (δ₂ * Rc) χ₄ w := rfl
    rw [e]
    refine (asub (aneg (amul (amul hθb.1 Rf.ba) (hB₁ w).1)) (amul Rf.bb (hB₄ w).1)).trans ?_
    calc L * (K * R.a t y) * (P * cutN 3 (δ₂ * Rc) w) + K * R.a t y * (P * cutN 3 (δ₂ * Rc) w)
        = (L * 1 * K * 1 + 1 ^ 2 * K * 1) * P * R.a t y * cutN 3 (δ₂ * Rc) w := by ring
      _ ≤ (L * L * K * K + L ^ 2 * K * K) * P * R.a t y * (Ka ^ 3 * min (ang v) Rc ^ 3) := by gcongr
      _ = 2 * L ^ 2 * K ^ 2 * P * Ka ^ 3 * R.a t y * min (ang v) Rc ^ 3 := by ring
      _ ≤ C₀ * R.a t y * min (ang v) Rc ^ 3 := by
          have := hmin v
          rw [hC₀]; gcongr; norm_num
      _ ≤ _ := by have := hmin v; gcongr; linarith
  · -- where it vanishes
    have hs : 0 < Real.sqrt (R.θ t y) := Real.sqrt_pos.mpr hθ0
    have hw : 2 * (δ₂ * Rc) ≤ ‖scaledV (R.θ t y) (R.u t y) v‖ := by
      unfold scaledV
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div, le_div_iff₀ hs]
      linarith
    obtain ⟨z1, z2, z3, z4, z5⟩ := cut_zero χ₁ (by positivity : 0 < δ₂ * Rc) hw
    obtain ⟨y1, y2, y3, y4, y5⟩ := cut_zero χ₄ (by positivity : 0 < δ₂ * Rc) hw
    obtain ⟨e1', e2⟩ := hpart v
    refine ⟨?_, ?_, ?_⟩
    · have e : phiII R χ₁ χ₄ δ₂ c.b ε t y v = -(Real.sqrt (R.θ t y) * R.a t y * cutAt (δ₂ * Rc) χ₁ (scaledV (R.θ t y) (R.u t y) v)) -
          R.b t y * cutAt (δ₂ * Rc) χ₄ (scaledV (R.θ t y) (R.u t y) v) := rfl
      rw [e, z1, y1]; ring
    · rw [e1']; unfold corrD; rw [z1, z2, z3, z4, y1, y2, y3, y4]; ring
    · rw [e2]; unfold corrD; rw [z1, z2, z3, z4, y1, y2, y3, y4]; ring
  · -- the derivative in time
    obtain ⟨n0, n1⟩ := hpt v
    rw [(hpart v).1]
    refine (corrD_bound₂ hL hK hP n0 hA Rf.Ar hθb Rf.ba Rf.bb Rf.bθt Rf.but Rf.bat Rf.bbt hlam (hB₁ _) (hB₄ _)).trans ?_
    have hrsd : R.rs ε t y = R.rr t y + R.a t y * slopeA ε t := rfl
    calc _ ≤ 7 * L ^ 2 * K ^ 2 * P * R.rr t y * (Ka ^ 3 * min (ang v) Rc ^ 3) +
          2 * L ^ 2 * K ^ 2 * P * R.a t y * slopeA ε t * (Ka ^ 3 * min (ang v) Rc ^ 3) := by
            have hLL : L ≤ L ^ 2 := le_self_pow₀ hL (by norm_num)
            have hKK : K ≤ K ^ 2 := le_self_pow₀ hK (by norm_num)
            gcongr
      _ ≤ 9 * L ^ 2 * K ^ 2 * P * R.rr t y * (Ka ^ 3 * min (ang v) Rc ^ 3) +
          9 * L ^ 2 * K ^ 2 * P * R.a t y * slopeA ε t * (Ka ^ 3 * min (ang v) Rc ^ 3) := by
            have := hmin v
            gcongr <;> norm_num
      _ = C₀ * R.rs ε t y * min (ang v) Rc ^ 3 := by rw [hC₀, hrsd]; ring
      _ ≤ _ := by have := hmin v; gcongr; linarith
  · -- the derivative in the mass coordinate
    obtain ⟨n0, n1⟩ := hpt v
    rw [(hpart v).2]
    refine (corrD_bound₂ (Λ := 0) hL hK hP n0 hA Rf.Ar hθb Rf.ba Rf.bb Rf.bb Rf.ba Rf.bay Rf.bby (by simp) (hB₁ _) (hB₄ _)).trans ?_
    calc _ = 7 * L ^ 2 * K ^ 2 * P * R.rr t y * cutN 3 (δ₂ * Rc) (scaledV (R.θ t y) (R.u t y) v) := by ring
      _ ≤ 9 * L ^ 2 * K ^ 2 * P * R.rr t y * (Ka ^ 3 * min (ang v) Rc ^ 3) := by gcongr; norm_num
      _ = C₀ * R.rr t y * min (ang v) Rc ^ 3 := by rw [hC₀]; ring
      _ ≤ _ := by have := hmin v; gcongr; linarith
  · -- its Lipschitz bound
    rw [(hpart v).2, (hpart w).2]
    obtain ⟨p1, p2, p3⟩ := hl₁ Rc hRc
    obtain ⟨q1, q2, q3⟩ := hl₄ Rc hRc
    have hlip := corrD_lip (χ₁ := χ₁) (χ₄ := χ₄) (ρ := δ₂ * Rc) (S := D * Rc ^ 4) hL hK hA Rf.Ar hθb Rf.ba Rf.bb Rf.bb Rf.ba Rf.bay Rf.bby
      (cut_lip_max hRc (le_max_left D₁ D₄) hD₁ p1 (p2 e1) p3) (cut_lip_max hRc (le_max_right D₁ D₄) hD₄ q1 (q2 e1) q3)
      (scaledV (R.θ t y) (R.u t y) w) (scaledV (R.θ t y) (R.u t y) v)
    refine hlip.trans ?_
    have hs : 0 < Real.sqrt (R.θ t y) := Real.sqrt_pos.mpr hθ0
    have hd : ‖scaledV (R.θ t y) (R.u t y) v - scaledV (R.θ t y) (R.u t y) w‖ ≤ L * ‖v - w‖ := by
      have h1 := (hθb.2 ‖v - w‖ ‖v - w‖ (by rw [abs_norm])).2.2
      have h2 : ‖v - w‖ / Real.sqrt (R.θ t y) = ‖scaledV (R.θ t y) (R.u t y) v - scaledV (R.θ t y) (R.u t y) w‖ := by
        rw [scaledV_sub hθ0 (R.u t y) v w]; field_simp
      rwa [h2, abs_norm] at h1
    calc _ ≤ 36 * L ^ 2 * K ^ 2 * R.rr t y * (D * Rc ^ 4) * (L * ‖v - w‖) := by gcongr
      _ = Cl * R.rr t y * Rc ^ 4 * ‖v - w‖ := by rw [hCl]; ring
      _ ≤ _ := by gcongr; linarith
  · -- the difference in a collision
    have e : phiII R χ₁ χ₄ δ₂ c.b ε t y = fun v => (fun w => -(Real.sqrt (R.θ t y) * R.a t y) * cutAt (δ₂ * Rc) χ₁ w +
        -R.b t y * cutAt (δ₂ * Rc) χ₄ w) (scaledV (R.θ t y) (R.u t y) v) :=
      funext fun v => corr_scaled₂ R χ₁ χ₄ (δ₂ * Rc) t y v
    set v' := scaledV (R.θ t y) (R.u t y) v with hv'
    set w' := scaledV (R.θ t y) (R.u t y) w with hw'
    have e2 : collDiff (phiII R χ₁ χ₄ δ₂ c.b ε t y) v w σ.1 = -(Real.sqrt (R.θ t y) * R.a t y) * collDiff (cutAt (δ₂ * Rc) χ₁) v' w' σ.1 +
        -R.b t y * collDiff (cutAt (δ₂ * Rc) χ₄) v' w' σ.1 := by
      rw [e]
      unfold collDiff
      simp only [scaledV_vPost hθ0, scaledV_wPost hθ0, ← hv', ← hw']
      ring
    have hρ0 : 0 < δ₂ * Rc := by positivity
    have hsec : ∀ {ζ χ : Vec3 → ℝ} {D' : ℝ}, IsLinSolution 3 ζ χ → D' ≤ D → 1 ≤ D' → (∀ v, |cutAt (δ₂ * Rc) χ v| ≤ D' * Rc ^ 3) →
        (∀ z, ∀ v w, ‖w - v‖ ≤ 1 → |cutDir (δ₂ * Rc) χ w z - cutDir (δ₂ * Rc) χ v z| ≤ D' * Rc ^ 3 * ‖z‖ * ‖w - v‖) →
        |collDiff (cutAt (δ₂ * Rc) χ) v' w' σ.1| ≤ 5 * D * Rc ^ 3 * min 1 (‖v' - w'‖ ^ 2) := by
      intro ζ χ D' h hD' hD'1 i1 i2
      have h1 := collDiff_second (cutAt_contDiff hρ0 h.smooth) (S := D' * Rc ^ 3) (Y := D' * Rc ^ 3) (by positivity) i1
        (fun x x' hx => by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
          rw [_root_.sub_apply, cutDir_eq_fderiv hρ0 h.smooth, cutDir_eq_fderiv hρ0 h.smooth, Real.norm_eq_abs]
          exact (i2 z x x' hx).trans (le_of_eq (by ring))) v' w' σ
      refine h1.trans ?_
      have h2 : 0 ≤ min 1 (‖v' - w'‖ ^ 2) := by positivity
      have h3 : 4 * (D' * Rc ^ 3) + D' * Rc ^ 3 = 5 * D' * Rc ^ 3 := by ring
      rw [h3]
      gcongr
    obtain ⟨p1, p2, -⟩ := hl₁ Rc hRc
    obtain ⟨q1, q2, -⟩ := hl₄ Rc hRc
    have g1 := hsec h₁.toIsLinSolution (le_max_left D₁ D₄) hD₁ p1.1 (fun z => (p2 z).2)
    have g4 := hsec h₄.toIsLinSolution (le_max_right D₁ D₄) hD₄ q1.1 (fun z => (q2 z).2)
    have hd : ‖v' - w'‖ ≤ L * ‖v - w‖ := by
      have hs : 0 < Real.sqrt (R.θ t y) := Real.sqrt_pos.mpr hθ0
      have h1 := (hθb.2 ‖v - w‖ ‖v - w‖ (by rw [abs_norm])).2.2
      have h2 : ‖v - w‖ / Real.sqrt (R.θ t y) = ‖v' - w'‖ := by
        rw [div_eq_iff hs.ne', mul_comm]; exact scaledV_sub hθ0 (R.u t y) v w
      rwa [h2, abs_norm] at h1
    have hm : min 1 (‖v' - w'‖ ^ 2) ≤ L ^ 2 * min 1 (‖v - w‖ ^ 2) := by
      rw [mul_min_of_nonneg _ _ (by positivity), mul_one]
      refine min_le_min hL2 ?_
      calc ‖v' - w'‖ ^ 2 ≤ (L * ‖v - w‖) ^ 2 := by gcongr
        _ = _ := by ring
    rw [e2]
    have hmin1 : 0 ≤ min 1 (‖v - w‖ ^ 2) := by positivity
    refine (aadd (amul (aneg (amul hθb.1 Rf.ba)) g1) (amul (aneg Rf.bb) g4)).trans ?_
    calc _ = (L * K + 1 * K) * 5 * D * R.a t y * Rc ^ 3 * min 1 (‖v' - w'‖ ^ 2) := by ring
      _ ≤ (L * K + L * K) * 5 * D * R.a t y * Rc ^ 3 * (L ^ 2 * min 1 (‖v - w‖ ^ 2)) := by gcongr
      _ = Cc * R.a t y * Rc ^ 3 * min 1 (‖v - w‖ ^ 2) := by rw [hCc]; ring
      _ ≤ _ := by gcongr; linarith

/-- (6.15) for the cut-off: `∫ M̄ (∂_t φ + ρ̄ (v₁ - ū) ∂_y φ) dv` is `𝖠_M̄` up to `C (𝖺 + 𝗋) e^{-κ R²}`. -/
theorem phiII_cancel {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄)
    {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y →
      |(∫ v, R.gas t y v * phiIIDeriv R χ₁ χ₄ δ₂ c.b ε t y (fun v => (R.τ t y)⁻¹ * (v 0 - R.u t y)) v) -
          quadForm (R.θ t y) (phiII R χ₁ χ₄ δ₂ c.b ε t y) (R.gas t y)| ≤
        C * (R.a t y + R.rr t y) * Real.exp (-(κ * radR c.b ε t ^ 2)) := by
  have hδ0 := hδ.1
  have hb0 : 0 < c.b := by unfold RefList.b; have := hc.ϖ_pos; positivity
  have hb1 : c.b ≤ 1 := by unfold RefList.b; have := hc.ϖ_le; linarith
  obtain ⟨K, hK, hKref⟩ := ref_at₂ hc
  obtain ⟨C, hC, hcore⟩ := cancel_core hc hδ0 hK (by norm_num) h₁.toIsLinSolution h₄.toIsLinSolution
  refine ⟨C, hC, δ₂ ^ 2 / 16, by positivity, fun ε R t y H => ?_⟩
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨H.ε_pos, H.ε_le⟩
  have ht := H.t_nonneg
  obtain ⟨hθ0, -, -⟩ := H.gas_facts hc
  obtain ⟨at', bt, θt, ut, ay, by', Rf⟩ := hKref ε R t y H
  obtain ⟨lam, hlam, hpart⟩ := phiII_partials (χ₁ := χ₁) (χ₄ := χ₄) h₁.smooth h₄.smooth hδ0 hb0 hb1 hε ht hθ0 Rf
  have hRc := one_le_radR hb0 hε ht
  have h1 := hcore ε R t y H (δ₂ * radR c.b ε t) (le_mul_of_one_le_right hδ0.le hRc) lam
    (hlam.trans ((slopeA_le H.ε_pos t).trans H.ε_le)) at' bt θt ut ay by' Rf
  have e1' : epsR (δ₂ * radR c.b ε t) = Real.exp (-(δ₂ ^ 2 / 16 * radR c.b ε t ^ 2)) := by
    unfold epsR; congr 1; ring
  rw [e1'] at h1
  have e : (fun v => R.gas t y v * phiIIDeriv R χ₁ χ₄ δ₂ c.b ε t y (fun v => (R.τ t y)⁻¹ * (v 0 - R.u t y)) v) = fun v => R.gas t y v *
      (corrD χ₁ χ₄ (δ₂ * radR c.b ε t) (R.a t y) (R.b t y) (R.θ t y) lam at' bt θt ut (scaledV (R.θ t y) (R.u t y) v) +
        (R.τ t y)⁻¹ * (v 0 - R.u t y) * corrD χ₁ χ₄ (δ₂ * radR c.b ε t) (R.a t y) (R.b t y) (R.θ t y) 0 ay by' (R.b t y) (R.a t y)
          (scaledV (R.θ t y) (R.u t y) v)) := by
    funext v
    unfold phiIIDeriv
    rw [(hpart v).1, (hpart v).2]
  rw [e]
  exact h1

/-- (6.16) for the cut-off, in the weak form: `-𝓛_M̄ φ = 𝖻 - 𝗓`, where `𝖻` is `chapmanSource` and `𝗓` is small and lives at large
velocities. -/
theorem phiII_linear (H : CitedInputs) {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁)
    (h₄ : IsLinSolution₂ 3 zeta₄ χ₄) {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), ∃ κ > (0 : ℝ), ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y →
      ∃ ζ : Vec3 → ℝ, Measurable ζ ∧
        (∀ v, |ζ v| ≤ C * R.a t y * ang v ^ 4 *
          ((if κ * radR c.b ε t ≤ ang v then 1 else 0) + Real.exp (-(κ * radR c.b ε t ^ 2)))) ∧
        (∀ v, |chapmanSource R t y v - ζ v| ≤ C * R.a t y * ang v * radR c.b ε t ^ 3 + |chapmanSource R t y v| *
          (if κ * radR c.b ε t ≤ ang v then 0 else 1)) ∧
        ∀ G : Vec3 → ℝ, Measurable G → (∃ p > (6 : ℝ), weightedSupENNVel p G < ⊤) →
          2 * ∫ v, Qbilin (R.gas t y) G v * phiII R χ₁ χ₄ δ₂ c.b ε t y v = ∫ v, G v * (chapmanSource R t y v - ζ v) := by
  have hδ0 := hδ.1
  have hδ1 := hδ.2
  have hb0 : 0 < c.b := by unfold RefList.b; have := hc.ϖ_pos; positivity
  obtain ⟨K, hK, hKref⟩ := ref_at₂ hc
  obtain ⟨C, hC, κ, hκ, hcore⟩ := linear_core hc hδ0 hK (by norm_num) le_rfl h₁.toIsLinSolution h₄.toIsLinSolution
  obtain ⟨D₁, hD₁, hl₁⟩ := cut_lip hδ0 hδ1.le h₁.toIsLinSolution h₁.lip
  obtain ⟨D₄, hD₄, hl₄⟩ := cut_lip hδ0 hδ1.le h₄.toIsLinSolution h₄.lip
  set D := max D₁ D₄ with hDdef
  have hD : 1 ≤ D := hD₁.trans (le_max_left _ _)
  have hCD : C ≤ C * D := le_mul_of_one_le_right (by linarith) hD
  refine ⟨C * D, hC.trans hCD, κ * δ₂ ^ 2, by positivity, fun ε R t y H => ?_⟩
  have hε : ε ∈ Ioc (0 : ℝ) 1 := ⟨H.ε_pos, H.ε_le⟩
  have ht := H.t_nonneg
  obtain ⟨at', bt, θt, ut, ay, by', Rf⟩ := hKref ε R t y H
  have hRc := one_le_radR hb0 hε ht
  set Rc := radR c.b ε t with hRcdef
  have hRc0 : 0 < Rc := by linarith
  have hA := H.a_nonneg
  obtain ⟨ζ, z1, z2, z3, z4⟩ := hcore ε R t y H (δ₂ * Rc) (le_mul_of_one_le_right hδ0.le hRc) (D * Rc ^ 3)
    (fun w => ((hl₁ Rc hRc).1.1 w).trans (by gcongr; exact le_max_left _ _))
    (fun w => ((hl₄ Rc hRc).1.1 w).trans (by gcongr; exact le_max_right _ _)) at' bt θt ut ay by' Rf
  refine ⟨ζ, z1, fun v => (z2 v).trans ?_, fun v => (z3 v).trans ?_, z4⟩
  · have hv := ang_pos v
    have e4 : ang v ^ ((3 : ℝ) + 1) = ang v ^ 4 := by
      rw [show (3 : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have e5 : Real.exp (-(κ * (δ₂ * Rc) ^ 2)) = Real.exp (-(κ * δ₂ ^ 2 * Rc ^ 2)) := by congr 1; ring
    have hle : κ * δ₂ ^ 2 * Rc ≤ κ * (δ₂ * Rc) := by
      have : δ₂ ^ 2 ≤ δ₂ := by nlinarith
      calc κ * δ₂ ^ 2 * Rc ≤ κ * δ₂ * Rc := by gcongr
        _ = _ := by ring
    have hif : (if κ * (δ₂ * Rc) ≤ ang v then (1 : ℝ) else 0) ≤ if κ * δ₂ ^ 2 * Rc ≤ ang v then 1 else 0 := by
      split_ifs with i1 i2 i2
      · exact le_rfl
      · exact absurd (hle.trans i1) i2
      · exact zero_le_one
      · exact le_rfl
    rw [e4, e5]
    have h0 : (0 : ℝ) ≤ if κ * (δ₂ * Rc) ≤ ang v then 1 else 0 := by split_ifs <;> norm_num
    gcongr
  · have hv := ang_pos v
    have h0 : 0 ≤ |chapmanSource R t y v| * (if κ * δ₂ ^ 2 * Rc ≤ ang v then (0 : ℝ) else 1) := by
      split_ifs <;> positivity
    have e : C * R.a t y * ang v * (D * Rc ^ 3) = C * D * R.a t y * ang v * Rc ^ 3 := by ring
    rw [e]; linarith

end GasFollowsEuler
