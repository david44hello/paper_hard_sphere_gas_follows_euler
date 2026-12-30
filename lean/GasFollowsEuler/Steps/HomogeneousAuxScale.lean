-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomogeneousAux

import Mathlib.Tactic

@[expose] public section

/-! # Homogeneous solutions as functions of the velocity, translations and dilations -/

namespace GasFollowsEuler.HomAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Solutions that do not depend on `x` -/

/-- A solution of `∂_t φ = Q(φ, φ)` for functions of the velocity. -/
structure HomSol (p t₀ : ℝ) (I : Set ℝ) (φ : ℝ → Vec3 → ℝ) (g₀ : Vec3 → ℝ) : Prop where
  meas : Measurable (Function.uncurry φ)
  nonneg : ∀ t ∈ I, ∀ v, 0 ≤ φ t v
  bounded : ∀ T ∈ I, ∃ W : ℝ, 0 ≤ W ∧ ∀ t ∈ Icc t₀ T, ∀ᵐ v : Vec3, ang v ^ p * |φ t v| ≤ W
  init : ∀ᵐ v : Vec3, φ t₀ v = g₀ v
  mild : ∀ᵐ v : Vec3, ∀ t ∈ I, IntervalIntegrable (fun s => Q (φ s) v) volume t₀ t ∧
    φ t v = φ t₀ v + ∫ s in t₀..t, Q (φ s) v

lemma homSol_iff {p t₀ : ℝ} {I : Set ℝ} {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} :
    IsSolution 1 p t₀ I (fun τ z => φ τ z.2) (fun z => g₀ z.2) ↔ HomSol p t₀ I φ g₀ := by
  constructor
  · intro h
    refine ⟨?_, fun t ht v => h.nonneg t ht (0, v), fun T hT => ?_, ?_, ?_⟩
    · exact h.meas.comp (by fun_prop : Measurable fun q : ℝ × Vec3 => (q.1, ((0 : ℝ), q.2)))
    · obtain ⟨W, hW⟩ := h.bounded T hT
      refine ⟨max W 0, le_max_right _ _, fun t ht => (hom_phaseNorm_iff (le_max_right _ _) (φ t)).mp ?_⟩
      exact (hW t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · exact hom_ae_vel.mp h.init
    · refine hom_ae_vel.mp ?_
      filter_upwards [h.mild] with z hz t ht
      obtain ⟨h1, h2⟩ := hz t ht
      exact ⟨h1, by simpa using h2⟩
  · intro h
    refine ⟨?_, fun t ht z => h.nonneg t ht z.2, fun T hT => ?_, hom_ae_vel.mpr h.init, ?_⟩
    · exact h.meas.comp (by fun_prop : Measurable fun q : ℝ × Phase => (q.1, q.2.2))
    · obtain ⟨W, hW0, hW⟩ := h.bounded T hT
      exact ⟨W, fun t ht => (hom_phaseNorm_iff hW0 (φ t)).mpr (hW t ht)⟩
    · filter_upwards [hom_ae_vel.mpr h.mild] with z hz t ht
      obtain ⟨h1, h2⟩ := hz t ht
      exact ⟨h1, by simpa using h2⟩

/-! ### Translations and dilations of the velocity -/

/-- `g ↦ g(U + s c)`. -/
def tr (U : Vec3) (s : ℝ) (g : Vec3 → ℝ) (c : Vec3) : ℝ := g (U + s • c)

lemma tr_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (U : Vec3) {s : ℝ} (hs : 0 < s)
    (F : Vec3 → E) : ∫ c, F (U + s • c) = (s ^ 3)⁻¹ • ∫ v, F v := by
  have h1 := Measure.integral_comp_smul_of_nonneg (volume : Measure Vec3) (fun x => F (U + x)) s (hR := hs.le)
  rw [h1, integral_add_left_eq_self F U]
  simp

lemma tr_ae {U : Vec3} {s : ℝ} (hs : 0 < s) {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3, P v) :
    ∀ᵐ c : Vec3, P (U + s • c) := by
  have h1 : Measure.QuasiMeasurePreserving (fun c : Vec3 => s • c) volume volume := by
    refine ⟨by fun_prop, ?_⟩
    have := Measure.map_addHaar_smul (volume : Measure Vec3) hs.ne'
    change Measure.map (fun c : Vec3 => s • c) volume ≪ volume
    rw [this]
    exact Measure.smul_absolutelyContinuous
  have h2 : ∀ᵐ x : Vec3, P (U + x) := (measurePreserving_add_left volume U).quasiMeasurePreserving.ae h
  exact Measure.QuasiMeasurePreserving.ae (f := fun c : Vec3 => s • c) h1 h2

lemma tr_ae_iff {U : Vec3} {s : ℝ} (hs : 0 < s) {P : Vec3 → Prop} :
    (∀ᵐ c : Vec3, P (U + s • c)) ↔ ∀ᵐ v : Vec3, P v := by
  refine ⟨fun h => ?_, tr_ae hs⟩
  have h1 := tr_ae (U := -(s⁻¹ • U)) (inv_pos.mpr hs) h
  filter_upwards [h1] with v hv
  have e : U + s • (-(s⁻¹ • U) + s⁻¹ • v) = v := by
    rw [smul_add, smul_neg, smul_smul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, one_smul]
    abel
  rwa [e] at hv

lemma tr_nu (U : Vec3) {s : ℝ} (hs : 0 < s) (g : Vec3 → ℝ) (c : Vec3) :
    nu g (U + s • c) = s ^ 4 * nu (tr U s g) c := by
  unfold nu
  have h1 := tr_integral U hs fun w => ‖U + s • c - w‖ * g w
  have h2 : ∫ w, ‖U + s • c - w‖ * g w = s ^ 3 * ∫ d, ‖U + s • c - (U + s • d)‖ * g (U + s • d) := by
    rw [h1, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h2, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  have h3 : ‖U + s • c - (U + s • d)‖ = s * ‖c - d‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  simp only [h3, tr]; ring

lemma tr_Qplus (U : Vec3) {s : ℝ} (hs : 0 < s) (g h : Vec3 → ℝ) (c : Vec3) :
    Qplus g h (U + s • c) = s ^ 4 * Qplus (tr U s g) (tr U s h) c := by
  unfold Qplus
  have h1 := tr_integral U hs fun w => ∫ σ : Sphere2, ‖U + s • c - w‖ *
    (g (vPost (U + s • c) w σ.1) * h (wPost (U + s • c) w σ.1)) ∂sphereProb
  have h2 : (∫ w, ∫ σ : Sphere2, ‖U + s • c - w‖ *
      (g (vPost (U + s • c) w σ.1) * h (wPost (U + s • c) w σ.1)) ∂sphereProb) =
      s ^ 3 * ∫ d, ∫ σ : Sphere2, ‖U + s • c - (U + s • d)‖ *
        (g (vPost (U + s • c) (U + s • d) σ.1) * h (wPost (U + s • c) (U + s • d) σ.1)) ∂sphereProb := by
    rw [h1, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  rw [h2, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun d => ?_)
  simp only
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  have h3 : ‖U + s • c - (U + s • d)‖ = s * ‖c - d‖ := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  have h4 : vPost (U + s • c) (U + s • d) σ.1 = U + s • vPost c d σ.1 := by
    unfold vPost; rw [h3]; module
  have h5 : wPost (U + s • c) (U + s • d) σ.1 = U + s • wPost c d σ.1 := by
    unfold wPost; rw [h3]; module
  simp only [h3, h4, h5, tr]; ring

lemma tr_Qbilin (U : Vec3) {s : ℝ} (hs : 0 < s) (g h : Vec3 → ℝ) (c : Vec3) :
    Qbilin g h (U + s • c) = s ^ 4 * Qbilin (tr U s g) (tr U s h) c := by
  unfold Qbilin
  rw [tr_Qplus U hs, tr_Qplus U hs, tr_nu U hs, tr_nu U hs]
  simp only [tr]; ring

lemma hom_nu_smul (a : ℝ) (g : Vec3 → ℝ) (v : Vec3) : nu (fun w => a * g w) v = a * nu g v := by
  unfold nu
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  ring

lemma hom_Qplus_smul (a b : ℝ) (g h : Vec3 → ℝ) (v : Vec3) :
    Qplus (fun w => a * g w) (fun w => b * h w) v = a * b * Qplus g h v := by
  unfold Qplus
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  ring

lemma hom_Qbilin_smul (a b : ℝ) (g h : Vec3 → ℝ) (v : Vec3) :
    Qbilin (fun w => a * g w) (fun w => b * h w) v = a * b * Qbilin g h v := by
  unfold Qbilin
  rw [hom_Qplus_smul, hom_Qplus_smul, hom_nu_smul, hom_nu_smul]
  ring

lemma tr_gas {ρ u θ : ℝ} (hθ : 0 < θ) (c : Vec3) :
    (State.mk ρ u θ).gas (u • e1 + Real.sqrt θ • c) = ρ * (Real.sqrt θ ^ 3)⁻¹ * stdGas c := by
  have hs := Real.sqrt_pos.mpr hθ
  have hs2 : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ.le
  unfold State.gas stdGas maxwellian
  have h1 : ‖u • e1 + Real.sqrt θ • c - u • e1‖ ^ 2 = θ * ‖c‖ ^ 2 := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs, mul_pow, hs2]
  have h2 : (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) = (Real.sqrt θ ^ 3)⁻¹ * (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) hθ.le, mul_one, mul_comm]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hθ.le, ← Real.rpow_neg hθ.le]
    congr 1; push_cast; ring
  simp only
  rw [h1, h2, sub_zero]
  have h3 : -(θ * ‖c‖ ^ 2) / (2 * θ) = -‖c‖ ^ 2 / (2 * 1) := by field_simp
  rw [h3]; ring

/-! ### The weights are comparable -/

lemma tr_ang {m B : ℝ} (hm : 0 < m) : ∃ Λ ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ c : Vec3,
    ang (S.u • e1 + Real.sqrt S.θ • c) ≤ Λ * ang c ∧ ang c ≤ Λ * ang (S.u • e1 + Real.sqrt S.θ • c) := by
  have he : ‖e1‖ = 1 := by unfold e1 stdBasis; simp
  let b := |B|
  let Λ := 1 + b + Real.sqrt b + (1 + b) / Real.sqrt m
  have hsm := Real.sqrt_pos.mpr hm
  have hb : 0 ≤ b := abs_nonneg _
  have h0 : 0 ≤ b + Real.sqrt b + (1 + b) / Real.sqrt m := by positivity
  refine ⟨Λ, by simp only [Λ]; linarith, ?_⟩
  intro S hS c
  obtain ⟨_, _, hu, hθ1, hθ2⟩ := hS
  have hθ : 0 < S.θ := hm.trans_le hθ1
  have hs := Real.sqrt_pos.mpr hθ
  have hs1 : Real.sqrt S.θ ≤ Real.sqrt b := Real.sqrt_le_sqrt (hθ2.trans (le_abs_self _))
  have hs2 : Real.sqrt m ≤ Real.sqrt S.θ := Real.sqrt_le_sqrt hθ1
  have hU : ‖S.u • e1‖ ≤ b := by
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]; exact hu.trans (le_abs_self _)
  have hle : ∀ v : Vec3, ang v ≤ 1 + ‖v‖ := by
    intro v
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [ang_sq]; nlinarith [norm_nonneg v]
  set v := S.u • e1 + Real.sqrt S.θ • c with hv
  have hc1 := one_le_ang c
  have hv1 := one_le_ang v
  constructor
  · have h1 : ‖v‖ ≤ b + Real.sqrt b * ang c := by
      calc ‖v‖ ≤ ‖S.u • e1‖ + ‖Real.sqrt S.θ • c‖ := norm_add_le _ _
        _ ≤ b + Real.sqrt b * ang c := by
          rw [norm_smul (Real.sqrt S.θ) c, Real.norm_eq_abs, abs_of_pos hs]
          exact add_le_add hU (mul_le_mul hs1 (norm_le_ang c) (norm_nonneg _) (Real.sqrt_nonneg _))
    have h2 : (1 + b) * 1 ≤ (1 + b) * ang c := mul_le_mul_of_nonneg_left hc1 (by linarith)
    have h3 : 0 ≤ (1 + b) / Real.sqrt m * ang c := by positivity
    have h4 := hle v
    calc ang v ≤ (1 + b) * ang c + Real.sqrt b * ang c := by linarith
      _ ≤ Λ * ang c := by simp only [Λ]; linarith
  · have h1 : Real.sqrt S.θ * ‖c‖ ≤ ‖v‖ + b := by
      have e : Real.sqrt S.θ • c = v - S.u • e1 := by rw [hv]; abel
      calc Real.sqrt S.θ * ‖c‖ = ‖Real.sqrt S.θ • c‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
        _ ≤ ‖v‖ + ‖S.u • e1‖ := by rw [e]; exact norm_sub_le _ _
        _ ≤ _ := by linarith
    have h2 : ‖c‖ ≤ (1 + b) / Real.sqrt m * ang v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hsm]
      have h3 : ‖c‖ * Real.sqrt m ≤ Real.sqrt S.θ * ‖c‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hs2 (norm_nonneg _)
      have h4 := norm_le_ang v
      nlinarith
    have h4 := hle c
    have h5 : 0 ≤ (b + Real.sqrt b) * ang v := by positivity
    calc ang c ≤ 1 * ang v + (1 + b) / Real.sqrt m * ang v := by linarith
      _ ≤ Λ * ang v := by simp only [Λ]; linarith

lemma tr_weight {p Λ a b x : ℝ} (hp : 0 ≤ p) (ha : 0 < a) (hΛ : 0 ≤ Λ) (h : a ≤ Λ * b) (hb : 0 < b)
    (hx : 0 ≤ x) {A : ℝ} (hA : b ^ p * x ≤ A) : a ^ p * x ≤ Λ ^ p * A := by
  calc a ^ p * x ≤ (Λ * b) ^ p * x := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le h hp) hx
    _ = Λ ^ p * (b ^ p * x) := by rw [Real.mul_rpow hΛ hb.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hA (Real.rpow_nonneg hΛ _)

lemma ii_div {f : ℝ → ℝ} {T α : ℝ} (hα : 0 < α) (h : IntervalIntegrable f volume 0 (T / α)) :
    IntervalIntegrable (fun r => f (r / α)) volume 0 T := by
  have h1 := h.comp_mul_right (c := α⁻¹)
  have e1 : (0 : ℝ) / α⁻¹ = 0 := zero_div _
  have e2 : T / α / α⁻¹ = T := by field_simp
  rw [e1, e2] at h1
  simpa only [div_eq_mul_inv] using h1

/-! ### Moments -/

/-- Integrability of the moments up to the order two. -/
lemma hom_moments {p P : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : VelAdm p P g) (hP : 0 ≤ P) :
    Integrable g ∧ (Integrable fun v => g v • v) ∧ Integrable fun v => ‖v‖ ^ 2 * g v := by
  have hb : ∀ᵐ w : Vec3, g w ≤ P * ang w ^ (-p) := by
    filter_upwards [(hom_velNorm_iff hP g).mp hg.bound] with w hw
    rw [abs_of_nonneg (hg.nonneg w)] at hw
    exact hom_unweight.mp hw
  have hm := hg.meas
  obtain ⟨h2, _⟩ := linS_int_ang_sq hp hm hg.nonneg hb
  have h1 : ∀ w : Vec3, 1 ≤ ang w ^ 2 := fun w => one_le_pow₀ (one_le_ang w)
  refine ⟨h2.mono' hm.aestronglyMeasurable (Eventually.of_forall fun w => ?_),
    h2.mono' (by fun_prop : Measurable fun v => g v • v).aestronglyMeasurable (Eventually.of_forall fun w => ?_),
    h2.mono' (by fun_prop : Measurable fun v => ‖v‖ ^ 2 * g v).aestronglyMeasurable
      (Eventually.of_forall fun w => ?_)⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg w)]
    exact le_mul_of_one_le_left (hg.nonneg w) (h1 w)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hg.nonneg w), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (hg.nonneg w)
    rw [ang_sq]; nlinarith [sq_nonneg (‖w‖ - 1)]
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hg.nonneg w)), ang_sq]
    exact mul_le_mul_of_nonneg_right (by linarith) (hg.nonneg w)

/-- The normalized datum. -/
noncomputable def normG (S : State) (g : Vec3 → ℝ) (c : Vec3) : ℝ :=
  Real.sqrt S.θ ^ 3 / S.ρ * g (S.u • e1 + Real.sqrt S.θ • c)

/-- The normalized solution. -/
noncomputable def normS (S : State) (φ : ℝ → Vec3 → ℝ) (t : ℝ) (c : Vec3) : ℝ :=
  Real.sqrt S.θ ^ 3 / S.ρ * φ (t / (S.ρ * Real.sqrt S.θ)) (S.u • e1 + Real.sqrt S.θ • c)

lemma normG_state {p P : ℝ} (hp : 6 < p) (hP : 0 ≤ P) {g : Vec3 → ℝ} (hg : VelAdm p P g)
    (hρ : 0 < (gasState g).ρ) (hθ : 0 < (gasState g).θ) (hU : meanV g = velU g • e1) :
    dens (normG (gasState g) g) = 1 ∧ meanV (normG (gasState g) g) = 0 ∧ tempV (normG (gasState g) g) = 1 := by
  obtain ⟨i0, i1, i2⟩ := hom_moments hp hg hP
  have hs := Real.sqrt_pos.mpr hθ
  have hs2 : Real.sqrt (gasState g).θ ^ 2 = (gasState g).θ := Real.sq_sqrt hθ.le
  change 0 < dens g at hρ
  have hUs : (gasState g).u • e1 = meanV g := hU.symm
  have e0 : normG (gasState g) g = fun c =>
      Real.sqrt (gasState g).θ ^ 3 / dens g * g (meanV g + Real.sqrt (gasState g).θ • c) := by
    funext c; unfold normG; rw [hUs]; rfl
  set s := Real.sqrt (gasState g).θ
  have hsm : ∀ c : Vec3, c = s⁻¹ • ((meanV g + s • c) - meanV g) := by
    intro c; rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
  have hd : dens (normG (gasState g) g) = 1 := by
    unfold dens
    rw [e0, integral_const_mul, tr_integral (meanV g) hs g, smul_eq_mul]
    change s ^ 3 / dens g * ((s ^ 3)⁻¹ * dens g) = 1
    field_simp
  have hm : meanV (normG (gasState g) g) = 0 := by
    have h1 : ∫ c, normG (gasState g) g c • c = 0 := by
      have h2 : (fun c => normG (gasState g) g c • c) = fun c =>
          (fun v => (s ^ 3 / dens g * s⁻¹) • (g v • v - g v • meanV g)) (meanV g + s • c) := by
        funext c
        rw [e0]
        simp only
        calc _ = (s ^ 3 / dens g * g (meanV g + s • c)) • (s⁻¹ • ((meanV g + s • c) - meanV g)) := by
              rw [← hsm c]
          _ = _ := by module
      rw [h2]
      refine (tr_integral (meanV g) hs
        (fun v => (s ^ 3 / dens g * s⁻¹) • (g v • v - g v • meanV g))).trans ?_
      rw [integral_smul, integral_sub i1 (i0.smul_const _), integral_smul_const]
      have h3 : ∫ v, g v • v = dens g • meanV g := by
        unfold meanV; rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
      rw [h3]
      change _ • _ • (dens g • meanV g - dens g • meanV g) = 0
      rw [sub_self, smul_zero, smul_zero]
    unfold meanV
    rw [h1, smul_zero]
  refine ⟨hd, hm, ?_⟩
  unfold tempV
  rw [hd, hm]
  have h2 : (fun c => ‖c - 0‖ ^ 2 * normG (gasState g) g c) = fun c =>
      (fun v => (s ^ 3 / dens g * (s ^ 2)⁻¹) * (‖v - meanV g‖ ^ 2 * g v)) (meanV g + s • c) := by
    funext c
    rw [e0]
    simp only [sub_zero, add_sub_cancel_left]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    field_simp
  rw [h2]
  have h4 := (tr_integral (meanV g) hs
    (fun v => (s ^ 3 / dens g * (s ^ 2)⁻¹) * (‖v - meanV g‖ ^ 2 * g v))).trans
      (by rw [smul_eq_mul, integral_const_mul])
  have h3 : ∫ v, ‖v - meanV g‖ ^ 2 * g v = 3 * dens g * (gasState g).θ := by
    change _ = 3 * dens g * tempV g
    unfold tempV
    field_simp
  rw [h3, ← hs2] at h4
  refine (congrArg (fun x => (3 * 1)⁻¹ * x) h4).trans ?_
  field_simp

/-- The normalized solution is a solution. -/
lemma normS_sol {p : ℝ} (hp : 0 ≤ p) {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B)
    {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ} (h : HomSol p 0 (Ici 0) φ g₀) :
    HomSol p 0 (Ici 0) (normS S φ) (normG S g₀) := by
  obtain ⟨Λ, hΛ, hΛb⟩ := tr_ang (B := B) hm
  have hρ : 0 < S.ρ := hm.trans_le hS.1
  have hθ : 0 < S.θ := hm.trans_le hS.2.2.2.1
  have hs := Real.sqrt_pos.mpr hθ
  set s := Real.sqrt S.θ with hsdef
  set U := S.u • e1 with hUdef
  have hα : 0 < S.ρ * s := mul_pos hρ hs
  have hκ : 0 < s ^ 3 / S.ρ := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Measurable fun q : ℝ × Vec3 => (q.1 / (S.ρ * s), U + s • q.2) := by fun_prop
    exact (h.meas.comp h1).const_mul _
  · intro t ht c
    exact mul_nonneg hκ.le (h.nonneg _ (div_nonneg ht hα.le) _)
  · intro T hT
    obtain ⟨W, hW, hWb⟩ := h.bounded (T / (S.ρ * s)) (div_nonneg hT hα.le)
    refine ⟨Λ ^ p * (s ^ 3 / S.ρ * W), by positivity, fun t ht => ?_⟩
    have ht' : t / (S.ρ * s) ∈ Icc 0 (T / (S.ρ * s)) :=
      ⟨div_nonneg ht.1 hα.le, div_le_div_of_nonneg_right ht.2 hα.le⟩
    filter_upwards [tr_ae (U := U) hs (hWb _ ht')] with c hc
    refine tr_weight hp (ang_pos c) (by linarith) (hΛb S hS c).2 (ang_pos _) (abs_nonneg _) ?_
    unfold normS
    rw [abs_mul, abs_of_pos hκ]
    have := mul_le_mul_of_nonneg_left hc hκ.le
    linarith
  · filter_upwards [tr_ae (U := U) hs h.init] with c hc
    unfold normS normG
    rw [zero_div, hc]
  · filter_upwards [tr_ae (U := U) hs h.mild] with c hc t ht
    obtain ⟨h1, h2⟩ := hc (t / (S.ρ * s)) (div_nonneg ht hα.le)
    have hQ : ∀ r, Q (normS S φ r) c = s ^ 3 / S.ρ / (S.ρ * s) * Q (φ (r / (S.ρ * s))) (U + s • c) := by
      intro r
      have h3 : normS S φ r = fun c => s ^ 3 / S.ρ * tr U s (φ (r / (S.ρ * s))) c := rfl
      rw [h3, hom_Q_eq, hom_Qbilin_smul, hom_Q_eq, tr_Qbilin U hs]
      field_simp
    have hii := ii_div hα h1
    constructor
    · simp only [hQ]; exact hii.const_mul _
    · simp only [hQ]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (fun r => Q (φ r) (U + s • c)) hα.ne', zero_div, smul_eq_mul]
      unfold normS
      rw [zero_div, ← hUdef, ← hsdef, h2]
      field_simp

/-- The distance to the Maxwellian before and after the normalization. -/
lemma norm_dist {p : ℝ} (hp : 0 ≤ p) {Λ A : ℝ} (hΛ : 1 ≤ Λ) {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ)
    (hΛb : ∀ c : Vec3, ang (S.u • e1 + Real.sqrt S.θ • c) ≤ Λ * ang c ∧
      ang c ≤ Λ * ang (S.u • e1 + Real.sqrt S.θ • c)) (g : Vec3 → ℝ) :
    ((∀ᵐ v : Vec3, ang v ^ p * |g v - S.gas v| ≤ A) →
      ∀ᵐ c : Vec3, ang c ^ p * |normG S g c - stdGas c| ≤ Λ ^ p * (Real.sqrt S.θ ^ 3 / S.ρ * A)) ∧
    ((∀ᵐ c : Vec3, ang c ^ p * |normG S g c - stdGas c| ≤ A) →
      ∀ᵐ v : Vec3, ang v ^ p * |g v - S.gas v| ≤ Λ ^ p * (S.ρ / Real.sqrt S.θ ^ 3 * A)) := by
  have hs := Real.sqrt_pos.mpr hθ
  have hκ : 0 < Real.sqrt S.θ ^ 3 / S.ρ := by positivity
  have hd : ∀ c : Vec3, normG S g c - stdGas c = Real.sqrt S.θ ^ 3 / S.ρ *
      (g (S.u • e1 + Real.sqrt S.θ • c) - S.gas (S.u • e1 + Real.sqrt S.θ • c)) := by
    intro c
    have h1 := tr_gas (ρ := S.ρ) (u := S.u) hθ c
    change S.gas (S.u • e1 + Real.sqrt S.θ • c) = _ at h1
    unfold normG
    rw [h1]; field_simp
  constructor
  · intro h
    filter_upwards [tr_ae (U := S.u • e1) hs h] with c hc
    refine tr_weight hp (ang_pos c) (by linarith) (hΛb c).2 (ang_pos _) (abs_nonneg _) ?_
    rw [hd, abs_mul, abs_of_pos hκ]
    have := mul_le_mul_of_nonneg_left hc hκ.le
    linarith
  · intro h
    refine (tr_ae_iff (U := S.u • e1) hs).mp ?_
    filter_upwards [h] with c hc
    refine tr_weight hp (ang_pos _) (by linarith) (hΛb c).1 (ang_pos _) (abs_nonneg _) ?_
    rw [hd, abs_mul, abs_of_pos hκ] at hc
    have h1 : 0 ≤ S.ρ / Real.sqrt S.θ ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_left hc h1
    refine le_trans (le_of_eq ?_) this
    field_simp

/-- The numbers in the normalization are bounded for the states in a box. -/
lemma box_const {m B : ℝ} (hm : 0 < m) : ∃ Λ ≥ (1 : ℝ), ∃ K ≥ (1 : ℝ), ∃ a > (0 : ℝ), ∀ S : State, S.InBox m B →
    0 < S.ρ ∧ 0 < S.θ ∧ (∀ c : Vec3, ang (S.u • e1 + Real.sqrt S.θ • c) ≤ Λ * ang c ∧
      ang c ≤ Λ * ang (S.u • e1 + Real.sqrt S.θ • c)) ∧
    Real.sqrt S.θ ^ 3 / S.ρ ≤ K ∧ S.ρ / Real.sqrt S.θ ^ 3 ≤ K ∧ a ≤ S.ρ * Real.sqrt S.θ := by
  obtain ⟨Λ, hΛ, hΛb⟩ := tr_ang (B := B) hm
  have hsm := Real.sqrt_pos.mpr hm
  let K1 := Real.sqrt |B| ^ 3 / m
  let K2 := |B| / Real.sqrt m ^ 3
  have hK1 : 0 ≤ K1 := by positivity
  have hK2 : 0 ≤ K2 := by positivity
  refine ⟨Λ, hΛ, 1 + K1 + K2, by linarith, m * Real.sqrt m, by positivity, fun S hS => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hρ : 0 < S.ρ := hm.trans_le h1
  have hθ : 0 < S.θ := hm.trans_le h4
  have hs := Real.sqrt_pos.mpr hθ
  have hs1 : Real.sqrt S.θ ≤ Real.sqrt |B| := Real.sqrt_le_sqrt (h5.trans (le_abs_self _))
  have hs2 : Real.sqrt m ≤ Real.sqrt S.θ := Real.sqrt_le_sqrt h4
  refine ⟨hρ, hθ, hΛb S ⟨h1, h2, h3, h4, h5⟩, ?_, ?_, ?_⟩
  · have : Real.sqrt S.θ ^ 3 / S.ρ ≤ K1 := by
      simp only [K1]; gcongr
    linarith
  · have : S.ρ / Real.sqrt S.θ ^ 3 ≤ K2 := by
      simp only [K2]
      gcongr
      exact h2.trans (le_abs_self _)
    linarith
  · gcongr

lemma normG_adm {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) {Λ K : ℝ} (hΛ : 1 ≤ Λ) {S : State} (hρ : 0 < S.ρ)
    (hθ : 0 < S.θ) (hΛb : ∀ c : Vec3, ang (S.u • e1 + Real.sqrt S.θ • c) ≤ Λ * ang c ∧
      ang c ≤ Λ * ang (S.u • e1 + Real.sqrt S.θ • c)) (hK : Real.sqrt S.θ ^ 3 / S.ρ ≤ K) {g : Vec3 → ℝ}
    (hg : VelAdm p P g) : VelAdm p (Λ ^ p * (K * P)) (normG S g) := by
  have hs := Real.sqrt_pos.mpr hθ
  have hκ : 0 < Real.sqrt S.θ ^ 3 / S.ρ := by positivity
  have hK0 : 0 ≤ K := hκ.le.trans hK
  refine ⟨?_, fun c => mul_nonneg hκ.le (hg.nonneg _), (hom_velNorm_iff (by positivity) _).mpr ?_⟩
  · have h1 : Measurable fun c : Vec3 => S.u • e1 + Real.sqrt S.θ • c := by fun_prop
    exact (hg.meas.comp h1).const_mul _
  · filter_upwards [tr_ae (U := S.u • e1) hs ((hom_velNorm_iff hP g).mp hg.bound)] with c hc
    refine tr_weight hp (ang_pos c) (by linarith) (hΛb c).2 (ang_pos _) (abs_nonneg _) ?_
    unfold normG
    rw [abs_mul, abs_of_pos hκ]
    have h1 := mul_le_mul hK hc (mul_nonneg (Real.rpow_nonneg (ang_pos _).le _) (abs_nonneg _)) hK0
    linarith

/-- A bound for the normalized solution gives one for the solution. -/
lemma norm_back {p : ℝ} (hp : 0 ≤ p) {Λ K : ℝ} (hΛ : 1 ≤ Λ) {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ)
    (hΛb : ∀ c : Vec3, ang (S.u • e1 + Real.sqrt S.θ • c) ≤ Λ * ang c ∧
      ang c ≤ Λ * ang (S.u • e1 + Real.sqrt S.θ • c)) (hK : S.ρ / Real.sqrt S.θ ^ 3 ≤ K)
    {φ : ℝ → Vec3 → ℝ} {t A : ℝ} (hA : 0 ≤ A)
    (h : ∀ᵐ c : Vec3, ang c ^ p * |normS S φ (t * (S.ρ * Real.sqrt S.θ)) c - stdGas c| ≤ A) :
    ∀ᵐ v : Vec3, ang v ^ p * |φ t v - S.gas v| ≤ Λ ^ p * K * A := by
  have hs := Real.sqrt_pos.mpr hθ
  have e : normS S φ (t * (S.ρ * Real.sqrt S.θ)) = normG S (φ t) := by
    funext c
    unfold normS normG
    rw [mul_div_assoc, div_self (by positivity), mul_one]
  rw [e] at h
  filter_upwards [(norm_dist hp hΛ hρ hθ hΛb (φ t) (A := A)).2 h] with v hv
  refine hv.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK hA) (by positivity)

end GasFollowsEuler.HomAux
