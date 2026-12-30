-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPoint

public import GasFollowsEuler.Steps.EntropyCrudeAuxD

public import GasFollowsEuler.Steps.ErrSmallAux

public import GasFollowsEuler.Steps.TwoBalanceAuxE

import Mathlib.Tactic

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy (Section 10.4): integrals over `x` at one time
-/

namespace GasFollowsEuler

namespace TwoBal

open MeasureTheory Set Filter BoltzmannRelaxation EntAux

open scoped ENNReal Topology

variable {c : RefList} {δ₁ ε p W t : ℝ} {J : Set ℝ} {R : Ref} {g : Phase → ℝ} {Yc : ℝ → ℝ}

/-- A gas `g(x, v)` with its mass coordinate `Yc(x)`, at one time `t`, and an admissible reference. -/
structure TS (c : RefList) (δ₁ ε : ℝ) (J : Set ℝ) (R : Ref) (p W t : ℝ) (g : Phase → ℝ) (Yc : ℝ → ℝ) : Prop where
  good : c.Good
  adm : IsAdmRef c δ₁ ε J R
  mem : t ∈ J
  hp : 6 < p
  hW : 1 ≤ W
  meas : Measurable g
  nonneg : ∀ z, 0 ≤ g z
  norm : phaseNorm p g ≤ ENNReal.ofReal W
  coord : ∀ x x' : ℝ, Yc x' - Yc x = ∫ r in x..x', dens (fun v => g (r, v))

/-- The density at `x`. -/
noncomputable def rhoX (g : Phase → ℝ) (x : ℝ) : ℝ := dens fun v => g (x, v)

/-- The entropy `𝖾` at `x`. -/
noncomputable def eX (R : Ref) (t : ℝ) (g : Phase → ℝ) (Yc : ℝ → ℝ) (x : ℝ) : ℝ := velEnt (fun v => g (x, v)) (R.gas t (Yc x))

lemma ts_of_sol {t₀ x₀ : ℝ} {I : Set ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ} (hc : c.Good)
    (hR : IsAdmRef c δ₁ ε J R) (hp : 6 < p) (hI : I ⊆ J) (ht : t ∈ I) (ht₀ : t₀ ≤ t) (hf : IsSolution 1 p t₀ I f f₀)
    (hy : IsMassCoord t₀ x₀ I f y) : ∃ W, TS c δ₁ ε J R p W t (f t) (y t) := by
  obtain ⟨W, hW⟩ := hf.bounded t ht
  exact ⟨max W 1, hc, hR, hI ht, hp, le_max_right _ _, f_meas hf.meas t, hf.nonneg t ht,
    (hW t ⟨ht₀, le_rfl⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), hy.space t ht⟩

namespace TS

lemma εI (h : TS c δ₁ ε J R p W t g Yc) : ε ∈ Ioc (0 : ℝ) 1 := adm_ε h.adm

lemma admAt (h : TS c δ₁ ε J R p W t g Yc) (y : ℝ) : AdmAt c ε R t y := h.adm.admAt h.good h.mem y

lemma slice (h : TS c δ₁ ε J R p W t g Yc) : ∀ᵐ x : ℝ, VelAdm p W fun v => g (x, v) := by
  filter_upwards [phase_ae (t₀ := t) (f := fun _ => g) h.norm] with x hx
  exact ⟨h.meas.comp (measurable_const.prodMk measurable_id), fun v => h.nonneg _, hx⟩

lemma fin (h : TS c δ₁ ε J R p W t g Yc) : ∀ᵐ x : ℝ, VelFin fun v => g (x, v) := by
  filter_upwards [h.slice] with x hx using ⟨p, h.hp, W, hx⟩

lemma rho_meas (h : TS c δ₁ ε J R p W t g Yc) : Measurable (rhoX g) :=
  h.meas.stronglyMeasurable.integral_prod_right'.measurable

lemma rho_nonneg (h : TS c δ₁ ε J R p W t g Yc) (x : ℝ) : 0 ≤ rhoX g x := integral_nonneg fun _ => h.nonneg _

lemma rho_loc (h : TS c δ₁ ε J R p W t g Yc) : LocallyIntegrable (rhoX g) := by
  have hW0 : 0 ≤ W := by linarith [h.hW]
  refine (locallyIntegrable_const (W * angInt (p - 2))).mono h.rho_meas.aestronglyMeasurable ?_
  filter_upwards [h.slice] with x hx
  have h1 := adm_int h.hp hW0 hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, rhoX, abs_of_nonneg h1.2.1]
  exact h1.2.2.trans (le_abs_self _)

lemma y_mono (h : TS c δ₁ ε J R p W t g Yc) : Monotone Yc := by
  intro x x' hx
  have h1 := h.coord x x'
  have h2 : 0 ≤ ∫ r in x..x', dens (fun v => g (r, v)) :=
    intervalIntegral.integral_nonneg_of_forall hx fun r => h.rho_nonneg r
  linarith

lemma y_meas (h : TS c δ₁ ε J R p W t g Yc) : Measurable Yc := h.y_mono.measurable

lemma y_deriv (h : TS c δ₁ ε J R p W t g Yc) : ∀ᵐ x : ℝ, HasDerivAt Yc (rhoX g x) x := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral h.rho_loc] with x hx
  have h1 : Yc = fun x' => Yc 0 + ∫ r in (0 : ℝ)..x', rhoX g r := by
    funext x'
    have := h.coord 0 x'
    simp only [rhoX]
    linarith
  rw [h1]
  exact (hx 0).const_add _

/-- The change of variables `dy = ρ dx`. -/
lemma change (h : TS c δ₁ ε J R p W t g Yc) (k : ℝ → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (rhoX g x) * k (Yc x)) ≤ ∫⁻ y, k y := by
  set S : Set ℝ := {x | DifferentiableAt ℝ Yc x} ∩ {x | deriv Yc x = rhoX g x} with hS
  have hSm : MeasurableSet S := (measurableSet_of_differentiableAt ℝ Yc).inter
    (measurableSet_eq_fun (measurable_deriv _) h.rho_meas)
  have hSae : ∀ᵐ x : ℝ, x ∈ S := by
    filter_upwards [h.y_deriv] with x hx
    exact ⟨hx.differentiableAt, hx.deriv⟩
  have h1 := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn (f := Yc) (f' := rhoX g) hSm
    (fun x hx => by
      have h2 := hx.1.hasDerivAt
      rw [show deriv Yc x = rhoX g x from hx.2] at h2
      exact h2.hasDerivWithinAt) (h.y_mono.monotoneOn S) k
  have h3 : volume.restrict S = (volume : Measure ℝ) := Measure.restrict_eq_self_of_ae_mem hSae
  rw [h3] at h1
  rw [← h1]
  exact setLIntegral_le_lintegral _ _

lemma gas_meas (h : TS c δ₁ ε J R p W t g Yc) : Measurable fun z : Phase => R.gas t (Yc z.1) z.2 := by
  have hτ : Continuous (R.τ t) := continuous_iff_continuousAt.2 fun y =>
    ((h.adm.smooth_τ t h.mem y).continuousAt).comp (f := fun y => (t, y)) (by fun_prop)
  have hu : Continuous (R.u t) := continuous_iff_continuousAt.2 fun y =>
    ((h.adm.smooth_u t h.mem y).continuousAt).comp (f := fun y => (t, y)) (by fun_prop)
  have hθ : Continuous (R.θ t) := continuous_iff_continuousAt.2 fun y =>
    ((h.adm.smooth_θ t h.mem y).continuousAt).comp (f := fun y => (t, y)) (by fun_prop)
  have hym : Measurable fun z : Phase => Yc z.1 := h.y_meas.comp measurable_fst
  exact gas_param_meas (hτ.measurable.comp hym).inv (hu.measurable.comp hym) (hθ.measurable.comp hym) measurable_snd

lemma e_meas (h : TS c δ₁ ε J R p W t g Yc) : Measurable (eX R t g Yc) :=
  (relDensity_meas h.meas h.gas_meas).stronglyMeasurable.integral_prod_right'.measurable

end TS

/-- The box of the states of the reference. -/
lemma adm_inBox (hc : c.Good) {y : ℝ} (h : AdmAt c ε R t y) : (R.state t y).InBox (min c.m c.B⁻¹) (max c.B c.m⁻¹) := by
  have hm := hc.m_pos
  have hB : 0 < c.B := by linarith [hc.one_le_B]
  have hτ : 0 < R.τ t y := hm.trans_le h.box_τ.1
  refine ⟨(min_le_right _ _).trans (inv_anti₀ hτ h.box_τ.2), (inv_anti₀ hm h.box_τ.1).trans (le_max_right _ _),
    h.box_u.trans (le_max_left _ _), (min_le_left _ _).trans h.box_θ.1, h.box_θ.2.trans (le_max_left _ _)⟩

lemma box_pos (hc : c.Good) : 0 < min c.m c.B⁻¹ ∧ 1 ≤ max c.B c.m⁻¹ :=
  ⟨lt_min hc.m_pos (inv_pos.mpr (by linarith [hc.one_le_B])), hc.one_le_B.trans (le_max_left _ _)⟩

/-- At almost every `x`: the entropy `𝖾` is the integral in `[0, ∞]` too. -/
lemma TS.e_ae (h : TS c δ₁ ε J R p W t g Yc) : ∀ᵐ x : ℝ, 0 ≤ eX R t g Yc x ∧
    Integrable (fun v => relDensity (g (x, v)) (R.gas t (Yc x) v)) ∧
    (∫⁻ v, ENNReal.ofReal (relDensity (g (x, v)) (R.gas t (Yc x) v))) = ENNReal.ofReal (eX R t g Yc x) := by
  obtain ⟨K, -, hK⟩ := rel_integrable (box_pos h.good).1 (box_pos h.good).2 h.hp h.hW
  filter_upwards [h.slice] with x hx
  obtain ⟨h1, h2, -, h4⟩ := hK _ (adm_inBox h.good (h.admAt (Yc x))) _ hx
  exact ⟨h2, h1, h4⟩

/-- The integral of `𝖾` over a part of the line. -/
lemma TS.e_space (h : TS c δ₁ ε J R p W t g Yc) {Y : Set ℝ} (hY : MeasurableSet Y) {E : ℝ} (hE : 0 ≤ E)
    (hEn : (∫⁻ z in {z : Phase | Yc z.1 ∈ Y}, ENNReal.ofReal (R.θ t (Yc z.1) * relDensity (g z) (R.gas t (Yc z.1) z.2))) ≤
      ENNReal.ofReal E) :
    (∫⁻ x in {x : ℝ | Yc x ∈ Y}, ENNReal.ofReal (eX R t g Yc x)) ≤ ENNReal.ofReal (c.m⁻¹ * E) := by
  have hm := h.good.m_pos
  have hS : MeasurableSet {x : ℝ | Yc x ∈ Y} := h.y_meas hY
  have hrm := relDensity_meas h.meas h.gas_meas
  have hmr : Measurable fun z : Phase => ENNReal.ofReal (relDensity (g z) (R.gas t (Yc z.1) z.2)) := hrm.ennreal_ofReal
  have h1 : (∫⁻ x in {x : ℝ | Yc x ∈ Y}, ENNReal.ofReal (eX R t g Yc x)) =
      ∫⁻ z in {z : Phase | Yc z.1 ∈ Y}, ENNReal.ofReal (relDensity (g z) (R.gas t (Yc z.1) z.2)) := by
    have e1 : {z : Phase | Yc z.1 ∈ Y} = {x : ℝ | Yc x ∈ Y} ×ˢ (univ : Set Vec3) := by ext z; simp
    rw [e1, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hmr.aemeasurable]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h.e_ae] with x hx using hx.2.2.symm
  have h2 : (∫⁻ z in {z : Phase | Yc z.1 ∈ Y}, ENNReal.ofReal (relDensity (g z) (R.gas t (Yc z.1) z.2))) ≤
      ENNReal.ofReal c.m⁻¹ * ∫⁻ z in {z : Phase | Yc z.1 ∈ Y}, ENNReal.ofReal (R.θ t (Yc z.1) *
        relDensity (g z) (R.gas t (Yc z.1) z.2)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h3 : 0 ≤ relDensity (g z) (R.gas t (Yc z.1) z.2) := relDensity_nonneg' (h.nonneg z)
      (gas_pos (box_pos h.good).1 (adm_inBox h.good (h.admAt (Yc z.1))) z.2)
    have h4 := (h.adm.box_θ t h.mem (Yc z.1)).1
    calc _ = c.m⁻¹ * (c.m * relDensity (g z) (R.gas t (Yc z.1) z.2)) := by field_simp
      _ ≤ _ := by gcongr
  rw [h1, ENNReal.ofReal_mul (by positivity)]
  exact h2.trans (mul_le_mul' le_rfl hEn)

/-- Cauchy and Schwarz: the integral of `k(y) 𝖾^{1/2}` where the gas has a density `≥ K⁻¹`. -/
lemma TS.cs (h : TS c δ₁ ε J R p W t g Yc) {K : ℝ} (hK : 0 ≤ K) {k : ℝ → ℝ} (hk : Measurable k) (S : Set ℝ) {E : ℝ} (hE : 0 ≤ E)
    (hES : (∫⁻ x in S, ENNReal.ofReal (eX R t g Yc x)) ≤ ENNReal.ofReal E) :
    (∫⁻ x in S, ENNReal.ofReal (Real.sqrt (K * rhoX g x) * (|k (Yc x)| * Real.sqrt (eX R t g Yc x)))) ≤
      ENNReal.ofReal (Real.sqrt K) * normY k * ENNReal.ofReal (Real.sqrt E) := by
  have m1 : Measurable fun x => ENNReal.ofReal (Real.sqrt (K * rhoX g x) * |k (Yc x)|) :=
    ((Real.continuous_sqrt.measurable.comp (h.rho_meas.const_mul K)).mul
      (continuous_abs.measurable.comp (hk.comp h.y_meas))).ennreal_ofReal
  have m2 : Measurable fun x => ENNReal.ofReal (Real.sqrt (eX R t g Yc x)) :=
    (Real.continuous_sqrt.measurable.comp h.e_meas).ennreal_ofReal
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S) Real.HolderConjugate.two_two m1.aemeasurable m2.aemeasurable
  have hsq : ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal a ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2) := fun a ha => by
    rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num), Real.rpow_two]
  have i1 : (∫⁻ x in S, ENNReal.ofReal (Real.sqrt (K * rhoX g x) * |k (Yc x)|) ^ (2 : ℝ)) ≤
      ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (k y ^ 2) := by
    calc _ ≤ ∫⁻ x, ENNReal.ofReal K * (ENNReal.ofReal (rhoX g x) * ENNReal.ofReal (k (Yc x) ^ 2)) := by
          refine (setLIntegral_le_lintegral _ _).trans (le_of_eq (lintegral_congr fun x => ?_))
          rw [hsq _ (by positivity), mul_pow, Real.sq_sqrt (mul_nonneg hK (h.rho_nonneg x)), sq_abs,
            ← ENNReal.ofReal_mul (h.rho_nonneg x), ← ENNReal.ofReal_mul hK]
          congr 1; ring
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact mul_le_mul' le_rfl (h.change fun y => ENNReal.ofReal (k y ^ 2))
  have i2 : (∫⁻ x in S, ENNReal.ofReal (Real.sqrt (eX R t g Yc x)) ^ (2 : ℝ)) ≤ ENNReal.ofReal E := by
    refine le_trans (lintegral_mono_ae (ae_restrict_of_ae ?_)) hES
    filter_upwards [h.e_ae] with x hx
    rw [hsq _ (Real.sqrt_nonneg _), Real.sq_sqrt hx.1]
  calc _ = ∫⁻ x in S, ((fun x => ENNReal.ofReal (Real.sqrt (K * rhoX g x) * |k (Yc x)|)) *
        fun x => ENNReal.ofReal (Real.sqrt (eX R t g Yc x))) x := by
        refine lintegral_congr fun x => ?_
        simp only [Pi.mul_apply]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ _ := h1
    _ ≤ (ENNReal.ofReal K * ∫⁻ y, ENNReal.ofReal (k y ^ 2)) ^ (1 / 2 : ℝ) * ENNReal.ofReal E ^ (1 / 2 : ℝ) :=
        mul_le_mul' (ENNReal.rpow_le_rpow i1 (by norm_num)) (ENNReal.rpow_le_rpow i2 (by norm_num))
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.ofReal_rpow_of_nonneg hK (by norm_num),
          ENNReal.ofReal_rpow_of_nonneg hE (by norm_num), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
        rfl

/-- The integral of a function of `y` where the gas has a density `≥ K⁻¹`. -/
lemma TS.near_int (h : TS c δ₁ ε J R p W t g Yc) {K : ℝ} (hK : 0 ≤ K) (k : ℝ → ℝ≥0∞) (S : Set ℝ) :
    (∫⁻ x in S, ENNReal.ofReal (K * rhoX g x) * k (Yc x)) ≤ ENNReal.ofReal K * ∫⁻ y, k y := by
  calc _ ≤ ∫⁻ x, ENNReal.ofReal K * (ENNReal.ofReal (rhoX g x) * k (Yc x)) := by
        refine (setLIntegral_le_lintegral _ _).trans (le_of_eq (lintegral_congr fun x => ?_))
        rw [ENNReal.ofReal_mul hK, mul_assoc]
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul' le_rfl (h.change k)

end TwoBal

end GasFollowsEuler
