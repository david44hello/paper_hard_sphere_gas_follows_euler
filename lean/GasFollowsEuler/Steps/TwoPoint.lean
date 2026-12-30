-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPointMuch

public import GasFollowsEuler.Steps.TwoPointFar

public import GasFollowsEuler.Steps.TwoPointNear

public import GasFollowsEuler.Steps.TwoCorr

public import GasFollowsEuler.Steps.TwoPress

public import GasFollowsEuler.Steps.TwoFluxBound

public import GasFollowsEuler.Steps.Square

import GasFollowsEuler.Steps.EntropyCutoffAuxG

import GasFollowsEuler.Steps.TwoSpike

import Mathlib.Tactic

@[expose] public section

/-!
# The pointwise bound (Section 10.3, Proposition 10.2)

At one point `(t, x)` the gas is a function `g(v) ≥ 0` with a finite norm, and the reference is taken at any point `(t, y)`. No
constant depends on the norm of `g`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The errors are not negative -/

private lemma tp_err_nonneg {c : RefList} {ε : ℝ} {R : Ref} {t y rs zs bs : ℝ} (hR : AdmAt c ε R t y) (hE : ErrBounds R ε t y rs zs bs)
    {g : Vec3 → ℝ} (h0 : ∀ v, 0 ≤ g v) (he : 0 ≤ velEnt g (R.gas t y)) (κ₀ : ℝ) :
    0 ≤ errOne c.b ε t rs zs (velEnt g (R.gas t y)) + errTwo κ₀ R c.b ε t y bs g + errThree κ₀ R c.b ε t y g := by
  have hA := slopeA_pos hR.ε_pos t
  have ha := hR.a_nonneg
  have hr : 0 ≤ R.rs ε t y := add_nonneg (R.rr_nonneg t y) (mul_nonneg ha hA.le)
  have hrs : 0 ≤ rs := hr.trans hE.rs
  have hzs : 0 ≤ zs := (abs_nonneg _).trans hE.zs
  have hbs := hE.bs_nonneg
  have hrad : 0 ≤ radR c.b ε t := by
    unfold radR
    exact Real.rpow_nonneg (add_nonneg (inv_nonneg.2 hR.ε_pos.le) hR.t_nonneg) _
  have hbr : 0 ≤ bulkRadius g := Real.sInf_nonneg fun r hr => hr.1
  have h1 : 0 ≤ errOne c.b ε t rs zs (velEnt g (R.gas t y)) := by unfold errOne; positivity
  have h2 : 0 ≤ errTwo κ₀ R c.b ε t y bs g := by unfold errTwo; split_ifs <;> positivity
  have h3 : 0 ≤ errThree κ₀ R c.b ε t y g := by unfold errThree; split_ifs <;> positivity
  linarith

/-- The claim is weaker for a smaller `c₃` and a larger `C`. -/
private lemma tp_mono {c₃ c₃' C C' κ₀ : ℝ} {R : Ref} {χ₁ χ₄ : Vec3 → ℝ} {δ₂ b ε t y rs zs bs : ℝ} {g : Vec3 → ℝ}
    (h : PointBound c₃ C κ₀ R χ₁ χ₄ δ₂ b ε t y rs zs bs g) (hc : c₃' ≤ c₃) (hC : C ≤ C')
    (hE : 0 ≤ errOne b ε t rs zs (velEnt g (R.gas t y)) + errTwo κ₀ R b ε t y bs g + errThree κ₀ R b ε t y g) :
    PointBound c₃' C' κ₀ R χ₁ χ₄ δ₂ b ε t y rs zs bs g := by
  intro hD
  obtain ⟨h1, h2⟩ := h hD
  refine ⟨h1, h2.trans ?_⟩
  have h3 := mul_le_mul_of_nonneg_right hC hE
  have h4 := mul_le_mul_of_nonneg_right hc (ENNReal.toReal_nonneg (a := sharpProd κ₀ R χ₁ χ₄ δ₂ b ε t y g))
  linarith

/-! ### Vacuum -/

private lemma tp_ae_zero {g : Vec3 → ℝ} (hg : VelFin g) (h0 : dens g = 0) : g =ᵐ[volume] 0 := by
  obtain ⟨p, hp, W, hW⟩ := hg
  have h1 : VelAdm p (max W 0) g := ⟨hW.meas, hW.nonneg, hW.bound.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))⟩
  exact ec_ae_zero hp (le_max_right _ _) h1 h0

private lemma tp_entProd_zero {g : Vec3 → ℝ} (hm : Measurable g) (h : g =ᵐ[volume] 0) : entProd g = 0 := by
  have h1 : ∀ᵐ v : Vec3, g v = 0 := h
  have hdm : Measurable fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
      dissipTerm (g q.1.1 * g q.1.2) (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) := by
    refine Measurable.mul (by fun_prop) (ts_diss_meas.comp (Measurable.prodMk ?_ ?_))
    · exact (hm.comp (measurable_fst.comp measurable_fst)).mul (hm.comp (measurable_snd.comp measurable_fst))
    · exact (hm.comp measurable_vPost_triple).mul (hm.comp measurable_wPost_triple)
  have hpre : ∀ᵐ q : (Vec3 × Vec3) × Sphere2 ∂collMeasure, g q.1.1 = 0 := by
    unfold collMeasure
    exact Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae h1)
  have h2 : (∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
      dissipTerm (g q.1.1 * g q.1.2) (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) ∂collMeasure) = 0 := by
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hpre, ts_ae_post h1] with q hq hq'
    by_cases hne : q.1.1 = q.1.2
    · simp [hne]
    · have h3 := (hq' hne).1
      simp [hq, h3, dissipTerm]
  rw [collMeasure, lintegral_prod _ hdm.aemeasurable, lintegral_prod _ hdm.lintegral_prod_right'.aemeasurable] at h2
  rw [entProd, h2, mul_zero]

private lemma tp_vacuum {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁)
    (h₄ : IsLinSolution₂ 3 zeta₄ χ₄) {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) {ε : ℝ} {R : Ref} {t y : ℝ} (hR : AdmAt c ε R t y)
    {g : Vec3 → ℝ} (hg : VelFin g) (h0 : dens g = 0) :
    entProd g = 0 ∧ velEnt g (R.gas t y) = (R.τ t y)⁻¹ ∧ pointT R χ₁ χ₄ δ₂ c.b ε t y g ≤ 0 := by
  have hz : ∀ᵐ v : Vec3, g v = 0 := tp_ae_zero hg h0
  have hm : Measurable g := by obtain ⟨p, _, W, hW⟩ := hg; exact hW.meas
  have hD := tp_entProd_zero hm hz
  obtain ⟨hθ, hρ, -⟩ := hR.gas_facts hc
  have hτ : 0 < R.τ t y := inv_pos.1 hρ
  refine ⟨hD, ?_, ?_⟩
  · refine Eq.trans ?_ (integral_maxwellian (ρ := (R.τ t y)⁻¹) hθ (R.u t y • e1))
    unfold velEnt
    refine integral_congr_ae ?_
    filter_upwards [hz] with v hv
    rw [hv]
    simp [relDensity]
    rfl
  · have hmf : massFlux g = 0 := by
      unfold massFlux
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with v hv
      simp [hv]
    have hder : (∫ v, g v * phiIIDeriv R χ₁ χ₄ δ₂ c.b ε t y (fun v => v 0 * dens g - massFlux g) v) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hz] with v hv
      simp [hv]
    obtain ⟨C, -, hC⟩ := quadForm_upper hc h₁ h₄ hδ
    have h1 := collision_upper hc h₁ h₄ hδ ε R t y hR hg (by rw [hD]; simp)
    have h2 := (hC ε R t y hR g hg).2.2
    have h3 : (∫ p : Vec3 × Vec3, ‖p.1 - p.2‖ * min 1 (‖p.1 - p.2‖ ^ 2) ^ 2 * (g p.1 * g p.2)) = 0 := by
      refine integral_eq_zero_of_ae ?_
      have h4 : ∀ᵐ p : Vec3 × Vec3, g p.1 = 0 := Measure.quasiMeasurePreserving_fst.ae hz
      filter_upwards [h4] with p hp
      simp [hp]
    rw [h3, mul_zero] at h2
    rw [hD] at h1
    simp only [ENNReal.toReal_zero, mul_zero, zero_add] at h1
    have hp : 0 ≤ R.a t y * (5 / 3 * (pressureFn (R.τ t y) (R.ent t y) / R.τ t y)) := by
      refine mul_nonneg hR.a_nonneg (mul_nonneg (by norm_num) (div_nonneg ?_ hτ.le))
      unfold pressureFn
      positivity
    unfold pointT balance macroP
    rw [hder, h0, hmf]
    simp only [↓reduceIte, zero_mul, sub_zero, add_zero]
    linarith

/-- **Proposition 10.2** for every small number `κ₀`: there are small constants `δ₂` and `ε₁` such that for `ε ≤ ε₁` at every point
`𝖳 ≤ -c 𝔇^♯ + C (𝖤₁ + 𝖤₂ + 𝖤₃)`, if `𝔇 < ∞`, and `𝔇 ≤ 2 𝔇^♯ + C 𝖺²`, where the last term is there only if the gas is near the wave. -/
theorem pointwise_bound_small (H : CitedInputs) {c : RefList} (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁)
    (h₄ : IsLinSolution₂ 3 zeta₄ χ₄) :
    ∃ κ₁ ∈ Ioc (0 : ℝ) 1, ∀ κ₀ ∈ Ioc 0 κ₁, ∃ δ₂ ∈ Ioo (0 : ℝ) 1, ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ c₃ > (0 : ℝ), ∃ C ≥ (1 : ℝ),
      ∀ (ε : ℝ) (R : Ref) (t y : ℝ), AdmAt c ε R t y → ε ≤ ε₁ →
        ∀ rs zs bs : ℝ, ErrBounds R ε t y rs zs bs → ∀ g : Vec3 → ℝ, VelFin g →
          PointBound c₃ C κ₀ R χ₁ χ₄ δ₂ c.b ε t y rs zs bs g ∧
          entProd g ≤ 2 * sharpProd κ₀ R χ₁ χ₄ δ₂ c.b ε t y g +
            (open scoped Classical in if NearWave κ₀ R t y g then ENNReal.ofReal (C * R.a t y ^ 2) else 0) := by
  classical
  obtain ⟨κa, hκa, Ha⟩ := point_much H hc h₁ h₄
  obtain ⟨κb, hκb, Hb⟩ := point_far H hc h₁ h₄
  obtain ⟨κc, hκc, Hc⟩ := point_near H hc h₁ h₄
  obtain ⟨Cm, -, hCm⟩ := point_moments hc
  have hB : 0 < c.B := by linarith [hc.one_le_B]
  refine ⟨min (min κa κb) (min κc (1 / (2 * c.B))), ⟨lt_min (lt_min hκa.1 hκb.1) (lt_min hκc.1 (by positivity)),
    ((min_le_left _ _).trans (min_le_left _ _)).trans hκa.2⟩, ?_⟩
  rintro κ₀ ⟨hκpos, hκle⟩
  have k1 : κ₀ ≤ κa := (hκle.trans (min_le_left _ _)).trans (min_le_left _ _)
  have k2 : κ₀ ≤ κb := (hκle.trans (min_le_left _ _)).trans (min_le_right _ _)
  have k3 : κ₀ ≤ κc := (hκle.trans (min_le_right _ _)).trans (min_le_left _ _)
  have k4 : κ₀ ≤ 1 / (2 * c.B) := (hκle.trans (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨δ₃, hδ₃, Hc'⟩ := Hc κ₀ ⟨hκpos, k3⟩
  obtain ⟨εc, hεc, cc, hcc, Cc, hCc, Hc''⟩ := Hc' δ₃ ⟨hδ₃.1, le_rfl⟩
  obtain ⟨εa, hεa, ca, hca, Ca, hCa, Ha'⟩ := Ha κ₀ ⟨hκpos, k1⟩ δ₃ hδ₃
  obtain ⟨εb, hεb, cb, hcb, Cb, hCb, Hb'⟩ := Hb κ₀ ⟨hκpos, k2⟩ δ₃ hδ₃
  refine ⟨δ₃, hδ₃, min εa (min εb εc), ⟨lt_min hεa.1 (lt_min hεb.1 hεc.1), (min_le_left _ _).trans hεa.2⟩,
    min ca (min cb cc), lt_min hca (lt_min hcb hcc), max Ca (max Cb Cc), hCa.trans (le_max_left _ _), ?_⟩
  intro ε R t y hR hε rs zs bs hE g hg
  have e1 : ε ≤ εa := hε.trans (min_le_left _ _)
  have e2 : ε ≤ εb := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e3 : ε ≤ εc := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hg0 : ∀ v, 0 ≤ g v := by obtain ⟨p, _, W, hW⟩ := hg; exact hW.nonneg
  have hge := (hCm ε R t y hR g hg).1
  have herr := tp_err_nonneg hR hE hg0 hge κ₀
  have hC1 : (1 : ℝ) ≤ max Ca (max Cb Cc) := hCa.trans (le_max_left _ _)
  have htriv : ¬ (NearWave κ₀ R t y g ∧ entProd (bulkScale g) ≤ ENNReal.ofReal (radR c.b ε t ^ 16)⁻¹) →
      entProd g ≤ 2 * sharpProd κ₀ R χ₁ χ₄ δ₃ c.b ε t y g +
        (if NearWave κ₀ R t y g then ENNReal.ofReal (max Ca (max Cb Cc) * R.a t y ^ 2) else 0) := fun h => by
    have h1 : sharpProd κ₀ R χ₁ χ₄ δ₃ c.b ε t y g = entProd g := by unfold sharpProd; rw [if_neg h]
    rw [h1]
    exact (le_mul_of_one_le_left zero_le one_le_two).trans le_self_add
  rcases (integral_nonneg hg0 : 0 ≤ dens g).eq_or_lt with hd | hd
  · obtain ⟨v1, v2, v3⟩ := tp_vacuum hc h₁ h₄ hδ₃ hR hg hd.symm
    have hnot : ¬ NearWave κ₀ R t y g := by
      unfold NearWave
      rw [v2, not_le]
      have h1 : 0 < R.τ t y := lt_of_lt_of_le hc.m_pos hR.box_τ.1
      calc κ₀ ≤ 1 / (2 * c.B) := k4
        _ < 1 / c.B := one_div_lt_one_div_of_lt hB (by linarith)
        _ ≤ (R.τ t y)⁻¹ := by rw [one_div]; exact inv_anti₀ h1 hR.box_τ.2
    refine ⟨fun _ => ?_, htriv fun h => hnot h.1⟩
    have h1 : sharpProd κ₀ R χ₁ χ₄ δ₃ c.b ε t y g = 0 := by
      unfold sharpProd; rw [if_neg (fun h => hnot h.1), v1]
    rw [h1, v1]
    refine ⟨by simp, ?_⟩
    have h2 := mul_nonneg (by linarith : 0 ≤ max Ca (max Cb Cc)) herr
    simp only [ENNReal.toReal_zero, mul_zero, sub_zero, neg_zero, zero_add]
    linarith
  · by_cases hl : entProd (bulkScale g) ≤ ENNReal.ofReal (radR c.b ε t ^ 16)⁻¹
    · by_cases hn : NearWave κ₀ R t y g
      · obtain ⟨p1, p2⟩ := Hc'' ε R t y hR e3 rs zs bs hE g hg hd hl hn
        refine ⟨tp_mono p1 ((min_le_right _ _).trans (min_le_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)) herr, ?_⟩
        rw [if_pos hn]
        refine p2.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_))
        exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)
      · exact ⟨tp_mono (Hb' ε R t y hR e2 rs zs bs hE g hg hd hl hn) ((min_le_right _ _).trans (min_le_left _ _))
          ((le_max_left _ _).trans (le_max_right _ _)) herr, htriv fun h => hn h.1⟩
    · exact ⟨tp_mono (Ha' ε R t y hR e1 rs zs bs hE g hg hd (not_le.1 hl)) (min_le_left _ _) (le_max_left _ _) herr,
        htriv fun h => hl h.2⟩

end GasFollowsEuler
