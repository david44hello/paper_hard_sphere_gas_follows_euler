-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.TwoBalanceAuxA

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy (Section 10.4): the balance without the cut-off in space

The limit of large cut-offs in the balance of `𝓔 - 𝒞`, for a reference of Part I. No constant is uniform here.
-/

namespace GasFollowsEuler

namespace TwoBal

open MeasureTheory Set Filter BoltzmannRelaxation EntAux

open scoped ENNReal Topology

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ} {w : ℝ → ℝ → ℝ} {ϱ : ℝ → ℝ}

/-- `θ̄ 𝔇` at `(q, x)`. -/
noncomputable def dTh (F : Ref) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (q : ℝ × ℝ) : ℝ :=
  F.θ q.1 (y q.1 q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal

/-- The right side of the balance of `𝓔 - 𝒞` without `-θ̄ 𝔇`, at `(q, x)`. -/
noncomputable def sTm (F : Ref) (χ₁ χ₄ : Vec3 → ℝ) (ϱ : ℝ → ℝ) (y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (q : ℝ × ℝ) : ℝ :=
  balance F q.1 (y q.1 q.2) (fun v => f q.1 (q.2, v)) -
    (∫ v, Q (fun v => f q.1 (q.2, v)) v * corR F χ₁ χ₄ ϱ q.1 (y q.1 q.2) v) -
    ∫ v, f q.1 (q.2, v) * corRD F χ₁ χ₄ ϱ q.1 (y q.1 q.2)
      (fun v => v 0 * dens (fun v => f q.1 (q.2, v)) - massFlux fun v => f q.1 (q.2, v)) v

lemma int_of_slice {G : ℝ × ℝ → ℝ} (hG : Measurable G) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hb : ∀ q ∈ Icc t₀ T, (∫⁻ x : ℝ, ENNReal.ofReal |G (q, x)|) ≤ M) :
    Integrable G ((volume.restrict (Icc t₀ T)).prod (volume : Measure ℝ)) := by
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal |G z| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hG)
  refine ⟨hG.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  rw [lintegral_prod _ hm.aemeasurable]
  refine (setLIntegral_mono' measurableSet_Icc hb).trans_lt ?_
  rw [setLIntegral_const, Real.volume_Icc]
  exact ENNReal.mul_lt_top hM.lt_top ENNReal.ofReal_lt_top

lemma prod_univ_eq (t₀ T : ℝ) : (volume.restrict (Icc t₀ T)).prod (volume : Measure ℝ) =
    (volume : Measure (ℝ × ℝ)).restrict (Icc t₀ T ×ˢ univ) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-- All integrals converge. -/
lemma limit_int (h : Ctx c p W t₀ T x₀ F A r f f₀ y) (hE : weightedEnt F y f t₀ < ⊤) {χ₁ χ₄ : Vec3 → ℝ} {K : ℝ}
    (hcb : CBR F w t₀ T χ₁ χ₄ ϱ K) {Mw : ℝ≥0∞} (hMw : Mw ≠ ⊤)
    (hw : ∀ q ∈ Icc t₀ T, (∫⁻ x : ℝ, ENNReal.ofReal (w q (y q x))) ≤ Mw) :
    IntegrableOn (dTh F y f) (Icc t₀ T ×ˢ univ) ∧ IntegrableOn (sTm F χ₁ χ₄ ϱ y f) (Icc t₀ T ×ˢ univ) := by
  obtain ⟨⟨M, hM0, hM⟩, hDfin⟩ := prod_finite h hE
  obtain ⟨K₁, hK₁, h₁⟩ := balance_bound h.good h.hp h.hW
  obtain ⟨K', hK', hK'b⟩ := corTm_bound h
  set Dt : ℝ × ℝ → ℝ := fun q => F.θ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal with hDt
  set Bal : ℝ × ℝ → ℝ := fun q => balance F (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) fun v => f q.1 (q.2, v) with hBal
  set M₂ : ℝ × ℝ → ℝ := fun q => ∫ v, corTm F χ₁ χ₄ ϱ t₀ T y f (q, v) with hM₂
  have hDm : Measurable Dt := (θ_gl h).mul (entProd_meas h.sol.meas).ennreal_toReal
  have hBalm : Measurable Bal := balance_joint h
  have hM₂m : Measurable M₂ := int_joint (corTm_meas h hcb)
  have hS : MeasurableSet (Icc t₀ T ×ˢ (univ : Set ℝ)) := measurableSet_Icc.prod MeasurableSet.univ
  constructor
  · have h2 : Integrable Dt ((volume.restrict (Icc t₀ T)).prod (volume : Measure ℝ)) := by
      have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal |Dt z| :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hDm)
      refine ⟨hDm.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      simp only [Real.norm_eq_abs]
      rw [lintegral_prod _ hm.aemeasurable]
      have h3 : (∫⁻ q in Icc t₀ T, ∫⁻ x : ℝ, ENNReal.ofReal |Dt (q, x)|) ≤ ENNReal.ofReal (hi c) * totalProd f t₀ T := by
        unfold totalProd
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun q => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        have hq := pj_mem h.hT q
        have hθ := θ_pos h hq (y (pj t₀ T q) x)
        simp only [hDt]
        rw [abs_of_nonneg (mul_nonneg hθ.le ENNReal.toReal_nonneg), ENNReal.ofReal_mul hθ.le]
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_toReal_le
        exact (h.ref.box_θ _ hq _).2.trans (le_max_left _ _)
      exact h3.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hDfin)
    rw [prod_univ_eq] at h2
    refine IntegrableOn.congr_fun h2 (fun q hq => ?_) hS
    simp only [hDt, dTh, pj_eq hq.1]
  · have b1 : Integrable Bal ((volume.restrict (Icc t₀ T)).prod (volume : Measure ℝ)) := by
      refine int_of_slice hBalm (M := ENNReal.ofReal K₁ * (ENNReal.ofReal (kc c * (c.Cl 1 + c.C)) * (1 + ENNReal.ofReal M)))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩))) fun q hq => ?_
      calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal K₁ * ENNReal.ofReal (A q (y q x)) := by
            refine lintegral_mono_ae ?_
            filter_upwards [slice_adm h hq] with x hx
            rw [← ENNReal.ofReal_mul (by linarith)]
            simp only [hBal, pj_eq hq]
            exact ENNReal.ofReal_le_ofReal (h₁ t₀ T F A r h.ref q hq (y q x) _ hx).1
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul' le_rfl ((A_int1 h hq).trans (mul_le_mul' le_rfl (add_le_add le_rfl (hM q hq))))
    have b2 : Integrable M₂ ((volume.restrict (Icc t₀ T)).prod (volume : Measure ℝ)) := by
      refine int_of_slice hM₂m (M := ENNReal.ofReal K' * Mw) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hMw) fun q hq => ?_
      calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal K' * ENNReal.ofReal (w q (y q x)) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hK'b hcb q hq] with x hx
            rw [← ENNReal.ofReal_mul hK']
            exact (ofReal_abs_integral_le _).trans hx.1
        _ ≤ _ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact mul_le_mul' le_rfl (hw q hq)
    have h2 := b1.sub b2
    have hae : (fun q => Bal q - M₂ q) =ᵐ[(volume.restrict (Icc t₀ T)).prod (volume : Measure ℝ)] sTm F χ₁ χ₄ ϱ y f := by
      have hset : MeasurableSet {q : ℝ × ℝ | Bal q - M₂ q = balance F (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) (fun v => f q.1 (q.2, v)) -
          (∫ v, Q (fun v => f q.1 (q.2, v)) v * corR F χ₁ χ₄ ϱ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) v) -
          ∫ v, f q.1 (q.2, v) * corRD F χ₁ χ₄ ϱ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2)
            (fun v => v 0 * dens (fun v => f q.1 (q.2, v)) - massFlux fun v => f q.1 (q.2, v)) v} :=
        measurableSet_eq_fun (hBalm.sub hM₂m) ((hBalm.sub (int_joint ((Q_joint h.sol.meas).mul (corR_joint h hcb.c₁ hcb.c₄ hcb.m)))).sub
          (int_joint ((f_joint h.sol.meas).mul (corRD_joint h hcb.c₁ hcb.c₄ hcb.m hcb.diff))))
      have h3 : ∀ᵐ q ∂((volume.restrict (Icc t₀ T)).prod (volume : Measure ℝ)), q ∈ {q : ℝ × ℝ | Bal q - M₂ q = balance F (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) (fun v => f q.1 (q.2, v)) -
          (∫ v, Q (fun v => f q.1 (q.2, v)) v * corR F χ₁ χ₄ ϱ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) v) -
          ∫ v, f q.1 (q.2, v) * corRD F χ₁ χ₄ ϱ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2)
            (fun v => v 0 * dens (fun v => f q.1 (q.2, v)) - massFlux fun v => f q.1 (q.2, v)) v} := by
        refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with q hq
        filter_upwards [hK'b hcb q hq] with x hx
        have hM : M₂ (q, x) = (∫ v, Q (fun v => f q (x, v)) v * corR F χ₁ χ₄ ϱ q (y q x) v) +
            ∫ v, f q (x, v) * corRD F χ₁ χ₄ ϱ q (y q x)
              (fun v => v 0 * dens (fun v => f q (x, v)) - massFlux fun v => f q (x, v)) v := by
          rw [← integral_add hx.2.1 hx.2.2]
          simp only [hM₂, corTm, pj_eq hq]
        change Bal (q, x) - M₂ (q, x) = _
        rw [hM]
        simp only [hBal, pj_eq hq]
        ring
      have h4 : ∀ᵐ q ∂((volume.restrict (Icc t₀ T)).prod (volume : Measure ℝ)), q.1 ∈ Icc t₀ T := by
        rw [prod_univ_eq]
        filter_upwards [ae_restrict_mem hS] with q hq using hq.1
      filter_upwards [h3, h4] with q hq hq1
      rw [show Bal q - M₂ q = _ from hq]
      simp only [sTm, pj_eq hq1]
    have h3 := h2.congr hae
    rwa [prod_univ_eq] at h3

/-- The flux of the entropy through the region where the cut-off function varies tends to zero. -/
lemma flux_ent (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {Cχ : ℝ} (hCχ : 1 ≤ Cχ) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Icc t₀ T, weightedEnt F y f t ≤ ENNReal.ofReal M) :
    ∃ a b : ℝ, ∀ n : ℕ, ∀ χ : ℝ → ℝ, IsCut Cχ ((n : ℝ) + 1) χ → ∀ q ∈ Icc t₀ T,
      (∫⁻ z : Phase, ENNReal.ofReal (z.2 0 * deriv χ z.1 * wEnt F y f q z)) ≤
        ENNReal.ofReal (a * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) + b * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2))) := by
  obtain ⟨K₂, hK₂, hfl⟩ := flux_vel (lo_pos h.good) (one_le_hi h.good) h.hp h.hW
  have hhi := one_le_hi h.good
  refine ⟨Cχ * M, 4 * Cχ * hi c * K₂, fun n χ hχ q hqI => ?_⟩
  have hL : (1 : ℝ) ≤ (n : ℝ) + 1 := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hL0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hV : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hVp : 0 < (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2)) := Real.rpow_pos_of_pos (by linarith) _
  have h3 : (0 : ℝ) < ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := Real.rpow_pos_of_pos hL0 _
  have h4 : Cχ / ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) = Cχ * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) := by
    have h5 : ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) = ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / ((n : ℝ) + 1) := by
      rw [show (-(1 / 2) : ℝ) = 1 / 2 - 1 by norm_num, Real.rpow_sub hL0, Real.rpow_one]
    rw [h5]; ring
  have h1 := flux_space h hqI hL hCχ (hχ.smooth.continuous_deriv le_rfl).measurable hχ.deriv_le
    hχ.deriv_zero (a := ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / 2 : ℝ))) ENNReal.ofReal_ne_top
    (b := K₂ * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2))) (by positivity) (by
      filter_upwards [slice_adm h hqI] with x hx
      exact (hfl _ (state_inBox h.ref h.good hqI _) _ hx).1 _ hV)
  refine h1.trans ?_
  calc _ ≤ ENNReal.ofReal (Cχ / ((n : ℝ) + 1)) * ENNReal.ofReal (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) * ENNReal.ofReal M +
        ENNReal.ofReal (4 * Cχ * hi c * (K₂ * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2)))) :=
        add_le_add (mul_le_mul' le_rfl (hM q hqI)) le_rfl
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), h4]
        congr 1; ring

/-- The integral of `f φ` converges. -/
lemma corr_integrable (h : Ctx c p W t₀ T x₀ F A r f f₀ y) {χ₁ χ₄ : Vec3 → ℝ} {K : ℝ}
    (hcb : CBR F w t₀ T χ₁ χ₄ ϱ K) {Mw : ℝ≥0∞} (hMw : Mw ≠ ⊤)
    (hw : ∀ q ∈ Icc t₀ T, (∫⁻ x : ℝ, ENNReal.ofReal (w q (y q x))) ≤ Mw) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    Integrable fun z : Phase => f t z * corR F χ₁ χ₄ ϱ t (y t z.1) z.2 := by
  have hW0 : 0 ≤ W := by linarith [h.hW]
  have hD0 : 0 ≤ W * angInt (p - 2) := mul_nonneg hW0 (angInt_nonneg _)
  have hpr : Measurable fun z : Phase => (((t, z.1), z.2) : (ℝ × ℝ) × Vec3) := by fun_prop
  have h1 := (corR_joint h hcb.c₁ hcb.c₄ hcb.m).comp hpr
  simp only [Function.comp_def, pj_eq ht] at h1
  have hH := (f_meas h.sol.meas t).mul h1
  have hm : Measurable fun z : Phase => ENNReal.ofReal |f t z * corR F χ₁ χ₄ ϱ t (y t z.1) z.2| :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hH)
  refine ⟨hH.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs]
  rw [Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  have h2 : (∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal |f t (x, v) * corR F χ₁ χ₄ ϱ t (y t x) v|) ≤
      ∫⁻ x : ℝ, ENNReal.ofReal (W * angInt (p - 2)) * ENNReal.ofReal (w t (y t x)) := by
    refine lintegral_mono_ae ?_
    filter_upwards [slice_adm h ht] with x hx
    have hw0 := hcb.w0 t ht (y t x)
    calc _ ≤ ∫⁻ v, ENNReal.ofReal (w t (y t x)) * ENNReal.ofReal (ang v * f t (x, v)) := by
          refine lintegral_mono fun v => ?_
          rw [← ENNReal.ofReal_mul hw0]
          apply ENNReal.ofReal_le_ofReal
          rw [abs_mul, abs_of_nonneg (hx.nonneg v)]
          have e1 := hcb.b t ht (y t x) v
          have e2 := hx.nonneg v
          have e3 := one_le_ang v
          calc _ ≤ f t (x, v) * w t (y t x) := mul_le_mul_of_nonneg_left e1 e2
            _ ≤ ang v * (f t (x, v) * w t (y t x)) := le_mul_of_one_le_left (mul_nonneg e2 hw0) e3
            _ = _ := by ring
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm]
          exact mul_le_mul' (ang_vel h.hp hW0 hx) le_rfl
  refine h2.trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hw t ht).trans_lt hMw.lt_top)

end TwoBal

end GasFollowsEuler
