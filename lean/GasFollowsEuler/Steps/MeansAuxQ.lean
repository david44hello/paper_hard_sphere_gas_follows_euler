-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.MeansAuxVel

@[expose] public section

/-!
# Auxiliary lemmas for Proposition 4.5: the collision operator is small if the entropy production is
-/

namespace GasFollowsEuler.MeansAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- Measurability of `dissipTerm : ℝ × ℝ → ℝ≥0∞`. -/
lemma measurable_dissipTerm :
    Measurable (fun p : ℝ × ℝ => dissipTerm p.1 p.2) := by
  unfold dissipTerm
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 = 0 ∧ p.2 = 0} :=
    (measurableSet_eq_fun measurable_fst measurable_const).inter
      (measurableSet_eq_fun measurable_snd measurable_const)
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 ≤ 0 ∨ p.2 ≤ 0} :=
    (measurableSet_le measurable_fst measurable_const).union
      (measurableSet_le measurable_snd measurable_const)
  have h3 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal ((p.1 - p.2) * Real.log (p.1 / p.2))) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_fst.sub measurable_snd).mul (Real.measurable_log.comp (measurable_fst.div measurable_snd)))
  exact Measurable.ite h1 measurable_const (Measurable.ite h2 measurable_const h3)

lemma measurable_entProd {f : ℝ → ℝ × Vec3 → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun q : ℝ × ℝ => entProd (fun v => f q.1 (q.2, v))) := by
  unfold entProd
  have h_inner : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 =>
      ENNReal.ofReal ‖q.1.1.2 - q.1.2‖ *
        dissipTerm
          (f q.1.1.1.1 (q.1.1.1.2, q.1.1.2) * f q.1.1.1.1 (q.1.1.1.2, q.1.2))
          (f q.1.1.1.1 (q.1.1.1.2, vPost q.1.1.2 q.1.2 q.2.1) *
           f q.1.1.1.1 (q.1.1.1.2, wPost q.1.1.2 q.1.2 q.2.1))) := by
    have ht : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.1.1) :=
      measurable_fst.fst.fst.fst
    have hx : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.1.2) :=
      measurable_fst.fst.fst.snd
    have hv : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.1.2) :=
      measurable_fst.fst.snd
    have hw : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.1.2) :=
      measurable_fst.snd
    have hσ : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 => q.2.1) :=
      continuous_subtypeVal.measurable.comp measurable_snd
    have hv' : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 =>
        vPost q.1.1.2 q.1.2 q.2.1) := by
      unfold vPost
      exact ((hv.add hw).const_smul (1 / 2 : ℝ)).add
        (continuous_smul.measurable.comp
          (((continuous_norm.measurable.comp (hv.sub hw)).div_const 2).prodMk hσ))
    have hw' : Measurable (fun q : (((ℝ × ℝ) × Vec3) × Vec3) × Sphere2 =>
        wPost q.1.1.2 q.1.2 q.2.1) := by
      unfold wPost
      exact ((hv.add hw).const_smul (1 / 2 : ℝ)).sub
        (continuous_smul.measurable.comp
          (((continuous_norm.measurable.comp (hv.sub hw)).div_const 2).prodMk hσ))
    have h1 := hf.comp (ht.prodMk (hx.prodMk hv))
    have h2 := hf.comp (ht.prodMk (hx.prodMk hw))
    have h3 := hf.comp (ht.prodMk (hx.prodMk hv'))
    have h4 := hf.comp (ht.prodMk (hx.prodMk hw'))
    exact (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp (hv.sub hw))).mul
      (measurable_dissipTerm.comp ((h1.mul h2).prodMk (h3.mul h4)))
  exact measurable_const.mul h_inner.lintegral_prod_right'.lintegral_prod_right'.lintegral_prod_right'

/-- Measurability of `(s, x, v) ↦ Q (f s (x, ·)) v` for a measurable `f`. -/
lemma measurable_Q_line {f : ℝ → ℝ × Vec3 → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : ℝ × ℝ × Vec3 => Q (fun u => f p.1 (p.2.1, u)) p.2.2) := by
  have hm_Qplus : Measurable (fun p : ℝ × ℝ × Vec3 =>
      Qplus (fun u => f p.1 (p.2.1, u)) (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : ((ℝ × ℝ × Vec3) × Vec3) × Sphere2 =>
        ‖q.1.1.2.2 - q.1.2‖ *
          (f q.1.1.1 (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1) *
           f q.1.1.1 (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) := by
      have ha : Measurable (fun q : ((ℝ × ℝ × Vec3) × Vec3) × Sphere2 => ‖q.1.1.2.2 - q.1.2‖) := by
        fun_prop
      have hb : Measurable (fun q : ((ℝ × ℝ × Vec3) × Vec3) × Sphere2 =>
          (q.1.1.1, (q.1.1.2.1, vPost q.1.1.2.2 q.1.2 q.2.1))) := by
        unfold vPost; fun_prop
      have hc : Measurable (fun q : ((ℝ × ℝ × Vec3) × Vec3) × Sphere2 =>
          (q.1.1.1, (q.1.1.2.1, wPost q.1.1.2.2 q.1.2 q.2.1))) := by
        unfold wPost; fun_prop
      exact ha.mul ((hf.comp hb).mul (hf.comp hc))
    exact (h1.stronglyMeasurable.integral_prod_right'.integral_prod_right').measurable
  have hm_nu : Measurable (fun p : ℝ × ℝ × Vec3 =>
      nu (fun u => f p.1 (p.2.1, u)) p.2.2) := by
    have h1 : Measurable (fun q : (ℝ × ℝ × Vec3) × Vec3 =>
        ‖q.1.2.2 - q.2‖ * f q.1.1 (q.1.2.1, q.2)) := by
      have ha : Measurable (fun q : (ℝ × ℝ × Vec3) × Vec3 => ‖q.1.2.2 - q.2‖) := by fun_prop
      have hb : Measurable (fun q : (ℝ × ℝ × Vec3) × Vec3 => (q.1.1, (q.1.2.1, q.2))) := by fun_prop
      exact ha.mul (hf.comp hb)
    exact h1.stronglyMeasurable.integral_prod_right'.measurable
  exact hm_Qplus.sub (hf.mul hm_nu)

lemma prodAssoc_symm_coll_mp :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Vec3) (β := Vec3) (γ := Sphere2)).symm
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod sphereProb))
      (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
  refine ⟨MeasurableEquiv.prodAssoc.symm.measurable, ?_⟩
  symm
  refine Measure.prod_eq fun s u hs hu => ?_
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu),
    Measure.prod_apply (MeasurableEquiv.prodAssoc.symm.measurable (hs.prod hu))]
  have hinner : ∀ v : Vec3,
      ((volume : Measure Vec3).prod sphereProb)
        (Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u))) =
      (volume : Measure Vec3) (Prod.mk v ⁻¹' s) * sphereProb u := by
    intro v
    have hset : Prod.mk v ⁻¹' (MeasurableEquiv.prodAssoc.symm ⁻¹' (s ×ˢ u)) =
        (Prod.mk v ⁻¹' s) ×ˢ u := by ext ⟨w, σ⟩; rfl
    rw [hset, Measure.prod_prod]
  simp_rw [hinner]
  rw [lintegral_mul_const _ (measurable_measure_prodMk_left hs), Measure.prod_apply hs]

lemma lintegral_abs_Q_slice_le
    {p M : ℝ} (hp : 6 < p) (hM : 0 ≤ M) {g : Vec3 → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ u, 0 ≤ g u)
    (hg_bd : weightedSupENNVel p g ≤ ENNReal.ofReal M) :
    (∫⁻ v : Vec3, ENNReal.ofReal |Q g v|) ≤
      ∫⁻ v : Vec3, ∫⁻ w : Vec3, ∫⁻ σ : Sphere2,
        ENNReal.ofReal (‖v - w‖ * |g (vPost v w σ.1) * g (wPost v w σ.1) - g v * g w|)
        ∂sphereProb := by
  obtain ⟨hint_g, hint_l, _, _⟩ := integrable_mul_Qplus_and_loss hp hM hM zero_le_one
    (ψ := fun _ : Vec3 => (1 : ℝ))
    hg_meas hg_meas measurable_const hg_nn hg_nn hg_bd hg_bd (fun v => by
      simp only [abs_one, one_mul]
      have h1 : 1 ≤ ang v := one_le_angR ‖v‖
      nlinarith)
  have hgain_ae : ∀ᵐ v : Vec3 ∂volume,
      Integrable (fun ws : Vec3 × Sphere2 =>
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1)))
        ((volume : Measure Vec3).prod sphereProb) := by
    have hg_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_g
    exact ((prodAssoc_symm_coll_mp.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hg_clean).prod_right_ae
  have hloss_ae : ∀ᵐ v : Vec3 ∂volume,
      Integrable (fun ws : Vec3 × Sphere2 => ‖v - ws.1‖ * (g v * g ws.1))
        ((volume : Measure Vec3).prod sphereProb) := by
    have hl_clean : Integrable (fun q : (Vec3 × Vec3) × Sphere2 =>
        ‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2))
        (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod sphereProb) := by
      simpa [collMeasure, abs_one, mul_one] using hint_l
    exact ((prodAssoc_symm_coll_mp.integrable_comp_emb
      MeasurableEquiv.prodAssoc.symm.measurableEmbedding).mpr hl_clean).prod_right_ae
  refine lintegral_mono_ae ?_
  filter_upwards [hgain_ae, hloss_ae] with v hgv hlv
  have hQp : Qplus g g v =
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1))
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hgv]; rfl
  have hLs : g v * nu g v =
      ∫ ws : Vec3 × Sphere2, ‖v - ws.1‖ * (g v * g ws.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [MeasureTheory.integral_prod _ hlv]
    unfold nu
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [integral_const, smul_eq_mul, measureReal_def, measure_univ]
    simp; ring
  have hQ_eq : Q g v =
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    unfold Q
    rw [hQp, hLs, ← integral_sub hgv hlv]
    congr 1; ext ws; ring
  have hdiff_int : Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1))
      ((volume : Measure Vec3).prod sphereProb) :=
    (hgv.sub hlv).congr (Eventually.of_forall fun ws => by dsimp only [Pi.sub_apply]; ring)
  have habs_le : |Q g v| ≤
      ∫ ws : Vec3 × Sphere2,
        ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [hQ_eq]
    calc |∫ ws : Vec3 × Sphere2,
            ‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)
            ∂((volume : Measure Vec3).prod sphereProb)|
        ≤ ∫ ws : Vec3 × Sphere2,
            |‖v - ws.1‖ * (g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1)|
            ∂((volume : Measure Vec3).prod sphereProb) := abs_integral_le_integral_abs
      _ = ∫ ws : Vec3 × Sphere2,
            ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|
            ∂((volume : Measure Vec3).prod sphereProb) := by
          congr 1; ext ws; rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
  have h_abs_int : Integrable (fun ws : Vec3 × Sphere2 =>
      ‖v - ws.1‖ * |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)
      ((volume : Measure Vec3).prod sphereProb) :=
    hdiff_int.abs.congr (Eventually.of_forall fun ws => by
      dsimp only
      rw [abs_mul, abs_of_nonneg (norm_nonneg _)])
  have h_ofReal : ENNReal.ofReal |Q g v| ≤
      ∫⁻ ws : Vec3 × Sphere2,
        ENNReal.ofReal (‖v - ws.1‖ *
          |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)
        ∂((volume : Measure Vec3).prod sphereProb) := by
    rw [← ofReal_integral_eq_lintegral_ofReal h_abs_int
      (Eventually.of_forall fun ws => mul_nonneg (norm_nonneg _) (abs_nonneg _))]
    exact ENNReal.ofReal_le_ofReal habs_le
  have hvp_meas : Measurable (fun ws : Vec3 × Sphere2 => vPost v ws.1 ws.2.1) :=
    (by unfold vPost; fun_prop : Continuous fun ws : Vec3 × Sphere2 => vPost v ws.1 ws.2.1).measurable
  have hwp_meas : Measurable (fun ws : Vec3 × Sphere2 => wPost v ws.1 ws.2.1) :=
    (by unfold wPost; fun_prop : Continuous fun ws : Vec3 × Sphere2 => wPost v ws.1 ws.2.1).measurable
  have hmeas_ws : Measurable (fun ws : Vec3 × Sphere2 =>
      ENNReal.ofReal (‖v - ws.1‖ *
        |g (vPost v ws.1 ws.2.1) * g (wPost v ws.1 ws.2.1) - g v * g ws.1|)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.sub measurable_fst).norm).mul
        (continuous_abs.measurable.comp
          (((hg_meas.comp hvp_meas).mul (hg_meas.comp hwp_meas)).sub
            (measurable_const.mul (hg_meas.comp measurable_fst)))))
  rw [MeasureTheory.lintegral_prod _ hmeas_ws.aemeasurable] at h_ofReal
  exact h_ofReal

/-- The integral of `|Q(g, g)|` is small if the entropy production is. -/
lemma lintegral_abs_Q_le {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : Vec3 → ℝ, VelAdm p W g → ∀ η : ℝ, 0 < η →
      (∫⁻ v, ENNReal.ofReal |Q g v|) ≤ ENNReal.ofReal η * C + ENNReal.ofReal (4 / η) * entProd g := by
  set Ip := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-(p - 3)))
  have hIp : Ip < ⊤ := lintegral_ang_rpow_neg_lt_top (by linarith)
  refine ⟨2 * (ENNReal.ofReal (2 * W * W) * Ip * Ip), ?_, fun g hg η hη => ?_⟩
  · exact ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIp.ne) hIp.ne)
  obtain ⟨h1, h2⟩ := collision_quad_lintegral_le hp hW hW zero_le_one (ψ := fun _ : Vec3 => (1 : ℝ))
    hg.meas hg.meas measurable_const hg.nonneg hg.nonneg hg.bound hg.bound (fun v => by
      simp only [abs_one, one_mul]
      have h1 : 1 ≤ ang v := one_le_ang v
      nlinarith)
  simp only [abs_one, mul_one] at h1 h2
  have hvp : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => vPost q.1.1 q.1.2 q.2.1) := by unfold vPost; fun_prop
  have hwp : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => wPost q.1.1 q.1.2 q.2.1) := by unfold wPost; fun_prop
  have hno : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ‖q.1.1 - q.1.2‖) := by fun_prop
  have hy : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => g q.1.1 * g q.1.2) :=
    (hg.meas.comp measurable_fst.fst).mul (hg.meas.comp measurable_fst.snd)
  have hz : Measurable (fun q : (Vec3 × Vec3) × Sphere2 =>
      g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) := (hg.meas.comp hvp).mul (hg.meas.comp hwp)
  have hdm : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
      dissipTerm (g q.1.1 * g q.1.2) (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) :=
    hno.ennreal_ofReal.mul (measurable_dissipTerm.comp (hy.prodMk hz))
  have hD : (∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
      dissipTerm (g q.1.1 * g q.1.2) (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)) ∂collMeasure) =
      4 * entProd g := by
    rw [entProd, ← mul_assoc, one_div, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul,
      collMeasure, lintegral_prod _ hdm.aemeasurable, lintegral_prod _ hdm.lintegral_prod_right'.aemeasurable]
  have hF : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
      |g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2|)) :=
    (hno.mul (continuous_abs.measurable.comp (hz.sub hy))).ennreal_ofReal
  calc (∫⁻ v, ENNReal.ofReal |Q g v|)
      ≤ ∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
          |g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) - g q.1.1 * g q.1.2|) ∂collMeasure := by
        refine (lintegral_abs_Q_slice_le hp hW hg.meas hg.nonneg hg.bound).trans (le_of_eq ?_)
        rw [collMeasure, lintegral_prod _ hF.aemeasurable, lintegral_prod _ hF.lintegral_prod_right'.aemeasurable]
    _ ≤ ∫⁻ q : (Vec3 × Vec3) × Sphere2, (ENNReal.ofReal η * (ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2)) +
          ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)))) +
          ENNReal.ofReal (1 / η) * (ENNReal.ofReal ‖q.1.1 - q.1.2‖ *
            dissipTerm (g q.1.1 * g q.1.2) (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)))) ∂collMeasure := by
        refine lintegral_mono fun q => ?_
        have hy0 : 0 ≤ g q.1.1 * g q.1.2 := mul_nonneg (hg.nonneg _) (hg.nonneg _)
        have hz0 : 0 ≤ g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1) := mul_nonneg (hg.nonneg _) (hg.nonneg _)
        rw [ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (norm_nonneg _)]
        refine (mul_le_mul_right (abs_sub_le_dissip hy0 hz0 hη) _).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add hy0 hz0]
        ring
    _ = ENNReal.ofReal η * ((∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2)) ∂collMeasure) +
          ∫⁻ q : (Vec3 × Vec3) × Sphere2, ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))) ∂collMeasure) +
          ENNReal.ofReal (1 / η) * (4 * entProd g) := by
        have m1 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2))) :=
          (hno.mul hy).ennreal_ofReal
        have m2 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)))) := (hno.mul hz).ennreal_ofReal
        have m12 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2)) +
            ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1)))) := m1.add m2
        have m3 : Measurable (fun q : (Vec3 × Vec3) × Sphere2 => ENNReal.ofReal η *
            (ENNReal.ofReal (‖q.1.1 - q.1.2‖ * (g q.1.1 * g q.1.2)) + ENNReal.ofReal (‖q.1.1 - q.1.2‖ *
            (g (vPost q.1.1 q.1.2 q.2.1) * g (wPost q.1.1 q.1.2 q.2.1))))) := (m1.add m2).const_mul _
        rw [← hD, ← lintegral_add_left m1, ← lintegral_const_mul _ m12, ← lintegral_const_mul _ hdm,
          ← lintegral_add_left m3]
    _ ≤ _ := by
        rw [two_mul]
        refine add_le_add (mul_le_mul_right (add_le_add h1 h2) _) (le_of_eq ?_)
        rw [← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end GasFollowsEuler.MeansAux
