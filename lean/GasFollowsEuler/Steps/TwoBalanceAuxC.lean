-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.TwoBalanceAuxB

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy (Section 10.4): the limit of large cut-offs
-/

namespace GasFollowsEuler

namespace TwoBal

open MeasureTheory Set Filter BoltzmannRelaxation EntAux

open scoped ENNReal Topology

variable {c : RefConst} {p W t₀ T x₀ : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
  {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ} {w : ℝ → ℝ → ℝ} {ϱ : ℝ → ℝ}

/-- The balance with a cut-off, as an inequality of real numbers. -/
lemma cut_real (h : Ctx c p W t₀ T x₀ F A r f f₀ y) (hE : weightedEnt F y f t₀ < ⊤) {χ₁ χ₄ : Vec3 → ℝ} {K : ℝ}
    (hcb : CBR F w t₀ T χ₁ χ₄ ϱ K) {Mw : ℝ≥0∞} (hMw : Mw ≠ ⊤)
    (hw : ∀ q ∈ Icc t₀ T, (∫⁻ x : ℝ, ENNReal.ofReal (w q (y q x))) ≤ Mw)
    {Cχ L : ℝ} (hL : 1 ≤ L) {χ : ℝ → ℝ} (hχ : IsCut Cχ L χ) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    (∫ z : Phase, χ z.1 * wEnt F y f t z) - corIn F χ₁ χ₄ ϱ y f χ t ≤
      (∫ z : Phase, χ z.1 * wEnt F y f t₀ z) - corIn F χ₁ χ₄ ϱ y f χ t₀ +
        (∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), χ q.2 * (sTm F χ₁ χ₄ ϱ y f q - dTh F y f q)) +
        (∫ q in t₀..t, ∫ z : Phase, z.2 0 * deriv χ z.1 * wEnt F y f q z) -
        ∫ q, (∫ v, corFl F χ₁ χ₄ ϱ t₀ T y f χ (q, v)) ∂((volume.restrict (Icc t₀ t)).prod (volume : Measure ℝ)) := by
  obtain ⟨iD, iS⟩ := limit_int h hE hcb hMw hw
  obtain ⟨K', hK', hK'b⟩ := corTm_bound h
  have hsub : Icc t₀ t ⊆ Icc t₀ T := Icc_subset_Icc le_rfl ht.2
  have hsub2 : Icc t₀ t ×ˢ (univ : Set ℝ) ⊆ Icc t₀ T ×ˢ univ := prod_mono hsub subset_rfl
  have hSm : MeasurableSet (Icc t₀ t ×ˢ (univ : Set ℝ)) := measurableSet_Icc.prod MeasurableSet.univ
  have iD' := iD.mono_set hsub2
  have iS' := iS.mono_set hsub2
  have hχm : Measurable fun q : ℝ × ℝ => χ q.2 := hχ.smooth.continuous.measurable.comp measurable_snd
  have hχb : ∀ q : ℝ × ℝ, ‖χ q.2‖ ≤ 1 := fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hχ.nonneg _)]; exact hχ.le_one _
  have jD : Integrable (fun q : ℝ × ℝ => χ q.2 * dTh F y f q) (volume.restrict (Icc t₀ t ×ˢ univ)) :=
    iD'.bdd_mul hχm.aestronglyMeasurable (Eventually.of_forall hχb)
  have jS : Integrable (fun q : ℝ × ℝ => χ q.2 * sTm F χ₁ χ₄ ϱ y f q) (volume.restrict (Icc t₀ t ×ˢ univ)) :=
    iS'.bdd_mul hχm.aestronglyMeasurable (Eventually.of_forall hχb)
  have hbal := corR_balance h hcb hL hχ (s := t₀) (t := t) le_rfl ht.1 ht.2
  have h2 := entropy_cutoff h.good h.hp h.ht₀ h.hT h.ref h.sol h.coord hχ.smooth hχ.comp hχ.nonneg le_rfl ht.1 ht.2
  have h3 := entropy_cutoff_nonneg h.good h.hp h.ht₀ h.hT h.ref h.sol h.coord hχ.smooth hχ.comp hχ.nonneg le_rfl ht.1 ht.2
  -- the term with the balance
  obtain ⟨K₁, hK₁, h₁⟩ := balance_bound h.good h.hp h.hW
  have hcC := h.good.one_le_C
  set Bal : ℝ × ℝ → ℝ := fun q => balance F (pj t₀ T q.1) (y (pj t₀ T q.1) q.2) fun v => f q.1 (q.2, v) with hBal
  set M₂ : ℝ × ℝ → ℝ := fun q => ∫ v, corTm F χ₁ χ₄ ϱ t₀ T y f (q, v) with hM₂
  have hBalm : Measurable Bal := balance_joint h
  have hM₂m : Measurable M₂ := int_joint (corTm_meas h hcb)
  have d₁ := duo (G := fun q => χ q.2 * Bal q) (hχm.mul hBalm) (J := 2 * L) (K := K₁ * c.C) ht.1 (fun q hq => by
    filter_upwards [slice_adm h (hsub hq)] with x hx
    by_cases hxJ : x ∈ Icc (-(2 * L)) (2 * L)
    · rw [indicator_of_mem hxJ]
      apply ENNReal.ofReal_le_ofReal
      simp only [hBal, pj_eq (hsub hq)]
      have h2 := (h₁ t₀ T F A r h.ref q (hsub hq) (y q x) _ hx).1
      have h3 : A q (y q x) ≤ c.C :=
        (h.ref.A_le q (hsub hq) _).trans (div_le_self (by linarith) (h.ht₀.trans (hsub hq).1))
      rw [abs_mul, abs_of_nonneg (hχ.nonneg x)]
      calc _ ≤ 1 * (K₁ * A q (y q x)) := mul_le_mul (hχ.le_one x) h2 (abs_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
    · simp [hχ.eq_zero x hxJ])
  have d₂ := duo (G := fun q => χ q.2 * M₂ q) (hχm.mul hM₂m) (J := 2 * L) (K := K' * K) ht.1 (fun q hq => by
    filter_upwards [hK'b hcb q (hsub hq)] with x hx
    by_cases hxJ : x ∈ Icc (-(2 * L)) (2 * L)
    · rw [indicator_of_mem hxJ]
      refine le_trans ?_ ((ofReal_abs_integral_le _).trans (hx.1.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hcb.w1 q (hsub hq) _) hK'))))
      apply ENNReal.ofReal_le_ofReal
      rw [abs_mul, abs_of_nonneg (hχ.nonneg x)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hχ.le_one x)
    · simp [hχ.eq_zero x hxJ])
  have hX : (∫ q in t₀..t, ∫ x : ℝ, χ x * balance F q (y q x) (fun v => f q (x, v))) =
      ∫ q, χ q.2 * Bal q ∂((volume.restrict (Icc t₀ t)).prod (volume : Measure ℝ)) := by
    rw [← d₁.2.1]
    refine intervalIntegral.integral_congr fun q hq => ?_
    rw [uIcc_of_le ht.1] at hq
    simp only [hBal, pj_eq (hsub hq)]
  rw [hX] at h2 h3
  -- the sum of the two
  have hSsum : (∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), χ q.2 * sTm F χ₁ χ₄ ϱ y f q) =
      (∫ q, χ q.2 * Bal q ∂((volume.restrict (Icc t₀ t)).prod (volume : Measure ℝ))) -
        ∫ q, χ q.2 * M₂ q ∂((volume.restrict (Icc t₀ t)).prod (volume : Measure ℝ)) := by
    rw [← integral_sub d₁.1 d₂.1, prod_univ_eq]
    have e1 := (d₁.1.sub d₂.1).aestronglyMeasurable
    rw [prod_univ_eq] at e1
    refine integral_congr_ae ?_
    have hcl : ∀ q ∈ Icc t₀ T, ∀ᵐ x : ℝ, sTm F χ₁ χ₄ ϱ y f (q, x) = Bal (q, x) - M₂ (q, x) := by
      intro q hq
      filter_upwards [hK'b hcb q hq] with x hx
      have hM : M₂ (q, x) = (∫ v, Q (fun v => f q (x, v)) v * corR F χ₁ χ₄ ϱ q (y q x) v) +
          ∫ v, f q (x, v) * corRD F χ₁ χ₄ ϱ q (y q x)
            (fun v => v 0 * dens (fun v => f q (x, v)) - massFlux fun v => f q (x, v)) v := by
        rw [← integral_add hx.2.1 hx.2.2]
        simp only [hM₂, corTm, pj_eq hq]
      rw [hM]
      simp only [sTm, hBal, pj_eq hq]
      ring
    have hae : AEStronglyMeasurable (sTm F χ₁ χ₄ ϱ y f) ((volume.restrict (Icc t₀ t)).prod (volume : Measure ℝ)) := by
      rw [prod_univ_eq]; exact iS'.aestronglyMeasurable
    have h5 := Measure.ae_ae_of_ae_prod hae.ae_eq_mk
    have hset : MeasurableSet {q : ℝ × ℝ | hae.mk _ q = Bal q - M₂ q} :=
      measurableSet_eq_fun hae.stronglyMeasurable_mk.measurable (hBalm.sub hM₂m)
    have h6 : ∀ᵐ q ∂((volume.restrict (Icc t₀ t)).prod (volume : Measure ℝ)), q ∈ {q : ℝ × ℝ | hae.mk _ q = Bal q - M₂ q} := by
      refine (Measure.ae_prod_iff_ae_ae hset).2 ?_
      filter_upwards [h5, ae_restrict_mem measurableSet_Icc] with q hq1 hq
      filter_upwards [hq1, hcl q (hsub hq)] with x hx1 hx2
      change hae.mk _ (q, x) = Bal (q, x) - M₂ (q, x)
      rw [← hx2]; exact hx1.symm
    rw [← prod_univ_eq]
    filter_upwards [h6, hae.ae_eq_mk] with q hq1 hq2
    rw [hq2, show hae.mk _ q = Bal q - M₂ q from hq1]
    ring
  -- the production
  have hDx : (∫⁻ q in Icc t₀ t, ∫⁻ x : ℝ, ENNReal.ofReal (χ x * F.θ q (y q x)) * entProd (fun v => f q (x, v))) =
      ENNReal.ofReal (∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), χ q.2 * dTh F y f q) := by
    obtain ⟨-, hDfin⟩ := prod_finite h hE
    have hθ : ∀ q ∈ Icc t₀ t ×ˢ (univ : Set ℝ), 0 < F.θ q.1 (y q.1 q.2) := fun q hq => θ_pos h (hsub hq.1) _
    rw [ofReal_integral_eq_lintegral_ofReal jD (by
      filter_upwards [ae_restrict_mem hSm] with q hq
      exact mul_nonneg (hχ.nonneg _) (mul_nonneg (hθ q hq).le ENNReal.toReal_nonneg))]
    have hEm := entProd_meas h.sol.meas
    set Dt : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (χ q.2 * F.θ (pj t₀ T q.1) (y (pj t₀ T q.1) q.2)) *
      entProd (fun v => f q.1 (q.2, v)) with hDt
    have hDtm : Measurable Dt := (ENNReal.measurable_ofReal.comp (hχm.mul (θ_gl h))).mul hEm
    have e1 : (∫⁻ q in Icc t₀ t, ∫⁻ x : ℝ, ENNReal.ofReal (χ x * F.θ q (y q x)) * entProd (fun v => f q (x, v))) =
        ∫⁻ q, Dt q ∂((volume.restrict (Icc t₀ t)).prod (volume : Measure ℝ)) := by
      rw [lintegral_prod _ hDtm.aemeasurable]
      refine setLIntegral_congr_fun measurableSet_Icc fun q hq => ?_
      simp only [hDt, pj_eq (hsub hq)]
    have hfin : ∀ᵐ q ∂((volume.restrict (Icc t₀ t)).prod (volume : Measure ℝ)), entProd (fun v => f q.1 (q.2, v)) < ⊤ := by
      refine ae_lt_top hEm ?_
      rw [lintegral_prod _ hEm.aemeasurable]
      exact ((lintegral_mono_set hsub).trans_lt hDfin).ne
    rw [e1]
    rw [prod_univ_eq] at hfin ⊢
    refine lintegral_congr_ae ?_
    filter_upwards [hfin, ae_restrict_mem hSm] with q hq1 hq2
    simp only [hDt, dTh, pj_eq (hsub hq2.1)]
    rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (hχ.nonneg _) (hθ q hq2).le), ENNReal.ofReal_toReal hq1.ne]
  rw [hDx, ENNReal.ofReal_le_ofReal_iff h3] at h2
  have e3 : (∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), χ q.2 * (sTm F χ₁ χ₄ ϱ y f q - dTh F y f q)) =
      (∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), χ q.2 * sTm F χ₁ χ₄ ϱ y f q) -
        ∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), χ q.2 * dTh F y f q := by
    rw [← integral_sub jS jD]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only; ring
  rw [e3, hSsum]
  linarith

/-- **The balance of `𝓔 - 𝒞` on the whole line.** -/
lemma limit_balance (h : Ctx c p W t₀ T x₀ F A r f f₀ y) (hE : weightedEnt F y f t₀ < ⊤) {χ₁ χ₄ : Vec3 → ℝ} {K : ℝ}
    (hcb : CBR F w t₀ T χ₁ χ₄ ϱ K) {Mw : ℝ≥0∞} (hMw : Mw ≠ ⊤)
    (hw : ∀ q ∈ Icc t₀ T, (∫⁻ x : ℝ, ENNReal.ofReal (w q (y q x))) ≤ Mw) {t : ℝ} (ht : t ∈ Icc t₀ T) :
    (weightedEnt F y f t).toReal - (∫ z : Phase, f t z * corR F χ₁ χ₄ ϱ t (y t z.1) z.2) ≤
      (weightedEnt F y f t₀).toReal - (∫ z : Phase, f t₀ z * corR F χ₁ χ₄ ϱ t₀ (y t₀ z.1) z.2) +
        ∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), (sTm F χ₁ χ₄ ϱ y f q - dTh F y f q) := by
  have ht₀I : t₀ ∈ Icc t₀ T := ⟨le_rfl, h.hT⟩
  obtain ⟨⟨M, hM0, hM⟩, -⟩ := prod_finite h hE
  obtain ⟨iD, iS⟩ := limit_int h hE hcb hMw hw
  have hsub2 : Icc t₀ t ×ˢ (univ : Set ℝ) ⊆ Icc t₀ T ×ˢ univ := prod_mono (Icc_subset_Icc le_rfl ht.2) subset_rfl
  have iG := (iS.mono_set hsub2).sub (iD.mono_set hsub2)
  obtain ⟨Cχ, hCχ, hχe⟩ := exists_cut
  have hL : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  choose χ hχ using fun n : ℕ => hχe ((n : ℝ) + 1) (hL n)
  have hlim1 : ∀ x : ℝ, Tendsto (fun n => χ n x) atTop (𝓝 1) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_ge |x|
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    refine ((hχ n).eq_one x (abs_le.1 (hN.trans ?_))).symm
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hχm : ∀ n, Measurable (χ n) := fun n => (hχ n).smooth.continuous.measurable
  have hb1 : ∀ n x, ‖χ n x‖ ≤ 1 := fun n x => by
    rw [Real.norm_eq_abs, abs_of_nonneg ((hχ n).nonneg _)]; exact (hχ n).le_one _
  have gen : ∀ {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ} {k : α → ℝ}, Integrable g μ → Measurable k →
      Tendsto (fun n => ∫ a, χ n (k a) * g a ∂μ) atTop (𝓝 (∫ a, g a ∂μ)) := by
    intro α _ μ g k hg hk
    refine tendsto_integral_of_dominated_convergence (fun a => ‖g a‖)
      (fun n => ((hχm n).comp hk).aestronglyMeasurable.mul hg.aestronglyMeasurable) hg.norm (fun n => ?_) ?_
    · refine Eventually.of_forall fun a => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hb1 n _)
    · refine Eventually.of_forall fun a => ?_
      simpa using (hlim1 (k a)).mul_const (g a)
  have hent : ∀ t' ∈ Icc t₀ T, Integrable (wEnt F y f t') ∧ (∫ z, wEnt F y f t' z) = (weightedEnt F y f t').toReal := by
    intro t' ht'
    have h0 : 0 ≤ᵐ[(volume : Measure Phase)] wEnt F y f t' := Eventually.of_forall fun z => wEnt_nonneg h ht' z
    have hm := (wEnt_meas h ht').aestronglyMeasurable (μ := (volume : Measure Phase))
    have hfin : (∫⁻ z, ENNReal.ofReal (wEnt F y f t' z)) < ⊤ := (hM t' ht').trans_lt ENNReal.ofReal_lt_top
    refine ⟨⟨hm, ?_⟩, ?_⟩
    · rw [hasFiniteIntegral_iff_ofReal h0]; exact hfin
    · rw [integral_eq_lintegral_of_nonneg_ae h0 hm]; rfl
  have l1 := gen (hent t ht).1 (measurable_fst (α := ℝ) (β := Vec3))
  have l2 := gen (hent t₀ ht₀I).1 (measurable_fst (α := ℝ) (β := Vec3))
  have l3 := gen (corr_integrable h hcb hMw hw ht) (measurable_fst (α := ℝ) (β := Vec3))
  have l4 := gen (corr_integrable h hcb hMw hw ht₀I) (measurable_fst (α := ℝ) (β := Vec3))
  have l5 := gen iG (measurable_snd (α := ℝ) (β := ℝ))
  rw [(hent t ht).2] at l1
  rw [(hent t₀ ht₀I).2] at l2
  -- the two fluxes
  obtain ⟨a, b, hab⟩ := flux_ent h hCχ hM0 hM
  set e : ℕ → ℝ := fun n => a * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ) + b * (((n : ℝ) + 1) ^ (1 / 2 : ℝ)) ^ (-((p - 6) / 2)) with he
  have hp6 : 0 < (p - 6) / 2 := by linarith [h.hp]
  have he1 : Tendsto (fun n => (ENNReal.ofReal (e n)).toReal) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (err_tendsto hp6 a b)
    rwa [ENNReal.toReal_zero] at this
  have l6 : Tendsto (fun n => (t - t₀) * (ENNReal.ofReal (e n)).toReal) atTop (𝓝 0) := by
    simpa using he1.const_mul (t - t₀)
  have b6 : ∀ n, (∫ q in t₀..t, ∫ z : Phase, z.2 0 * deriv (χ n) z.1 * wEnt F y f q z) ≤
      (t - t₀) * (ENNReal.ofReal (e n)).toReal := by
    intro n
    have h1 := ofReal_interval_le (μ := (volume : Measure Phase)) ht.1
      (G := fun q z => z.2 0 * deriv (χ n) z.1 * wEnt F y f q z) (H := fun _ => ENNReal.ofReal (e n))
      (fun q hq => hab n (χ n) (hχ n) q ⟨hq.1, hq.2.trans ht.2⟩)
    rw [setLIntegral_const, Real.volume_Icc] at h1
    have h2 : 0 ≤ (t - t₀) * (ENNReal.ofReal (e n)).toReal := mul_nonneg (by linarith [ht.1]) ENNReal.toReal_nonneg
    rw [← ENNReal.ofReal_le_ofReal_iff h2, ENNReal.ofReal_mul (by linarith [ht.1]), ENNReal.ofReal_toReal ENNReal.ofReal_ne_top,
      mul_comm]
    exact h1
  have hW0 : 0 ≤ W := by linarith [h.hW]
  have hD0 : 0 ≤ W * angInt (p - 2) := mul_nonneg hW0 (angInt_nonneg _)
  set M' : ℝ := Cχ * (W * angInt (p - 2)) * Mw.toReal * (t - t₀) with hM'
  have l7 : Tendsto (fun n : ℕ => M' * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M'
  have b7 : ∀ n, |∫ q, (∫ v, corFl F χ₁ χ₄ ϱ t₀ T y f (χ n) (q, v)) ∂((volume.restrict (Icc t₀ t)).prod (volume : Measure ℝ))| ≤
      M' * (1 / ((n : ℝ) + 1)) := by
    intro n
    have hn0 : 0 < (n : ℝ) + 1 := by linarith [hL n]
    have hM'0 : 0 ≤ M' * (1 / ((n : ℝ) + 1)) := by
      have : 0 ≤ t - t₀ := by linarith [ht.1]
      positivity
    rw [← ENNReal.ofReal_le_ofReal_iff hM'0]
    refine (ofReal_abs_integral_le _).trans ?_
    have m₄ : Measurable fun q : ℝ × ℝ => ENNReal.ofReal |∫ v, corFl F χ₁ χ₄ ϱ t₀ T y f (χ n) (q, v)| :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (int_joint (corFl_meas h hcb (χ n))))
    rw [lintegral_prod _ m₄.aemeasurable]
    calc _ ≤ ∫⁻ _ in Icc t₀ t, ENNReal.ofReal (Cχ / ((n : ℝ) + 1) * (W * angInt (p - 2))) * Mw := by
          refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
          have hqI : q ∈ Icc t₀ T := ⟨hq.1, hq.2.trans ht.2⟩
          calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal (Cχ / ((n : ℝ) + 1) * (W * angInt (p - 2))) * ENNReal.ofReal (w q (y q x)) := by
                refine lintegral_mono_ae ?_
                filter_upwards [corFl_vel h hcb (hχ n) hqI] with x hx
                exact (ofReal_abs_integral_le _).trans hx.1
            _ ≤ _ := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                exact mul_le_mul' le_rfl (hw q hqI)
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Icc]
          nth_rewrite 1 [← ENNReal.ofReal_toReal hMw]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [hM']; field_simp
  have key : ∀ n, (∫ z : Phase, χ n z.1 * wEnt F y f t z) - (∫ z : Phase, χ n z.1 * (f t z * corR F χ₁ χ₄ ϱ t (y t z.1) z.2)) ≤
      (∫ z : Phase, χ n z.1 * wEnt F y f t₀ z) - (∫ z : Phase, χ n z.1 * (f t₀ z * corR F χ₁ χ₄ ϱ t₀ (y t₀ z.1) z.2)) +
        (∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), χ n q.2 * (sTm F χ₁ χ₄ ϱ y f q - dTh F y f q)) +
        (t - t₀) * (ENNReal.ofReal (e n)).toReal + M' * (1 / ((n : ℝ) + 1)) := by
    intro n
    have h1 := cut_real h hE hcb hMw hw (hL n) (hχ n) ht
    have h2 := b6 n
    have h3 := (neg_abs_le _).trans' (neg_le_neg (b7 n))
    simp only [corIn] at h1
    linarith
  have hfin := le_of_tendsto_of_tendsto' (l1.sub l3) (((((l2.sub l4).add l5).add l6).add l7)) key
  simpa using hfin

end TwoBal

end GasFollowsEuler
