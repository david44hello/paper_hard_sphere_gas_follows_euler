-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.ScaledFlow

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The change of the units -/

/-- The change of the unit of length. -/
private noncomputable def sfEquiv {c : ℝ} (hc : 0 < c) : Phase ≃ᵐ Phase where
  toFun z := (z.1 / c, z.2)
  invFun z := (z.1 * c, z.2)
  left_inv z := by ext <;> simp [hc.ne']
  right_inv z := by ext <;> simp [hc.ne']
  measurable_toFun := by simp only [Equiv.coe_fn_mk]; fun_prop
  measurable_invFun := by simp only [Equiv.coe_fn_symm_mk]; fun_prop

private lemma sf_map {c : ℝ} (hc : 0 < c) :
    Measure.map (sfEquiv hc) (volume : Measure Phase) = ENNReal.ofReal c • (volume : Measure Phase) := by
  ext A hA
  have hm : MeasurableSet (sfEquiv hc ⁻¹' A) := (sfEquiv hc).measurable hA
  rw [Measure.map_apply (sfEquiv hc).measurable hA, Measure.smul_apply, smul_eq_mul, Measure.volume_eq_prod,
    Measure.prod_apply_symm hm, Measure.prod_apply_symm hA,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun v => ?_
  have h := Real.volume_preimage_mul_right (inv_ne_zero hc.ne') ((fun x : ℝ => ((x, v) : Phase)) ⁻¹' A)
  rw [inv_inv, abs_of_pos hc] at h
  rw [← h]
  rfl

private lemma sf_ae {c : ℝ} (hc : 0 < c) {P : Phase → Prop} :
    (∀ᵐ z : Phase, P (z.1 / c, z.2)) ↔ ∀ᵐ z : Phase, P z := by
  have h1 := (sfEquiv hc).measurableEmbedding.ae_map_iff (μ := (volume : Measure Phase)) (p := P)
  rw [sf_map hc, Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hc).ne'] at h1
  exact h1.symm

/-- The norm does not depend on the unit of length. -/
private lemma sf_norm {c : ℝ} (hc : 0 < c) (p : ℝ) (F : Phase → ℝ) :
    phaseNorm p (fun z => F (z.1 / c, z.2)) = phaseNorm p F := by
  have h1 := (sfEquiv hc).measurableEmbedding.essSup_map_measure (μ := (volume : Measure Phase))
    (g := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |F z|))
  rw [sf_map hc, essSup, Measure.ae_ennreal_smul_measure_eq (ENNReal.ofReal_pos.mpr hc).ne'] at h1
  exact h1.symm

/-- The entropy is proportional to the unit of length. -/
private lemma sf_ent {c : ℝ} (hc : 0 < c) (F G : Phase → ℝ) :
    relEnt (fun z => F (z.1 / c, z.2)) (fun z => G (z.1 / c, z.2)) = ENNReal.ofReal c * relEnt F G := by
  have h1 := (sfEquiv hc).measurableEmbedding.lintegral_map (μ := (volume : Measure Phase))
    (fun z : Phase => ENNReal.ofReal (relDensity (F z) (G z)))
  rw [sf_map hc, lintegral_smul_measure] at h1
  exact h1.symm

private lemma sf_interval {G : ℝ → ℝ} {c a t d : ℝ} (hc : 0 < c) (h : IntervalIntegrable G volume a (t / c - d)) :
    IntervalIntegrable (fun s => G (s / c - d)) volume ((a + d) * c) t := by
  have h1 := (h.comp_sub_right d).comp_mul_right (c := c⁻¹)
  have e : (t / c - d + d) / c⁻¹ = t := by field_simp; ring
  rw [e, div_inv_eq_mul] at h1
  simpa only [div_eq_mul_inv] using h1

/-- A solution in other units, and with another origin of the time. -/
private lemma sf_scale {ε ε' p a a' c d : ℝ} {I I' : Set ℝ} (hc : 0 < c) (ha : a' / c - d = a) (hε : ε'⁻¹ = ε⁻¹ / c)
    (hI : ∀ t ∈ I', t / c - d ∈ I) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hf : IsSolution ε p a I f f₀) :
    IsSolution ε' p a' I' (fun t z => f (t / c - d) (z.1 / c, z.2)) (fun z => f₀ (z.1 / c, z.2)) := by
  refine ⟨?_, fun t ht z => hf.nonneg _ (hI t ht) _, fun T hT => ?_, ?_, ?_⟩
  · have h1 : Measurable fun q : ℝ × Phase => ((q.1 / c - d, (q.2.1 / c, q.2.2)) : ℝ × Phase) := by fun_prop
    exact hf.meas.comp h1
  · obtain ⟨W, hW⟩ := hf.bounded _ (hI T hT)
    refine ⟨W, fun t ht => ?_⟩
    rw [sf_norm hc p (f (t / c - d))]
    refine hW _ ⟨?_, ?_⟩
    · rw [← ha]; have := ht.1; gcongr
    · have := ht.2; gcongr
  · simp only [ha]
    exact (sf_ae hc (P := fun z => f a z = f₀ z)).mpr hf.init
  · have h1 := (sf_ae hc).mpr hf.mild
    filter_upwards [h1] with z hz t ht
    obtain ⟨h2, h3⟩ := hz _ (hI t ht)
    have hx : ∀ s : ℝ, (z.1 + (s - a') * z.2 0) / c = z.1 / c + (s / c - d - a) * z.2 0 := fun s => by
      rw [← ha]; field_simp; ring
    have ha' : (a + d) * c = a' := by rw [← ha]; field_simp; ring
    simp only [hx]
    set G : ℝ → ℝ := fun s => Q (fun w => f s (z.1 / c + (s - a) * z.2 0, w)) z.2 with hG
    have h4 := sf_interval hc h2
    rw [ha'] at h4
    refine ⟨h4, ?_⟩
    have h5 : (∫ s in a'..t, G (s / c - d)) = c * ∫ s in a..(t / c - d), G s := by
      rw [intervalIntegral.integral_comp_div_sub G hc.ne', ha, smul_eq_mul]
    change _ = _ + ε'⁻¹ * ∫ s in a'..t, G (s / c - d)
    rw [h5, hε, ha, h3]
    field_simp

/-- A change of the units: with `t₀ = 1/ε` the function `f(t, x, v)` solves the equation with `ε` for `0 ≤ t ≤ T` if and only if
`f((t - t₀)/t₀, x/t₀, v)` solves the one with `ε = 1` for `t₀ ≤ t ≤ (1 + T) t₀`. -/
theorem solution_scaling {p T t₀ : ℝ} (ht₀ : 0 < t₀) (hT : 0 ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} :
    IsSolution t₀⁻¹ p 0 (Icc 0 T) f f₀ ↔
      IsSolution 1 p t₀ (Icc t₀ ((1 + T) * t₀)) (fun t z => f (t / t₀ - 1) (z.1 / t₀, z.2))
        (fun z => f₀ (z.1 / t₀, z.2)) := by
  constructor
  · intro h
    refine sf_scale ht₀ (by rw [div_self ht₀.ne', sub_self]) (by rw [inv_inv, inv_one, div_self ht₀.ne']) (fun t ht => ?_) h
    have h1 : t / t₀ - 1 = (t - t₀) / t₀ := by field_simp
    rw [h1]
    refine ⟨div_nonneg (by linarith [ht.1]) ht₀.le, ?_⟩
    rw [div_le_iff₀ ht₀]; linarith [ht.2]
  · intro h
    have hc := inv_pos.mpr ht₀
    have h2 := sf_scale (ε' := t₀⁻¹) (a' := 0) (d := -t₀) (I' := Icc 0 T) hc (by simp)
      (by rw [inv_inv, inv_one, one_div, inv_inv]) (fun t ht => ?_) h
    · have e1 : (fun (t : ℝ) (z : Phase) => f ((t / t₀⁻¹ - -t₀) / t₀ - 1) (z.1 / t₀⁻¹ / t₀, z.2)) = f := by
        ext t z
        have h3 : (t / t₀⁻¹ - -t₀) / t₀ - 1 = t := by field_simp; ring
        have h4 : z.1 / t₀⁻¹ / t₀ = z.1 := by field_simp
        rw [h3, h4]
      have e2 : (fun z : Phase => f₀ (z.1 / t₀⁻¹ / t₀, z.2)) = f₀ := by
        ext z
        have h4 : z.1 / t₀⁻¹ / t₀ = z.1 := by field_simp
        rw [h4]
      simp only at h2
      rw [e1, e2] at h2
      exact h2
    · have h1 : t / t₀⁻¹ - -t₀ = (1 + t) * t₀ := by field_simp; ring
      have := ht.1
      have := ht.2
      rw [h1]
      constructor
      · nlinarith
      · gcongr

/-- **Theorem 1.2.** Rough disturbances of a smooth flow. -/
theorem smooth_flow_survives (H : CitedInputs) {p P h T L₀ : ℝ} {U : ℝ → ℝ → State} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h)
    (hU : IsSmoothFlow T L₀ U) :
    ∃ ε₀ > (0 : ℝ), ∃ C : ℝ,
      (∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (h * ε) →
          ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Icc 0 T) g f₀ → ∀ t ∈ Icc 0 T, g t =ᵐ[volume] f t) ∧
            ∀ t ∈ Icc 0 T, phaseNorm p (f t) ≤ ENNReal.ofReal C ∧
              relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal (C * ε)) ∧
      ∀ κ > (0 : ℝ), ∃ C' : ℝ, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
        phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (h * ε) →
        IsSolution ε p 0 (Icc 0 T) f f₀ →
          ∃ Bad : Set ℝ, MeasurableSet Bad ∧ volume Bad ≤ ENNReal.ofReal (C' * ε) ∧
            ∀ t ∈ Icc 0 T, t ∉ Bad → phaseNorm p (fun z => f t z - flowGas U t z) ≤ ENNReal.ofReal κ := by
  have hT := hU.T_pos
  obtain ⟨ts, hts, W, hW, C, hC, α, hα, H₁, H₂, -⟩ := scaled_flow H hp (le_max_left 1 P) hh.le hU
  have hts0 : 0 < ts := by linarith
  -- the numbers for a given `ε`
  have key : ∀ ε ∈ Ioc (0 : ℝ) ts⁻¹, 0 < ε⁻¹ ∧ ts ≤ ε⁻¹ ∧ ε⁻¹ ∈ Icc ε⁻¹ ((1 + T / 2) * ε⁻¹) ∧ ε⁻¹ ≤ (1 + T) * ε⁻¹ := by
    intro ε hε
    have h1 := inv_pos.mpr hε.1
    refine ⟨h1, ?_, ⟨le_rfl, ?_⟩, ?_⟩
    · rw [le_inv_comm₀ hts0 hε.1]; exact hε.2
    · nlinarith
    · nlinarith
  have hflow : ∀ t₀ > (0 : ℝ), ∀ t : ℝ, scaledFlowGas U t₀ t = fun z => flowGas U (t / t₀ - 1) (z.1 / t₀, z.2) :=
    fun _ _ _ => rfl
  -- the datum
  have hdat : ∀ ε ∈ Ioc (0 : ℝ) ts⁻¹, ∀ f₀ : Phase → ℝ, phaseNorm p f₀ ≤ ENNReal.ofReal P →
      relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (h * ε) →
        phaseNorm p (fun z => f₀ (z.1 / ε⁻¹, z.2)) ≤ ENNReal.ofReal (max 1 P) ∧
        relEnt (fun z => f₀ (z.1 / ε⁻¹, z.2)) (scaledFlowGas U ε⁻¹ ε⁻¹) ≤ ENNReal.ofReal h := by
    intro ε hε f₀ h1 h2
    obtain ⟨h3, -⟩ := key ε hε
    refine ⟨?_, ?_⟩
    · rw [sf_norm h3]; exact h1.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    · rw [hflow _ h3, div_self h3.ne', sub_self, sf_ent h3]
      calc ENNReal.ofReal ε⁻¹ * relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal ε⁻¹ * ENNReal.ofReal (h * ε) := by gcongr
        _ = ENNReal.ofReal h := by
          rw [← ENNReal.ofReal_mul h3.le]; congr 1; have := hε.1; field_simp
  -- the time in the new units
  have htime : ∀ ε ∈ Ioc (0 : ℝ) ts⁻¹, ∀ t ∈ Icc 0 T,
      (1 + t) * ε⁻¹ ∈ Icc ε⁻¹ ((1 + T) * ε⁻¹) ∧ (1 + t) * ε⁻¹ / ε⁻¹ - 1 = t := by
    intro ε hε t ht
    obtain ⟨h3, -⟩ := key ε hε
    refine ⟨⟨by nlinarith [ht.1], ?_⟩, by rw [mul_div_cancel_right₀ _ h3.ne']; ring⟩
    have := ht.2
    gcongr
  refine ⟨ts⁻¹, inv_pos.mpr hts0, max W (C * (h + 1)), ?_, ?_⟩
  · intro ε hε f₀ hf₀ hf₀0 hP₀ hE₀
    obtain ⟨h3, h4, h5, h6⟩ := key ε hε
    obtain ⟨hP₁, hE₁⟩ := hdat ε hε f₀ hP₀ hE₀
    obtain ⟨g, hg, hgb⟩ := H₁ ε⁻¹ h4 ε⁻¹ h5 h ⟨hh.le, le_rfl⟩ (fun z => f₀ (z.1 / ε⁻¹, z.2))
      (hf₀.comp (by fun_prop : Measurable fun z : Phase => ((z.1 / ε⁻¹, z.2) : Phase))) (fun z => hf₀0 _) hP₁ hE₁
    obtain ⟨f, hfd⟩ : ∃ f : ℝ → Phase → ℝ, f = fun t z => g ((1 + t) * ε⁻¹) (z.1 * ε⁻¹, z.2) := ⟨_, rfl⟩
    have hfg : (fun (t : ℝ) (z : Phase) => f (t / ε⁻¹ - 1) (z.1 / ε⁻¹, z.2)) = g := by
      ext t z
      have e1 : (1 + (t / ε⁻¹ - 1)) * ε⁻¹ = t := by rw [add_sub_cancel, div_mul_cancel₀ _ h3.ne']
      have e2 : z.1 / ε⁻¹ * ε⁻¹ = z.1 := div_mul_cancel₀ _ h3.ne'
      simp only [hfd]
      rw [e1, e2]
    have hfs : IsSolution ε p 0 (Icc 0 T) f f₀ := by
      have h7 := (solution_scaling (p := p) (f := f) (f₀ := f₀) h3 hT.le).mpr (by rw [hfg]; exact hg)
      rwa [inv_inv] at h7
    have hft : ∀ t ∈ Icc 0 T, (fun z : Phase => f t (z.1 / ε⁻¹, z.2)) = g ((1 + t) * ε⁻¹) := by
      intro t ht
      rw [← hfg]
      simp only [(htime ε hε t ht).2]
    refine ⟨f, hfs, fun g' hg' t ht => ?_, fun t ht => ?_⟩
    · have h7 : IsSolution ε⁻¹⁻¹ p 0 (Icc 0 T) g' f₀ := by rwa [inv_inv]
      have h8 := (solution_scaling (p := p) h3 hT.le).mp h7
      have h9 := solution_unique hp h6 h8 hg _ (htime ε hε t ht).1
      rw [← hft t ht] at h9
      simp only [(htime ε hε t ht).2] at h9
      exact (sf_ae h3 (P := fun z => g' t z = f t z)).mp h9
    · obtain ⟨b1, b2⟩ := hgb _ (htime ε hε t ht).1
      rw [← hft t ht, sf_norm h3] at b1
      refine ⟨b1.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), ?_⟩
      rw [← hft t ht, hflow _ h3, (htime ε hε t ht).2, sf_ent h3] at b2
      have e1 : relEnt (f t) (flowGas U t) = ENNReal.ofReal ε * (ENNReal.ofReal ε⁻¹ * relEnt (f t) (flowGas U t)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hε.1.le, mul_inv_cancel₀ hε.1.ne', ENNReal.ofReal_one, one_mul]
      have e2 : (ε⁻¹) ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (hts.trans h4) (by linarith [hα.1])
      rw [e1]
      calc ENNReal.ofReal ε * (ENNReal.ofReal ε⁻¹ * relEnt (f t) (flowGas U t))
          ≤ ENNReal.ofReal ε * ENNReal.ofReal (C * (h + (ε⁻¹) ^ (-α))) := by gcongr
        _ = ENNReal.ofReal (ε * (C * (h + (ε⁻¹) ^ (-α)))) := (ENNReal.ofReal_mul hε.1.le).symm
        _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _)) hε.1.le
          gcongr
  · intro κ hκ
    obtain ⟨C', hC', H₃⟩ := H₂ κ hκ
    refine ⟨C', fun ε hε f f₀ hP₀ hE₀ hf => ?_⟩
    obtain ⟨h3, h4, h5, h6⟩ := key ε hε
    obtain ⟨hP₁, hE₁⟩ := hdat ε hε f₀ hP₀ hE₀
    have h7 : IsSolution ε⁻¹⁻¹ p 0 (Icc 0 T) f f₀ := by rwa [inv_inv]
    have h8 := (solution_scaling (p := p) h3 hT.le).mp h7
    obtain ⟨Bad, hB, hBv, hBad⟩ := H₃ ε⁻¹ h4 ε⁻¹ h5 _ _ hP₁ hE₁ h8
    refine ⟨(fun t : ℝ => (1 + t) * ε⁻¹) ⁻¹' Bad, (by fun_prop : Measurable fun t : ℝ => (1 + t) * ε⁻¹) hB, ?_, ?_⟩
    · have e1 : (fun t : ℝ => (1 + t) * ε⁻¹) ⁻¹' Bad = (fun t : ℝ => 1 + t) ⁻¹' ((fun t : ℝ => t * ε⁻¹) ⁻¹' Bad) := rfl
      rw [e1, measure_preimage_add, Real.volume_preimage_mul_right h3.ne', inv_inv, abs_of_pos hε.1]
      calc ENNReal.ofReal ε * volume Bad ≤ ENNReal.ofReal ε * ENNReal.ofReal C' := by gcongr
        _ = ENNReal.ofReal (C' * ε) := by rw [← ENNReal.ofReal_mul hε.1.le, mul_comm]
    · intro t ht htB
      have h9 := hBad _ (htime ε hε t ht).1 htB
      simp only [hflow _ h3, (htime ε hε t ht).2] at h9
      rwa [sf_norm h3 p (fun z => f t z - flowGas U t z)] at h9

end GasFollowsEuler
