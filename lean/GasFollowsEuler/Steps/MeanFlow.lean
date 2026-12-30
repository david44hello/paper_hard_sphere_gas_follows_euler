-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.SmoothFlow

public import GasFollowsEuler.Steps.WaveMean

import GasFollowsEuler.Steps.Examples

import GasFollowsEuler.Steps.ErrMomentsAux

import BoltzmannRelaxation.Proofs.PartB_L1

import Mathlib.Tactic

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Bounds for a smooth flow -/

/-- All values of a smooth flow are values in the bounded interval `[-|L₀|, |L₀|]`. -/
private lemma flow_clamp {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    ∃ x' ∈ Icc (-|L₀|) |L₀|, U t x = U t x' := by
  have habs := abs_nonneg L₀
  have hle := le_abs_self L₀
  rcases le_total x (-|L₀|) with hx | hx
  · obtain ⟨S, hS⟩ := hU.left
    exact ⟨-|L₀|, ⟨le_rfl, by linarith⟩, by rw [hS t ht x (by linarith), hS t ht _ (by linarith)]⟩
  · rcases le_total x |L₀| with hx' | hx'
    · exact ⟨x, ⟨hx, hx'⟩, rfl⟩
    · obtain ⟨S, hS⟩ := hU.right
      exact ⟨|L₀|, ⟨by linarith, le_rfl⟩, by rw [hS t ht x (by linarith), hS t ht _ (by linarith)]⟩

/-- The states of a smooth flow lie in a box. -/
private lemma flow_box {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ m B : ℝ, 0 < m ∧ m ≤ 1 ∧ 1 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x, (U t x).InBox m B := by
  set K : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (-|L₀|) |L₀| with hK
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hsub : K ⊆ Icc 0 T ×ˢ (univ : Set ℝ) := prod_mono_right (subset_univ _)
  have habs := abs_nonneg L₀
  have hKne : K.Nonempty := ⟨(0, 0), ⟨le_rfl, hU.T_pos.le⟩, by linarith, habs⟩
  have cρ := hU.smooth_ρ.continuousOn.mono hsub
  have cu := hU.smooth_u.continuousOn.mono hsub
  have cθ := hU.smooth_θ.continuousOn.mono hsub
  obtain ⟨q₁, hq₁, hm₁⟩ := hKc.exists_isMinOn hKne cρ
  obtain ⟨q₂, hq₂, hm₂⟩ := hKc.exists_isMinOn hKne cθ
  obtain ⟨B₁, hB₁⟩ := hKc.exists_bound_of_continuousOn cρ
  obtain ⟨B₂, hB₂⟩ := hKc.exists_bound_of_continuousOn cu
  obtain ⟨B₃, hB₃⟩ := hKc.exists_bound_of_continuousOn cθ
  have p₁ := (hU.pos q₁.1 hq₁.1 q₁.2).1
  have p₂ := (hU.pos q₂.1 hq₂.1 q₂.2).2
  refine ⟨min 1 (min (U q₁.1 q₁.2).ρ (U q₂.1 q₂.2).θ), max 1 (max B₁ (max B₂ B₃)), by positivity, min_le_left _ _,
    le_max_left _ _, fun t ht x => ?_⟩
  obtain ⟨x', hx', hxx⟩ := flow_clamp hU ht x
  rw [hxx]
  have hq : (t, x') ∈ K := ⟨ht, hx'⟩
  have l₁ : (U q₁.1 q₁.2).ρ ≤ (U t x').ρ := hm₁ hq
  have l₂ : (U q₂.1 q₂.2).θ ≤ (U t x').θ := hm₂ hq
  have b₁ : |(U t x').ρ| ≤ B₁ := hB₁ _ hq
  have b₂ : |(U t x').u| ≤ B₂ := hB₂ _ hq
  have b₃ : |(U t x').θ| ≤ B₃ := hB₃ _ hq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact ((min_le_right _ _).trans (min_le_left _ _)).trans l₁
  · exact ((le_abs_self _).trans b₁).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact b₂.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact ((min_le_right _ _).trans (min_le_right _ _)).trans l₂
  · exact ((le_abs_self _).trans b₃).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

/-- The Maxwellian of a smooth flow is continuous in `(x, v)`. -/
private lemma flowGas_continuous {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Continuous (flowGas U t) := by
  have hmaps : ∀ z : Phase, (t, z.1) ∈ Icc 0 T ×ˢ (univ : Set ℝ) := fun z => ⟨ht, mem_univ _⟩
  have hpair : Continuous fun z : Phase => (t, z.1) := by fun_prop
  have cρ : Continuous fun z : Phase => (U t z.1).ρ := hU.smooth_ρ.continuousOn.comp_continuous hpair hmaps
  have cu : Continuous fun z : Phase => (U t z.1).u := hU.smooth_u.continuousOn.comp_continuous hpair hmaps
  have cθ : Continuous fun z : Phase => (U t z.1).θ := hU.smooth_θ.continuousOn.comp_continuous hpair hmaps
  have hθ : ∀ z : Phase, 0 < (U t z.1).θ := fun z => (hU.pos t ht z.1).2
  unfold flowGas State.gas maxwellian
  refine (cρ.mul ((continuous_const.mul cθ).rpow_const fun z => Or.inl ?_)).mul (Real.continuous_exp.comp ?_)
  · exact (mul_pos (by positivity) (hθ z)).ne'
  · refine Continuous.div (by fun_prop) (continuous_const.mul cθ) fun z => ?_
    exact (mul_pos two_pos (hθ z)).ne'

private lemma flowGas_pos {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Phase) :
    0 < flowGas U t z :=
  maxwellian_pos (hU.pos t ht z.1).1 (hU.pos t ht z.1).2 _ _

/-- The mass of a Maxwellian as an integral with values in `[0, ∞]`. -/
private lemma lintegral_gas {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) :
    ∫⁻ v, ENNReal.ofReal (S.gas v) = ENNReal.ofReal S.ρ := by
  have hint : ∫ v, S.gas v = S.ρ := integral_maxwellian hθ _
  have hi : Integrable S.gas := Integrable.of_integral_ne_zero (by rw [hint]; exact hρ.ne')
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun v => (maxwellian_pos hρ hθ _ v).le), hint]

/-- A Gaussian bound gives a bound with any power of the weight. -/
private lemma ang_rpow_mul_le {K q : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ q) :
    ∃ P ≥ (1 : ℝ), ∀ M : Vec3 → ℝ, ErrAux.GasBd K M → ∀ v, ang v ^ q * M v ≤ P := by
  have hK0 : 0 < K := by linarith
  obtain ⟨K₂, hK₂, hbd⟩ := maxwellian_weighted_bound q 1 (K / 2) 0 hq one_pos (by positivity)
  set c₀ : ℝ := (2 * Real.pi * (K / 2)) ^ (-(3 : ℝ) / 2) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  refine ⟨max 1 (K * (K₂ / c₀)), le_max_left _ _, fun M hM v => ?_⟩
  have ha : 0 < ang v ^ q := Real.rpow_pos_of_pos (ang_pos v) q
  have hgauss : ang v ^ q * (c₀ * Real.exp (-‖v‖ ^ 2 / K)) ≤ K₂ := by
    have hv := hbd v
    unfold maxwellian at hv
    rw [one_mul, sub_zero, ← hc₀, mul_div_cancel₀ K two_ne_zero] at hv
    exact hv
  have hexp : Real.exp (-(K⁻¹ * ang v ^ 2)) ≤ Real.exp (-‖v‖ ^ 2 / K) := by
    apply Real.exp_le_exp.mpr
    have hinv : 0 < K⁻¹ := inv_pos.mpr hK0
    rw [ang_sq, div_eq_mul_inv]
    nlinarith
  refine le_trans ?_ (le_max_right _ _)
  calc ang v ^ q * M v ≤ ang v ^ q * (K * Real.exp (-‖v‖ ^ 2 / K)) :=
        mul_le_mul_of_nonneg_left ((hM.upper v).trans (mul_le_mul_of_nonneg_left hexp hK0.le)) ha.le
    _ = K * (ang v ^ q * (c₀ * Real.exp (-‖v‖ ^ 2 / K)) / c₀) := by field_simp
    _ ≤ K * (K₂ / c₀) := by gcongr

/-- The norm of the datum of a smooth flow is finite. -/
private lemma flowGas_norm {T L₀ q : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) (hq : 0 ≤ q) :
    ∃ P ≥ (1 : ℝ), ∀ t ∈ Icc 0 T, phaseNorm q (flowGas U t) ≤ ENNReal.ofReal P := by
  obtain ⟨m, B, hm, hm1, hB, hbox⟩ := flow_box hU
  have hB0 : 0 < B := by linarith
  have hc : (⟨min m B⁻¹, max B m⁻¹, 1, 1, 2, fun _ => 0⟩ : RefConst).Good :=
    ⟨lt_min hm (inv_pos.mpr hB0), (min_le_left _ _).trans hm1, hB.trans (le_max_left _ _), le_rfl, by norm_num,
      by norm_num, fun _ => le_rfl⟩
  obtain ⟨K, hK, hgas⟩ := ErrAux.gas_two_sided hc
  obtain ⟨P, hP, hbd⟩ := ang_rpow_mul_le hK hq
  refine ⟨P, hP, fun t ht => essSup_le_of_ae_le _ (Eventually.of_forall fun z => ENNReal.ofReal_le_ofReal ?_)⟩
  rw [abs_of_pos (flowGas_pos hU ht z)]
  obtain ⟨b₁, b₂, b₃, b₄, b₅⟩ := hbox t ht z.1
  have hρ : 0 < (U t z.1).ρ := hm.trans_le b₁
  have hG := hgas (U t z.1).ρ⁻¹ (U t z.1).u (U t z.1).θ ((min_le_right _ _).trans (inv_anti₀ hρ b₂))
    ((inv_anti₀ hm b₁).trans (le_max_right _ _)) (b₃.trans (le_max_left _ _)) ((min_le_left _ _).trans b₄)
    (b₅.trans (le_max_left _ _))
  rw [inv_inv] at hG
  exact hbd _ hG z.2

/-! ### The entropy -/

private lemma relEnt_self (g : Phase → ℝ) : relEnt g g = 0 := by
  have hz : ∀ z, relDensity (g z) (g z) = 0 := fun z => by
    unfold relDensity
    rcases eq_or_ne (g z) 0 with h | h
    · simp [h]
    · simp [div_self h]
  unfold relEnt
  simp [hz]

private lemma relEnt_congr {f g M : Phase → ℝ} (hfg : g =ᵐ[volume] f) : relEnt g M = relEnt f M := by
  unfold relEnt
  refine lintegral_congr_ae ?_
  filter_upwards [hfg] with z hz
  rw [hz]

/-- If one gas is near two others, these two are near each other. -/
private lemma hellinger_two {f M N : Phase → ℝ} (hf : Measurable f) (hM : Measurable M) (hf0 : ∀ z, 0 ≤ f z)
    (hM0 : ∀ z, 0 < M z) (hN0 : ∀ z, 0 < N z) :
    ∫⁻ z, ENNReal.ofReal ((√(M z) - √(N z)) ^ 2) ≤ 2 * (relEnt f M + relEnt f N) := by
  have hpt : ∀ z, ENNReal.ofReal ((√(M z) - √(N z)) ^ 2) ≤
      2 * (ENNReal.ofReal (relDensity (f z) (M z)) + ENNReal.ofReal (relDensity (f z) (N z))) := fun z => by
    have h₁ := ErrAux.relDensity_hellinger (hf0 z) (hM0 z)
    have h₂ := ErrAux.relDensity_hellinger (hf0 z) (hN0 z)
    have h₃ := ErrAux.relDensity_nonneg (hf0 z) (hM0 z)
    have h₄ := ErrAux.relDensity_nonneg (hf0 z) (hN0 z)
    rw [← ENNReal.ofReal_add h₃ h₄, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [sq_nonneg ((√(f z) - √(M z)) + (√(f z) - √(N z)))]
  have hmeas : Measurable fun z => ENNReal.ofReal (relDensity (f z) (M z)) := by
    unfold relDensity
    exact (((hf.mul (Real.measurable_log.comp (hf.div hM))).sub hf).add hM).ennreal_ofReal
  refine (lintegral_mono hpt).trans (le_of_eq ?_)
  rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, lintegral_add_left hmeas]
  rfl

/-- If for all small `ε` one gas is within `C ε` of two others, these two agree. -/
private lemma eq_of_near {M N : Phase → ℝ} (hM : Continuous M) (hN : Continuous N) (hM0 : ∀ z, 0 < M z) (hN0 : ∀ z, 0 < N z)
    {C ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hnear : ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∃ f : Phase → ℝ, Measurable f ∧ (∀ z, 0 ≤ f z) ∧ relEnt f M ≤ ENNReal.ofReal (C * ε) ∧
      relEnt f N ≤ ENNReal.ofReal (C * ε)) : M = N := by
  set I : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal ((√(M z) - √(N z)) ^ 2) with hI
  have hle : ∀ ε ∈ Ioc (0 : ℝ) ε₀, I ≤ 2 * (ENNReal.ofReal (C * ε) + ENNReal.ofReal (C * ε)) := fun ε hε => by
    obtain ⟨f, hf, hf0, h₁, h₂⟩ := hnear ε hε
    exact (hellinger_two hf hM.measurable hf0 hM0 hN0).trans (by gcongr)
  have hlim : Tendsto (fun ε : ℝ => 2 * (ENNReal.ofReal (C * ε) + ENNReal.ofReal (C * ε))) (𝓝[>] 0) (𝓝 0) := by
    have hofReal : Tendsto (fun ε : ℝ => ENNReal.ofReal (C * ε)) (𝓝[>] 0) (𝓝 0) := by
      have hcont : Continuous fun ε : ℝ => ENNReal.ofReal (C * ε) :=
        ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)
      have hzero := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using hzero
    have hsum := ENNReal.Tendsto.const_mul (a := 2) (hofReal.add hofReal) (Or.inr (by norm_num))
    simpa using hsum
  have hI0 : I = 0 := by
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε using hle ε hε
  have hae : M =ᵐ[volume] N := by
    have hmeas : Measurable fun z => ENNReal.ofReal ((√(M z) - √(N z)) ^ 2) :=
      ((hM.measurable.sqrt.sub hN.measurable.sqrt).pow_const 2).ennreal_ofReal
    filter_upwards [(lintegral_eq_zero_iff hmeas).mp hI0] with z hz
    have hsq : (√(M z) - √(N z)) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hz
    have hroot : √(M z) = √(N z) := sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm hsq (sq_nonneg _)))
    exact (Real.sqrt_inj (hM0 z).le (hN0 z).le).mp hroot
  exact (Continuous.ae_eq_iff_eq volume hM hN).mp hae

/-- The sentence after **Theorem 1.2**: over a bounded interval of `x` the distance between the gas and the flow in the mean is at
most a constant times `ε^{1/2}`. -/
theorem smooth_flow_in_mean (H : CitedInputs) {p P h T L₀ a b : ℝ} {U : ℝ → ℝ → State} (hp : 6 < p) (hP : 0 < P) (hh : 0 < h)
    (hU : IsSmoothFlow T L₀ U) :
    ∃ ε₀ > (0 : ℝ), ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) ε₀, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (h * ε) →
        IsSolution ε p 0 (Icc 0 T) f f₀ → ∀ t ∈ Icc 0 T,
          ∫⁻ z in Icc a b ×ˢ (univ : Set Vec3), ENNReal.ofReal |f t z - flowGas U t z| ≤
            ENNReal.ofReal (C * ε ^ (1 / 2 : ℝ)) := by
  obtain ⟨m, B, hm, _, hB, hbox⟩ := flow_box hU
  obtain ⟨ε₀, hε₀, C, hmain, _⟩ := smooth_flow_survives H hp hP hh hU
  set C₁ : ℝ := max C 0 with hC₁
  set ℓ : ℝ := max (b - a) 0 with hℓ
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  have hℓ0 : 0 ≤ ℓ := le_max_right _ _
  refine ⟨min ε₀ 1, by positivity, C₁ + 2 * √(B * ℓ * C₁), fun ε hε f f₀ hf₀m hf₀n hf₀p hent hsol t ht => ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2.trans (min_le_right _ _)
  obtain ⟨f', _, huniq, hbd⟩ := hmain ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ f₀ hf₀m hf₀n hf₀p hent
  have hrel : relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal (C₁ * ε) := by
    rw [relEnt_congr (huniq f hsol t ht)]
    exact (hbd t ht).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0.le))
  have hmass : ∀ x ∈ Icc a b, ∫⁻ v, ENNReal.ofReal (flowGas U t (x, v)) ≤ ENNReal.ofReal B := fun x _ => by
    refine (lintegral_gas (hU.pos t ht x).1 (hU.pos t ht x).2).le.trans (ENNReal.ofReal_le_ofReal ?_)
    exact (hbox t ht x).2.1
  have hvol : volume (Icc a b) ≤ ENNReal.ofReal ℓ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hmean := mean_le_relEnt (hsol.meas.comp measurable_prodMk_left) (flowGas_continuous hU ht).measurable
    (hsol.nonneg t ht) (flowGas_pos hU ht) measurableSet_Icc hℓ0 (by linarith : (0 : ℝ) ≤ B) (by positivity) hvol hmass hrel
  refine hmean.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← Real.sqrt_eq_rpow]
  have hsq : √(B * ℓ * (C₁ * ε)) = √(B * ℓ * C₁) * √ε := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity)]
  have hlin : ε ≤ √ε := Real.le_sqrt_of_sq_le (by nlinarith)
  rw [hsq]
  nlinarith [mul_le_mul_of_nonneg_left hlin hC₁0]

/-- A smooth flow is determined by its values at the time zero. This follows from Theorem 1.2: for small `ε` one and the same gas
is near both flows. -/
theorem smooth_flow_unique (H : CitedInputs) {T L₀ L₁ : ℝ} {U V : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U)
    (hV : IsSmoothFlow T L₁ V) (h0 : U 0 = V 0) : ∀ t ∈ Icc 0 T, U t = V t := by
  intro t ht
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hU.T_pos.le⟩
  have hdat : flowGas U 0 = flowGas V 0 := by unfold flowGas; rw [h0]
  obtain ⟨P, hP1, hP⟩ := flowGas_norm (q := 7) hU (by norm_num)
  have hP0 : 0 < P := by linarith
  obtain ⟨ε₁, hε₁, C₁, hmain₁, _⟩ := smooth_flow_survives H (p := 7) (h := 1) (by norm_num) hP0 one_pos hU
  obtain ⟨ε₂, hε₂, C₂, hmain₂, _⟩ := smooth_flow_survives H (p := 7) (h := 1) (by norm_num) hP0 one_pos hV
  have hgas : flowGas U t = flowGas V t := by
    refine eq_of_near (C := max C₁ C₂) (flowGas_continuous hU ht) (flowGas_continuous hV ht) (flowGas_pos hU ht)
      (flowGas_pos hV ht) (lt_min hε₁ hε₂) fun ε hε => ?_
    obtain ⟨f, hf, _, hfb⟩ := hmain₁ ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ (flowGas U 0)
      (flowGas_continuous hU h0T).measurable (fun z => (flowGas_pos hU h0T z).le) (hP 0 h0T) (by rw [relEnt_self]; exact zero_le)
    obtain ⟨g, _, hgu, hgb⟩ := hmain₂ ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ (flowGas U 0)
      (flowGas_continuous hU h0T).measurable (fun z => (flowGas_pos hU h0T z).le) (hP 0 h0T)
      (by rw [hdat, relEnt_self]; exact zero_le)
    refine ⟨f t, hf.meas.comp measurable_prodMk_left, hf.nonneg t ht, (hfb t ht).2.trans ?_, ?_⟩
    · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.1.le)
    · rw [relEnt_congr (hgu f hf t ht)]
      exact (hgb t ht).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hε.1.le))
  funext x
  have hx : (U t x).gas = (V t x).gas := funext fun v => congrFun hgas (x, v)
  rw [← gasState_gas (hU.pos t ht x).1 (hU.pos t ht x).2, hx, gasState_gas (hV.pos t ht x).1 (hV.pos t ht x).2]

end GasFollowsEuler
