-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CenteredWave

public import GasFollowsEuler.Steps.ChangeRef

import GasFollowsEuler.Steps.StartAux

import BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

open StartDat (stateDist_nonneg stateDist_comm stateDist_triangle)

/-! ### Maxwellians -/

private lemma inBox_mono {m B m' B' : ℝ} (hm : m' ≤ m) (hB : B ≤ B') {S : State} (h : S.InBox m B) : S.InBox m' B' :=
  ⟨hm.trans h.1, h.2.1.trans hB, h.2.2.1.trans hB, hm.trans h.2.2.2.1, h.2.2.2.2.trans hB⟩

private lemma integral_gas {S : State} (hθ : 0 < S.θ) : ∫ v, S.gas v = S.ρ := integral_maxwellian hθ _

private lemma integrable_gas {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) : Integrable S.gas := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_gas hθ]
  exact hρ.ne'

private lemma gas_meas {S : ℝ → State} (h1 : Measurable fun x => (S x).ρ) (h2 : Measurable fun x => (S x).u)
    (h3 : Measurable fun x => (S x).θ) : Measurable (fun z : Phase => (S z.1).gas z.2) := by
  unfold State.gas maxwellian
  have h1' : Measurable (fun z : Phase => (S z.1).ρ) := h1.comp measurable_fst
  have h2' : Measurable (fun z : Phase => (S z.1).u) := h2.comp measurable_fst
  have h3' : Measurable (fun z : Phase => (S z.1).θ) := h3.comp measurable_fst
  have h4 : Measurable (fun z : Phase => ‖z.2 - (S z.1).u • e1‖) :=
    (measurable_snd.sub (h2'.smul_const e1)).norm
  fun_prop

/-- A bound for the density: `s |ρ - ρ_M| ≤ ∫ h[g | M] dv + C s²`. -/
private lemma young_dens {C : ℝ} (hC : 1 ≤ C) {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) {g : Vec3 → ℝ} (hg : Measurable g)
    (hY : ∀ s ∈ Icc (0 : ℝ) C⁻¹, (∫⁻ v, ENNReal.ofReal (s * ang v ^ 2 * |g v - S.gas v|)) ≤
        (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) + ENNReal.ofReal (C * s ^ 2))
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) C⁻¹) :
    ENNReal.ofReal (s * |dens g - S.ρ|) ≤
      (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) + ENNReal.ofReal (C * s ^ 2) := by
  have hC0 : 0 < C := by linarith
  have hC' : 0 < C⁻¹ := by positivity
  have hgas := integrable_gas hρ hθ
  by_cases hE : (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) = ⊤
  · rw [hE]; simp
  have hle : ∀ s ∈ Icc (0 : ℝ) C⁻¹, (∫⁻ v, ENNReal.ofReal (s * |g v - S.gas v|)) ≤
      (∫⁻ v, ENNReal.ofReal (relDensity (g v) (S.gas v))) + ENNReal.ofReal (C * s ^ 2) := by
    intro s hs
    refine le_trans (lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_) (hY s hs)
    have h1 : 1 ≤ ang v ^ 2 := one_le_pow₀ (one_le_ang v)
    have h2 := hs.1
    calc s * |g v - S.gas v| = s * 1 * |g v - S.gas v| := by ring
      _ ≤ _ := by gcongr
  have hint0 : Integrable (fun v => C⁻¹ * (g v - S.gas v)) := by
    refine ⟨((hg.aestronglyMeasurable).sub hgas.aestronglyMeasurable).const_mul _, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) (hle C⁻¹ ⟨hC'.le, le_rfl⟩))
      (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hE, ENNReal.ofReal_lt_top⟩)
    refine lintegral_congr fun v => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hC']
  have hint : Integrable (fun v => g v - S.gas v) := by
    refine (hint0.const_mul C).congr (Eventually.of_forall fun v => ?_)
    simp only
    field_simp
  have hgi : Integrable g := by
    refine (hint.add hgas).congr (Eventually.of_forall fun v => ?_)
    simp
  have h1 : dens g - S.ρ = ∫ v, (g v - S.gas v) := by
    rw [integral_sub hgi hgas, integral_gas hθ]; rfl
  refine le_trans ?_ (hle s hs)
  have hs0 := hs.1
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.abs.const_mul s) (Eventually.of_forall fun v => by positivity),
    integral_const_mul, h1]
  refine ENNReal.ofReal_le_ofReal ?_
  gcongr
  exact abs_integral_le_integral_abs

/-! ### The centered wave as a function of the mass coordinate -/

private lemma continuous_of_lip {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ x x', |g x - g x'| ≤ K * |x - x'|) :
    Continuous g := by
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x x' => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  exact h x x'

private lemma continuous_states {W : ℝ → State} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x x', stateDist (W x) (W x') ≤ K * |x - x'|) :
    Continuous (fun x => (W x).ρ) ∧ Continuous (fun x => (W x).u) ∧ Continuous (fun x => (W x).θ) := by
  refine ⟨continuous_of_lip hK fun x x' => le_trans ?_ (h x x'), continuous_of_lip hK fun x x' => le_trans ?_ (h x x'),
    continuous_of_lip hK fun x x' => le_trans ?_ (h x x')⟩
  · unfold stateDist; linarith [abs_nonneg ((W x).u - (W x').u), abs_nonneg ((W x).θ - (W x').θ)]
  · unfold stateDist; linarith [abs_nonneg ((W x).ρ - (W x').ρ), abs_nonneg ((W x).θ - (W x').θ)]
  · unfold stateDist; linarith [abs_nonneg ((W x).ρ - (W x').ρ), abs_nonneg ((W x).u - (W x').u)]

/-- With the mass coordinate `z(x) = ∫_{x₀}^x ρ^R(x' / t₀) dx'` the state of the wave at `x` is the one at `η = z / t₀`. -/
private lemma wave_eq {L R : State} {t₀ M : ℝ} (ht : 0 < t₀) (hc : ∀ η, centeredWave L R (fanMap L R η) = massWave L R η)
    (hρc : Continuous fun η => (massWave L R η).ρ) (hρ0 : ∀ η, 0 < (massWave L R η).ρ)
    (hρM : ∀ η, (massWave L R η).ρ ≤ M) (hρc' : Continuous fun ξ => (centeredWave L R ξ).ρ) (x : ℝ) :
    centeredWave L R (x / t₀) =
      massWave L R ((∫ r in (t₀ * (massWave L R 0).u)..x, (centeredWave L R (r / t₀)).ρ) / t₀) := by
  have hM : 0 < M := (hρ0 0).trans_le (hρM 0)
  have hτc : Continuous (fun η => ((massWave L R η).ρ)⁻¹) := hρc.inv₀ fun η => (hρ0 η).ne'
  have hd : ∀ η, HasDerivAt (fanMap L R) ((massWave L R η).ρ)⁻¹ η := by
    intro η
    have := intervalIntegral.integral_hasDerivAt_right (hτc.intervalIntegrable 0 η)
      (hτc.stronglyMeasurableAtFilter _ _) hτc.continuousAt
    exact this.const_add _
  have hcont : Continuous (fanMap L R) := continuous_iff_continuousAt.mpr fun η => (hd η).continuousAt
  have hmono : Monotone (fun η => fanMap L R η - η / M) := by
    have hd' : ∀ η, HasDerivAt (fun η => fanMap L R η - η / M) (((massWave L R η).ρ)⁻¹ - 1 / M) η := fun η =>
      (hd η).sub ((hasDerivAt_id η).div_const M)
    refine monotone_of_deriv_nonneg (fun η => (hd' η).differentiableAt) fun η => ?_
    rw [(hd' η).deriv, sub_nonneg, one_div]
    exact inv_anti₀ (hρ0 η) (hρM η)
  have htop : Tendsto (fanMap L R) atTop atTop := by
    have h1 : Tendsto (fun η : ℝ => fanMap L R 0 + η / M) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_div_const hM)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [eventually_ge_atTop 0] with η hη
    have := hmono hη
    simp only [zero_div, sub_zero] at this
    linarith
  have hbot : Tendsto (fanMap L R) atBot atBot := by
    have h1 : Tendsto (fun η : ℝ => fanMap L R 0 + η / M) atBot atBot :=
      tendsto_atBot_add_const_left _ _ (tendsto_id.atBot_div_const hM)
    refine tendsto_atBot_mono' _ ?_ h1
    filter_upwards [eventually_le_atBot 0] with η hη
    have := hmono hη
    simp only [zero_div, sub_zero] at this
    linarith
  obtain ⟨η, hη⟩ := hcont.surjective htop hbot (x / t₀)
  have h0 : fanMap L R 0 = (massWave L R 0).u := by simp [fanMap]
  have hsub := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := η) (f := fun s => t₀ * fanMap L R s)
    (f' := fun s => t₀ * ((massWave L R s).ρ)⁻¹) (g := fun r => (centeredWave L R (r / t₀)).ρ)
    (fun s _ => (hd s).const_mul t₀) (continuous_const.mul hτc).continuousOn
    (hρc'.comp (continuous_id.div_const t₀))
  have hx : t₀ * fanMap L R η = x := by rw [hη]; field_simp
  simp only [hx, h0] at hsub
  have hval : (∫ s in (0 : ℝ)..η, ((fun r => (centeredWave L R (r / t₀)).ρ) ∘ fun s => t₀ * fanMap L R s) s *
      (t₀ * ((massWave L R s).ρ)⁻¹)) = η * t₀ := by
    have : ∀ s, ((fun r => (centeredWave L R (r / t₀)).ρ) ∘ fun s => t₀ * fanMap L R s) s *
        (t₀ * ((massWave L R s).ρ)⁻¹) = t₀ := by
      intro s
      have e : t₀ * fanMap L R s / t₀ = fanMap L R s := by field_simp
      simp only [Function.comp, e, hc]
      have := (hρ0 s).ne'
      field_simp
    simp only [this, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [← hsub, hval, ← hη, hc]
  congr 1
  field_simp

/-! ### The proof -/

/-- **Lemma 4.2:** at the beginning the entropy relative to the reference, in the mass coordinate of the gas, is at most
`C (h + 1)`. -/
theorem entropy_start {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (K : ℝ) (hK : 1 ≤ K) (c : RefConst) (hc : c.Good) :
    ∃ C ≥ (1 : ℝ), ∀ (p h t₀ T : ℝ) (L R : State) (F : Ref) (r d y : ℝ → ℝ → ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      6 < p → 0 ≤ h → h + 1 ≤ t₀ → t₀ ≤ T →
      RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      IsRef c t₀ T F F.a r → Measurable (Function.uncurry d) →
      (∀ y', stateDist (F.state t₀ y') (massWave L R (y' / t₀)) ≤ d t₀ y') → (∀ y', d t₀ y' ≤ K) →
      (∫⁻ y', ENNReal.ofReal (d t₀ y' ^ 2)) ≤ ENNReal.ofReal K →
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ → IsMassCoord t₀ (t₀ * (massWave L R 0).u) (Icc t₀ T) f y →
      relEnt f₀ (waveGas L R t₀) ≤ ENNReal.ofReal h →
        weightedEnt F y f t₀ ≤ ENNReal.ofReal (C * (h + 1)) := by
  obtain ⟨K₀, hK₀, hwave⟩ := centered_wave_props hm hB
  have hK₀p : 0 < K₀ := by linarith
  have hcm := hc.m_pos
  have hcB : 0 < c.B := by linarith [hc.one_le_B]
  obtain ⟨m', hm'⟩ : ∃ m', m' = min (m / K₀) (min c.m c.B⁻¹) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B', B' = max (K₀ * B) (max c.B c.m⁻¹) := ⟨_, rfl⟩
  have hm'0 : 0 < m' := by rw [hm']; positivity
  have hB'1 : 1 ≤ B' := by rw [hB']; exact le_max_of_le_left (by nlinarith)
  have a1 : m' ≤ m / K₀ := by rw [hm']; exact min_le_left _ _
  have a2 : m' ≤ c.m := by rw [hm']; exact (min_le_right _ _).trans (min_le_left _ _)
  have a3 : m' ≤ c.B⁻¹ := by rw [hm']; exact (min_le_right _ _).trans (min_le_right _ _)
  have a4 : K₀ * B ≤ B' := by rw [hB']; exact le_max_left _ _
  have a5 : c.B ≤ B' := by rw [hB']; exact (le_max_left _ _).trans (le_max_right _ _)
  have a6 : c.m⁻¹ ≤ B' := by rw [hB']; exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C, hC, hchange⟩ := change_reference hm'0 hB'1
  have hC0 : 0 < C := by linarith
  obtain ⟨r₀, hr₀⟩ : ∃ r₀, r₀ = min m' 1 := ⟨_, rfl⟩
  have hr0 : 0 < r₀ := by rw [hr₀]; positivity
  have hr1 : r₀ ≤ 1 := by rw [hr₀]; exact min_le_right _ _
  have hrm : r₀ ≤ m' := by rw [hr₀]; exact min_le_left _ _
  obtain ⟨A, hA⟩ : ∃ A, A = 2 / r₀ * (K₀ + 2 * C / r₀) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = 2 * (2 * A * K₀ ^ 2 * (C + A) ^ 2) + 2 * (2 / r₀ * K + 16 * C * K ^ 2 / r₀ ^ 2) := ⟨_, rfl⟩
  have hC₁0 : 0 ≤ C₁ := by rw [hC₁]; positivity
  refine ⟨c.B * (C + C * C₁) + 1, by nlinarith [mul_nonneg hcB.le (by positivity : 0 ≤ C + C * C₁)], ?_⟩
  intro p h t₀ T L R F r d y f f₀ hp h0 ht hT hLR hL hR hM hF hdm hd hdK hdi hf hy hent
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, -, -⟩ := hwave L R hLR hL hR hM
  have ht0 : 0 < t₀ := by linarith
  have htI : t₀ ∈ Icc t₀ T := ⟨le_rfl, hT⟩
  obtain ⟨cρ, cu, cθ⟩ := continuous_states hK₀p.le w5
  obtain ⟨cρ', -, -⟩ := continuous_states hK₀p.le w4
  have hmK : 0 < m / K₀ := by positivity
  have hdiv : Continuous (fun x : ℝ => x / t₀) := continuous_id.div_const t₀
  have hfm : Measurable (f t₀) := hf.meas.comp measurable_prodMk_left
  have hwm : Measurable (waveGas L R t₀) :=
    gas_meas (S := fun x => centeredWave L R (x / t₀)) (cρ.comp hdiv).measurable (cu.comp hdiv).measurable
      (cθ.comp hdiv).measurable
  have hbox1 : ∀ x, (centeredWave L R (x / t₀)).InBox m' B' := fun x => inBox_mono a1 a4 (w3 _)
  have hbox2 : ∀ y', (F.state t₀ y').InBox m' B' := by
    intro y'
    obtain ⟨t1, t2⟩ := hF.box_τ t₀ htI y'
    obtain ⟨t3, t4⟩ := hF.box_θ t₀ htI y'
    refine ⟨a3.trans ?_, le_trans ?_ a6, (hF.box_u t₀ htI y').trans a5, a2.trans t3, t4.trans a5⟩
    · exact inv_anti₀ (hcm.trans_le t1) t2
    · exact inv_anti₀ hcm t1
  have hrelm : Measurable (fun z : Phase => ENNReal.ofReal (relDensity (f t₀ z) (waveGas L R t₀ z))) := by
    unfold relDensity
    exact (((hfm.mul (Real.measurable_log.comp (hfm.div hwm))).sub hfm).add hwm).ennreal_ofReal
  -- the entropy as a function of `x`
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ≥0∞, E = fun x => ∫⁻ v, ENNReal.ofReal (relDensity (f t₀ (x, v)) ((centeredWave L R (x / t₀)).gas v)) :=
    ⟨_, rfl⟩
  have hEm : Measurable E := by
    rw [hE]
    exact Measurable.lintegral_prod_right' (f := fun z : Phase => ENNReal.ofReal (relDensity (f t₀ z) (waveGas L R t₀ z))) hrelm
  have hEi : (∫⁻ x, E x) ≤ ENNReal.ofReal h := by
    refine le_trans (le_of_eq ?_) hent
    rw [hE]
    have h1 : relEnt f₀ (waveGas L R t₀) = relEnt (f t₀) (waveGas L R t₀) := by
      unfold relEnt
      refine lintegral_congr_ae ?_
      filter_upwards [hf.init] with z hz
      rw [hz]
    rw [h1]
    unfold relEnt
    rw [Measure.volume_eq_prod, lintegral_prod _ hrelm.aemeasurable]
    rfl
  -- the data on the line
  have hfx : ∀ x, Measurable (fun v => f t₀ (x, v)) := fun x => hfm.comp measurable_prodMk_left
  have H : StartDat C r₀ h t₀ (t₀ * (massWave L R 0).u) (fun x => dens (fun v => f t₀ (x, v)))
      (fun x => (centeredWave L R (x / t₀)).ρ) E (y t₀) :=
    { C1 := hC
      r0 := hr0
      r1 := hr1
      h0 := h0
      ht := ht
      ρm := (hfm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3))).measurable
      ρ0 := fun x => integral_nonneg fun v => hf.nonneg t₀ htI _
      cR := cρ.comp hdiv
      Rge := fun x => hrm.trans (hbox1 x).1
      Em := hEm
      Eint := hEi
      young := by
        intro x s hs
        rw [hE]
        have hb := hbox1 x
        exact young_dens hC (hm'0.trans_le hb.1) (hm'0.trans_le hb.2.2.2.1) (hfx x)
          (hchange _ _ _ hb hb (hfx x) fun v => hf.nonneg t₀ htI _).2 hs
      y0 := hy.base
      ysp := hy.space t₀ htI }
  have hD0 : ∀ y', 0 ≤ d t₀ y' := fun y' => (stateDist_nonneg _ _).trans (hd y')
  have P1 := H.wave_part hK₀p.le hA w4 w6 w7
  have P2 := H.ref_part hK hD0 hdK hdi
  set N : ℝ → ℝ := fun x => (∫ r in (t₀ * (massWave L R 0).u)..x, (centeredWave L R (r / t₀)).ρ) / t₀ with hN
  have hWN : ∀ x, centeredWave L R (x / t₀) = massWave L R (N x) := fun x =>
    wave_eq ht0 w1 cρ' (fun η => hmK.trans_le (w2 η).1) (fun η => (w2 η).2.1) cρ x
  have hymeas : Measurable (y t₀) := H.y_mono.measurable
  have hdm' : Measurable (d t₀) := hdm.comp measurable_prodMk_left
  have P3 : (∫⁻ x, ENNReal.ofReal (stateDist (centeredWave L R (x / t₀)) (F.state t₀ (y t₀ x)) ^ 2)) ≤
      ENNReal.ofReal (C₁ * (h + 1)) := by
    calc (∫⁻ x, ENNReal.ofReal (stateDist (centeredWave L R (x / t₀)) (F.state t₀ (y t₀ x)) ^ 2))
        ≤ ∫⁻ x, (ENNReal.ofReal 2 * ENNReal.ofReal (stateDist (massWave L R (N x)) (massWave L R (y t₀ x / t₀)) ^ 2)
            + ENNReal.ofReal 2 * ENNReal.ofReal (d t₀ (y t₀ x) ^ 2)) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := stateDist_triangle (centeredWave L R (x / t₀)) (massWave L R (y t₀ x / t₀)) (F.state t₀ (y t₀ x))
          have h2 := hd (y t₀ x)
          rw [stateDist_comm] at h2
          rw [hWN x] at h1 ⊢
          have h3 := stateDist_nonneg (massWave L R (N x)) (F.state t₀ (y t₀ x))
          have h4 := h1.trans (add_le_add le_rfl h2)
          calc _ ≤ (stateDist (massWave L R (N x)) (massWave L R (y t₀ x / t₀)) + d t₀ (y t₀ x)) ^ 2 := by gcongr
            _ ≤ _ := by
              nlinarith [sq_nonneg (stateDist (massWave L R (N x)) (massWave L R (y t₀ x / t₀)) - d t₀ (y t₀ x))]
      _ = ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (stateDist (massWave L R (N x)) (massWave L R (y t₀ x / t₀)) ^ 2))
            + ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (d t₀ (y t₀ x) ^ 2)) := by
          have hq : Measurable (fun x => ENNReal.ofReal 2 * ENNReal.ofReal (d t₀ (y t₀ x) ^ 2)) :=
            ((hdm'.comp hymeas).pow_const 2).ennreal_ofReal.const_mul _
          rw [lintegral_add_right _ hq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (2 * A * K₀ ^ 2 * (C + A) ^ 2 * (h + 1))
            + ENNReal.ofReal 2 * ENNReal.ofReal (2 / r₀ * K + 16 * C * K ^ 2 / r₀ ^ 2 * h) := by
          gcongr
      _ ≤ ENNReal.ofReal (C₁ * (h + 1)) := by
          have q1 : 0 ≤ 2 / r₀ * K := by positivity
          have q2 : 0 ≤ 16 * C * K ^ 2 / r₀ ^ 2 := by positivity
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hC₁]
          nlinarith [mul_nonneg q1 h0]
  -- the change of the reference at each point
  have P4 : ∀ x, (∫⁻ v, ENNReal.ofReal (relDensity (f t₀ (x, v)) ((F.state t₀ (y t₀ x)).gas v))) ≤
      ENNReal.ofReal C * E x + ENNReal.ofReal C *
        ENNReal.ofReal (stateDist (centeredWave L R (x / t₀)) (F.state t₀ (y t₀ x)) ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_mul hC0.le, hE]
    exact (hchange _ _ _ (hbox1 x) (hbox2 (y t₀ x)) (hfx x) fun v => hf.nonneg t₀ htI _).1
  calc weightedEnt F y f t₀
      ≤ ∫⁻ z : Phase, ENNReal.ofReal c.B * ENNReal.ofReal (relDensity (f t₀ z) (refGas F y t₀ z)) := by
        refine lintegral_mono fun z => ?_
        obtain ⟨t3, t4⟩ := hF.box_θ t₀ htI (y t₀ z.1)
        rw [ENNReal.ofReal_mul (hcm.le.trans t3)]
        gcongr
    _ = ENNReal.ofReal c.B * ∫⁻ z : Phase, ENNReal.ofReal (relDensity (f t₀ z) (refGas F y t₀ z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c.B * ∫⁻ x, ∫⁻ v, ENNReal.ofReal (relDensity (f t₀ (x, v)) (refGas F y t₀ (x, v))) := by
        gcongr
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_le _
    _ ≤ ENNReal.ofReal c.B * ∫⁻ x, (ENNReal.ofReal C * E x + ENNReal.ofReal C *
          ENNReal.ofReal (stateDist (centeredWave L R (x / t₀)) (F.state t₀ (y t₀ x)) ^ 2)) := by
        gcongr with x
        exact P4 x
    _ = ENNReal.ofReal c.B * (ENNReal.ofReal C * (∫⁻ x, E x) + ENNReal.ofReal C *
          ∫⁻ x, ENNReal.ofReal (stateDist (centeredWave L R (x / t₀)) (F.state t₀ (y t₀ x)) ^ 2)) := by
        rw [lintegral_add_left (hEm.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal c.B * (ENNReal.ofReal C * ENNReal.ofReal h + ENNReal.ofReal C * ENNReal.ofReal (C₁ * (h + 1))) := by
        gcongr
    _ = ENNReal.ofReal (c.B * (C * h + C * (C₁ * (h + 1)))) := by
        rw [← ENNReal.ofReal_mul hC0.le, ← ENNReal.ofReal_mul hC0.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hcB.le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ c.B * C := by positivity
        nlinarith

end GasFollowsEuler
