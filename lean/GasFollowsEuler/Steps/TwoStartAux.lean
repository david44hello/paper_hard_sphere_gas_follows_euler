-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.CenteredWave

public import GasFollowsEuler.Steps.ChangeRef

import Mathlib.MeasureTheory.Function.JacobianOneDim

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import BoltzmannRelaxation.Proofs.PartB_L1

@[expose] public section

/-!
# The two mass coordinates at an initial time `t₀ ≥ 0`

The lemmas of Start.lean and StartAux.lean without the condition `t₀ ≥ h + 1`, and for a density `ρR` of the wave that may jump.
-/

namespace GasFollowsEuler.AgeStart

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma stateDist_nonneg (S S' : State) : 0 ≤ stateDist S S' := by unfold stateDist; positivity

lemma stateDist_comm (S S' : State) : stateDist S S' = stateDist S' S := by
  unfold stateDist; rw [abs_sub_comm S.ρ, abs_sub_comm S.u, abs_sub_comm S.θ]

lemma stateDist_triangle (S S' S'' : State) : stateDist S S'' ≤ stateDist S S' + stateDist S' S'' := by
  unfold stateDist
  linarith [abs_sub_le S.ρ S'.ρ S''.ρ, abs_sub_le S.u S'.u S''.u, abs_sub_le S.θ S'.θ S''.θ]

lemma stateDist_self (S : State) : stateDist S S = 0 := by simp [stateDist]

lemma stateDist_box {m B : ℝ} (hm : 0 < m) {S S' : State} (h : S.InBox m B) (h' : S'.InBox m B) : stateDist S S' ≤ 4 * B := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h
  obtain ⟨b1, b2, b3, b4, b5⟩ := h'
  have e1 : |S.ρ - S'.ρ| ≤ B := by rw [abs_le]; constructor <;> linarith
  have e2 : |S.u - S'.u| ≤ 2 * B := by
    rw [abs_le] at a3 b3 ⊢; constructor <;> linarith [a3.1, a3.2, b3.1, b3.2]
  have e3 : |S.θ - S'.θ| ≤ B := by rw [abs_le]; constructor <;> linarith
  unfold stateDist; linarith

lemma inBox_mono_two {m B m' B' : ℝ} (hm : m' ≤ m) (hB : B ≤ B') {S : State} (h : S.InBox m B) : S.InBox m' B' :=
  ⟨hm.trans h.1, h.2.1.trans hB, h.2.2.1.trans hB, hm.trans h.2.2.2.1, h.2.2.2.2.trans hB⟩

lemma integral_gas {S : State} (hθ : 0 < S.θ) : ∫ v, S.gas v = S.ρ := integral_maxwellian hθ _

lemma integrable_gas {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) : Integrable S.gas := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_gas hθ]
  exact hρ.ne'

lemma gas_meas {S : ℝ → State} (h1 : Measurable fun x => (S x).ρ) (h2 : Measurable fun x => (S x).u)
    (h3 : Measurable fun x => (S x).θ) : Measurable (fun z : Phase => (S z.1).gas z.2) := by
  unfold State.gas maxwellian
  have h1' : Measurable (fun z : Phase => (S z.1).ρ) := h1.comp measurable_fst
  have h2' : Measurable (fun z : Phase => (S z.1).u) := h2.comp measurable_fst
  have h3' : Measurable (fun z : Phase => (S z.1).θ) := h3.comp measurable_fst
  have h4 : Measurable (fun z : Phase => ‖z.2 - (S z.1).u • e1‖) :=
    (measurable_snd.sub (h2'.smul_const e1)).norm
  fun_prop

/-- A bound for the density: `s |ρ - ρ_M| ≤ ∫ h[g | M] dv + C s²`. -/
lemma young_dens {C : ℝ} (hC : 1 ≤ C) {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) {g : Vec3 → ℝ} (hg : Measurable g)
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

lemma continuous_of_lip {g : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (h : ∀ x x', |g x - g x'| ≤ K * |x - x'|) :
    Continuous g := by
  refine (LipschitzWith.of_dist_le_mul (K := K.toNNReal) fun x x' => ?_).continuous
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hK]
  exact h x x'

lemma continuous_states {W : ℝ → State} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x x', stateDist (W x) (W x') ≤ K * |x - x'|) :
    Continuous (fun x => (W x).ρ) ∧ Continuous (fun x => (W x).u) ∧ Continuous (fun x => (W x).θ) := by
  refine ⟨continuous_of_lip hK fun x x' => le_trans ?_ (h x x'), continuous_of_lip hK fun x x' => le_trans ?_ (h x x'),
    continuous_of_lip hK fun x x' => le_trans ?_ (h x x')⟩
  · unfold stateDist; linarith [abs_nonneg ((W x).u - (W x').u), abs_nonneg ((W x).θ - (W x').θ)]
  · unfold stateDist; linarith [abs_nonneg ((W x).ρ - (W x').ρ), abs_nonneg ((W x).θ - (W x').θ)]
  · unfold stateDist; linarith [abs_nonneg ((W x).ρ - (W x').ρ), abs_nonneg ((W x).u - (W x').u)]

/-- With the mass coordinate `z(x) = ∫_{x₀}^x ρ^R(x' / t₀) dx'` the state of the wave at `x` is the one at `η = z / t₀`. -/
lemma wave_eq {L R : State} {t₀ M : ℝ} (ht : 0 < t₀) (hc : ∀ η, centeredWave L R (fanMap L R η) = massWave L R η)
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

/-- The data on the line. -/
structure AgeDat (C r₀ h x₀ : ℝ) (ρ ρR : ℝ → ℝ) (E : ℝ → ℝ≥0∞) (y : ℝ → ℝ) : Prop where
  C1 : 1 ≤ C
  r0 : 0 < r₀
  r1 : r₀ ≤ 1
  h0 : 0 ≤ h
  ρm : Measurable ρ
  ρ0 : ∀ x, 0 ≤ ρ x
  mR : Measurable ρR
  iR : ∀ a b, IntervalIntegrable ρR volume a b
  Rge : ∀ x, r₀ ≤ ρR x
  Em : Measurable E
  Eint : (∫⁻ x, E x) ≤ ENNReal.ofReal h
  young : ∀ x, ∀ s ∈ Icc (0 : ℝ) C⁻¹, ENNReal.ofReal (s * |ρ x - ρR x|) ≤ E x + ENNReal.ofReal (C * s ^ 2)
  y0 : y x₀ = 0
  ysp : ∀ x x', y x' - y x = ∫ r in x..x', ρ r

namespace AgeDat

variable {C r₀ h x₀ : ℝ} {ρ ρR : ℝ → ℝ} {E : ℝ → ℝ≥0∞} {y : ℝ → ℝ}

lemma lint_le (H : AgeDat C r₀ h x₀ ρ ρR E y) (a b : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) C⁻¹) :
    (∫⁻ x in uIoc a b, ENNReal.ofReal (s * |ρ x - ρR x|)) ≤ ENNReal.ofReal (h + C * s ^ 2 * |b - a|) := by
  have hC := H.C1
  have h0 := H.h0
  calc (∫⁻ x in uIoc a b, ENNReal.ofReal (s * |ρ x - ρR x|))
      ≤ ∫⁻ x in uIoc a b, (E x + ENNReal.ofReal (C * s ^ 2)) := lintegral_mono fun x => H.young x s hs
    _ = (∫⁻ x in uIoc a b, E x) + ENNReal.ofReal (C * s ^ 2) * volume (uIoc a b) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal h + ENNReal.ofReal (C * s ^ 2) * ENNReal.ofReal |b - a| := by
        refine add_le_add ((setLIntegral_le_lintegral _ _).trans H.Eint) ?_
        rw [uIoc, Real.volume_Ioc, max_sub_min_eq_abs]
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add h0 (by positivity)]

lemma intervalIntegrable_sub (H : AgeDat C r₀ h x₀ ρ ρR E y) (a b : ℝ) :
    IntervalIntegrable (fun x => ρ x - ρR x) volume a b := by
  have hC : 0 < C := by linarith [H.C1]
  have hs : C⁻¹ ∈ Icc (0 : ℝ) C⁻¹ := ⟨by positivity, le_rfl⟩
  have hm : Measurable (fun x => ρ x - ρR x) := H.ρm.sub H.mR
  rw [intervalIntegrable_iff]
  have h1 : IntegrableOn (fun x => C⁻¹ * (ρ x - ρR x)) (uIoc a b) volume := by
    refine ⟨(hm.const_mul _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := h + C * C⁻¹ ^ 2 * |b - a|))
    refine le_trans (le_of_eq ?_) (H.lint_le a b hs)
    refine lintegral_congr fun x => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < C⁻¹)]
  have h2 := h1.const_mul C
  refine h2.congr (Eventually.of_forall fun x => ?_)
  simp only
  field_simp

lemma intervalIntegrable_ρ (H : AgeDat C r₀ h x₀ ρ ρR E y) (a b : ℝ) : IntervalIntegrable ρ volume a b := by
  have := (H.intervalIntegrable_sub a b).add (H.iR a b)
  refine this.congr (fun x _ => ?_)
  simp

lemma abs_int_le (H : AgeDat C r₀ h x₀ ρ ρR E y) (a b : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) C⁻¹) :
    s * |∫ x in a..b, (ρ x - ρR x)| ≤ h + C * s ^ 2 * |b - a| := by
  have hC : 0 < C := by linarith [H.C1]
  have h0 := H.h0
  have hs0 := hs.1
  have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (f := fun x => ρ x - ρR x) (a := a) (b := b) (μ := volume)
  have h2 := intervalIntegrable_iff.mp (H.intervalIntegrable_sub a b)
  simp only [Real.norm_eq_abs] at h1
  have h3 : s * (∫ x in uIoc a b, |ρ x - ρR x|) = ∫ x in uIoc a b, s * |ρ x - ρR x| := by
    rw [integral_const_mul]
  have h4 : ENNReal.ofReal (∫ x in uIoc a b, s * |ρ x - ρR x|) ≤ ENNReal.ofReal (h + C * s ^ 2 * |b - a|) := by
    rw [ofReal_integral_eq_lintegral_ofReal (h2.abs.const_mul s) (Eventually.of_forall fun x => by positivity)]
    exact H.lint_le a b hs
  calc s * |∫ x in a..b, (ρ x - ρR x)| ≤ s * (∫ x in uIoc a b, |ρ x - ρR x|) := by gcongr
    _ = ∫ x in uIoc a b, s * |ρ x - ρR x| := h3
    _ ≤ _ := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h4

lemma y_mono (H : AgeDat C r₀ h x₀ ρ ρR E y) : Monotone y := by
  intro a b hab
  have h1 := H.ysp a b
  have h2 : 0 ≤ ∫ r in a..b, ρ r := intervalIntegral.integral_nonneg hab fun x _ => H.ρ0 x
  linarith

lemma y_eq (H : AgeDat C r₀ h x₀ ρ ρR E y) (x : ℝ) :
    y x = (∫ r in x₀..x, ρR r) + ∫ r in x₀..x, (ρ r - ρR r) := by
  have h1 := H.ysp x₀ x
  rw [H.y0, sub_zero] at h1
  rw [h1, intervalIntegral.integral_sub (H.intervalIntegrable_ρ _ _) (H.iR _ _)]
  ring

lemma R_ge (H : AgeDat C r₀ h x₀ ρ ρR E y) {a b : ℝ} (hab : a ≤ b) : r₀ * (b - a) ≤ ∫ r in a..b, ρR r := by
  have h1 := intervalIntegral.integral_mono_on hab (intervalIntegrable_const (c := r₀) (μ := volume))
    (H.iR a b) (fun x _ => H.Rge x)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h1
  linarith

/-- Substitution of the mass coordinate of the gas, for functions that are not negative. -/
lemma subst_y (H : AgeDat C r₀ h x₀ ρ ρR E y) (φ : ℝ → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal (ρ x) * φ (y x)) ≤ ∫⁻ y', φ y' := by
  have hloc : LocallyIntegrable ρ volume := by
    rw [locallyIntegrable_iff]
    intro k hk
    obtain ⟨a, b, hab⟩ : ∃ a b, k ⊆ Icc a b := by
      obtain ⟨a, ha⟩ := hk.bddBelow
      obtain ⟨b, hb⟩ := hk.bddAbove
      exact ⟨a, b, fun x hx => ⟨ha hx, hb hx⟩⟩
    refine IntegrableOn.mono_set ?_ (hab.trans Icc_subset_uIcc)
    rw [← intervalIntegrable_iff']
    exact H.intervalIntegrable_ρ a b
  have hae : ∀ᵐ x, HasDerivAt y (ρ x) x := by
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx
    refine (hx x₀).congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)
    have := H.ysp x₀ x'
    rw [H.y0, sub_zero] at this
    exact this
  obtain ⟨s, hs, hsm, hsae⟩ : ∃ s : Set ℝ, (∀ x ∈ s, HasDerivAt y (ρ x) x) ∧ MeasurableSet s ∧ volume sᶜ = 0 := by
    obtain ⟨t, ht, htm, ht0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
    refine ⟨tᶜ, fun x hx => ?_, htm.compl, by rwa [compl_compl]⟩
    by_contra hcon
    exact hx (ht hcon)
  have h1 := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hsm (fun x hx => (hs x hx).hasDerivWithinAt)
    (H.y_mono.monotoneOn s) φ
  have h2 : (∫⁻ x, ENNReal.ofReal (ρ x) * φ (y x)) = ∫⁻ x in s, ENNReal.ofReal (ρ x) * φ (y x) := by
    rw [Measure.restrict_eq_self_of_ae_mem]
    exact ae_iff.mpr (by simpa [compl_def] using hsae)
  rw [h2, ← h1]
  exact setLIntegral_le_lintegral _ _

/-- The part of the distance that comes from the reference, also where the density of the datum is small. -/
lemma ref_part (H : AgeDat C r₀ h x₀ ρ ρR E y) {K Ki : ℝ} (hK : 1 ≤ K) (hKi : 0 ≤ Ki) {D : ℝ → ℝ}
    (hD0 : ∀ y', 0 ≤ D y') (hDK : ∀ y', D y' ≤ K) (hDi : (∫⁻ y', ENNReal.ofReal (D y' ^ 2)) ≤ ENNReal.ofReal Ki) :
    (∫⁻ x, ENNReal.ofReal (D (y x) ^ 2)) ≤ ENNReal.ofReal (2 / r₀ * Ki + 16 * C * K ^ 2 / r₀ ^ 2 * h) := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have h0 := H.h0
  have hr := H.r0
  have hr1 := H.r1
  have hK0 : 0 < K := by linarith
  have hpt : ∀ x, ENNReal.ofReal (D (y x) ^ 2) ≤ ENNReal.ofReal (2 / r₀) * (ENNReal.ofReal (ρ x) * ENNReal.ofReal (D (y x) ^ 2))
      + ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2) * E x := by
    intro x
    have hd0 := hD0 (y x)
    have hdK := hDK (y x)
    set d := D (y x)
    rcases le_total (r₀ / 2) (ρ x) with hx | hx
    · refine le_add_right ?_
      rw [← ENNReal.ofReal_mul (H.ρ0 x), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 ≤ 2 / r₀ * ρ x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hr]; linarith
      calc d ^ 2 = 1 * d ^ 2 := by ring
        _ ≤ (2 / r₀ * ρ x) * d ^ 2 := by gcongr
        _ = _ := by ring
    · refine le_add_left ?_
      have hs : r₀ / (4 * C) ∈ Icc (0 : ℝ) C⁻¹ := by
        refine ⟨by positivity, ?_⟩
        rw [div_le_iff₀ (by positivity)]
        field_simp
        linarith
      have h1 := H.young x _ hs
      have h2 : r₀ / 2 ≤ |ρ x - ρR x| := by
        rw [abs_sub_comm]
        refine le_trans ?_ (le_abs_self _)
        linarith [H.Rge x]
      have h3 : ENNReal.ofReal (r₀ ^ 2 / (16 * C)) + ENNReal.ofReal (C * (r₀ / (4 * C)) ^ 2) ≤
          E x + ENNReal.ofReal (C * (r₀ / (4 * C)) ^ 2) := by
        refine le_trans ?_ h1
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc r₀ ^ 2 / (16 * C) + C * (r₀ / (4 * C)) ^ 2 = r₀ / (4 * C) * (r₀ / 2) := by field_simp; ring
          _ ≤ _ := by gcongr
      have h4 : ENNReal.ofReal (r₀ ^ 2 / (16 * C)) ≤ E x := (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h3
      calc ENNReal.ofReal (d ^ 2) ≤ ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2 * (r₀ ^ 2 / (16 * C))) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have : 16 * C * K ^ 2 / r₀ ^ 2 * (r₀ ^ 2 / (16 * C)) = K ^ 2 := by field_simp
            rw [this]; gcongr
        _ = ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2) * ENNReal.ofReal (r₀ ^ 2 / (16 * C)) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ _ := by gcongr
  calc (∫⁻ x, ENNReal.ofReal (D (y x) ^ 2))
      ≤ ∫⁻ x, (ENNReal.ofReal (2 / r₀) * (ENNReal.ofReal (ρ x) * ENNReal.ofReal (D (y x) ^ 2))
          + ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2) * E x) := lintegral_mono hpt
    _ = ENNReal.ofReal (2 / r₀) * (∫⁻ x, ENNReal.ofReal (ρ x) * ENNReal.ofReal (D (y x) ^ 2))
          + ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2) * ∫⁻ x, E x := by
        rw [lintegral_add_right _ (H.Em.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 / r₀) * ENNReal.ofReal Ki + ENNReal.ofReal (16 * C * K ^ 2 / r₀ ^ 2) * ENNReal.ofReal h := by
        gcongr
        · exact (H.subst_y (fun y' => ENNReal.ofReal (D y' ^ 2))).trans hDi
        · exact H.Eint
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]

lemma abs_fixed (H : AgeDat C r₀ h x₀ ρ ρR E y) (x : ℝ) :
    |∫ r in x₀..x, (ρ r - ρR r)| ≤ 2 * C / r₀ * h + r₀ / 2 * |x - x₀| := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have hr := H.r0
  have hr1 := H.r1
  have hs : r₀ / (2 * C) ∈ Icc (0 : ℝ) C⁻¹ := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    field_simp
    linarith
  have h1 := H.abs_int_le x₀ x hs
  set I := ∫ r in x₀..x, (ρ r - ρR r)
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * C / r₀)
  have e1 : 2 * C / r₀ * (r₀ / (2 * C) * |I|) = |I| := by field_simp
  have e2 : 2 * C / r₀ * (h + C * (r₀ / (2 * C)) ^ 2 * |x - x₀|) = 2 * C / r₀ * h + r₀ / 2 * |x - x₀| := by
    field_simp
  rwa [e1, e2] at h2

/-- For `|x - x₀| ≥ A (h + 1)` both coordinates are at least `K (h + 1)` on the right side, and at most `-K (h + 1)` on the left side. -/
lemma far (H : AgeDat C r₀ h x₀ ρ ρR E y) {K A : ℝ} (hK : 0 < K) (hA : A = 2 / r₀ * (K + 2 * C / r₀)) (x : ℝ) :
    (x₀ + A * (h + 1) ≤ x → K * (h + 1) ≤ (∫ r in x₀..x, ρR r) ∧ K * (h + 1) ≤ y x) ∧
      (x ≤ x₀ - A * (h + 1) → (∫ r in x₀..x, ρR r) ≤ -(K * (h + 1)) ∧ y x ≤ -(K * (h + 1))) := by
  have hC1 := H.C1
  have hC : 0 < C := by linarith
  have h0 := H.h0
  have hr := H.r0
  have hp : 0 ≤ 2 * C / r₀ := by positivity
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hAt : 0 ≤ A * (h + 1) := by positivity
  have e : r₀ * A = 2 * K + 2 * (2 * C / r₀) := by rw [hA]; field_simp
  have h3 : r₀ * (A * (h + 1)) = (2 * K + 2 * (2 * C / r₀)) * (h + 1) := by rw [← e]; ring
  have q1 : 0 ≤ K * (h + 1) := by positivity
  have q2 : 2 * C / r₀ * h ≤ 2 * C / r₀ * (h + 1) := by gcongr; linarith
  have q3 : 0 ≤ 2 * C / r₀ * (h + 1) := by positivity
  have h2 := H.abs_fixed x
  constructor
  · intro hx
    have h1 := H.R_ge (by linarith : x₀ ≤ x)
    have h4 : r₀ * (A * (h + 1)) ≤ r₀ * (x - x₀) := by gcongr; linarith
    rw [abs_of_nonneg (by linarith : 0 ≤ x - x₀)] at h2
    have h5 := (abs_le.mp h2).1
    refine ⟨by nlinarith, ?_⟩
    rw [H.y_eq]; nlinarith
  · intro hx
    have h1 := H.R_ge (by linarith : x ≤ x₀)
    have h4 : r₀ * (A * (h + 1)) ≤ r₀ * (x₀ - x) := by gcongr; linarith
    rw [abs_of_nonpos (by linarith : x - x₀ ≤ 0)] at h2
    have h5 := (abs_le.mp h2).2
    refine ⟨by rw [intervalIntegral.integral_symm]; nlinarith, ?_⟩
    rw [H.y_eq, intervalIntegral.integral_symm]; nlinarith

end AgeDat

end GasFollowsEuler.AgeStart
