-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.MeansAux

public import GasFollowsEuler.Steps.Hellinger

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-!
# Auxiliary lemmas for Proposition 4.5: functions of the velocity, and two facts on sequences
-/

namespace GasFollowsEuler.MeansAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Elementary inequalities -/

lemma sqrt_sub_sq_le_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (Real.sqrt a - Real.sqrt b) ^ 2 ≤ a + b := by
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
    mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

/-- The density of the relative entropy bounds the distance of the square roots. -/
lemma sqrt_sub_sq_le_relDensity {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ relDensity a b := by
  unfold relDensity
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0]; simp [Real.sq_sqrt hb.le]
  · set s := Real.sqrt a
    set t := Real.sqrt b
    have hs : 0 < s := Real.sqrt_pos.mpr h0
    have ht : 0 < t := Real.sqrt_pos.mpr hb
    have ea : a = s ^ 2 := (Real.sq_sqrt ha).symm
    have eb : b = t ^ 2 := (Real.sq_sqrt hb.le).symm
    have hl : Real.log (a / b) = -(2 * Real.log (t / s)) := by
      rw [ea, eb, ← div_pow, Real.log_pow, Real.log_div hs.ne' ht.ne', Real.log_div ht.ne' hs.ne']
      push_cast; ring
    have h1 : Real.log (t / s) ≤ t / s - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : s ^ 2 * Real.log (t / s) ≤ s ^ 2 * (t / s - 1) := by gcongr
    have h3 : s ^ 2 * (t / s - 1) = s * t - s ^ 2 := by field_simp
    rw [hl, ea, eb]
    nlinarith

/-- Young's inequality for the entropy production. -/
lemma abs_sub_le_dissip {y z η : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) (hη : 0 < η) :
    ENNReal.ofReal |z - y| ≤ ENNReal.ofReal η * ENNReal.ofReal (y + z) + ENNReal.ofReal (1 / η) * dissipTerm y z := by
  unfold dissipTerm
  split_ifs with h1 h2
  · simp [h1.1, h1.2]
  · rw [ENNReal.mul_top (by simpa using hη)]
    simp
  · push Not at h2
    obtain ⟨hy', hz'⟩ := h2
    have hD := two_mul_sub_sq_le_entropy_prod hy' hz'
    set D := (y - z) * Real.log (y / z)
    have hD0 : 0 ≤ D := by
      by_contra hneg
      push Not at hneg
      nlinarith [sq_nonneg (y - z), mul_neg_of_pos_of_neg (add_pos hy' hz') hneg]
    rw [← ENNReal.ofReal_mul hη.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h3 : η * (y + z) * (1 / η * D) = (y + z) * D := by field_simp
    nlinarith [sq_nonneg (η * (y + z) - 1 / η * D)]

/-! ### Bounds for functions with a bound for the norm -/

lemma velAdm_ae {p W : ℝ} (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) : ∀ᵐ v, g v ≤ W * ang v ^ (-p) := by
  filter_upwards [ae_le_essSup (μ := (volume : Measure Vec3))
    (f := fun v : Vec3 => ENNReal.ofReal (ang v ^ p * |g v|))] with v hv
  have h1 : ang v ^ p * |g v| ≤ W := (ENNReal.ofReal_le_ofReal_iff hW).mp (hv.trans hg.bound)
  rw [abs_of_nonneg (hg.nonneg v)] at h1
  have h2 : 0 < ang v ^ p := Real.rpow_pos_of_pos (ang_pos v) _
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ h2]
  linarith

lemma velAdm_of_ae {p W : ℝ} {g : Vec3 → ℝ} (hm : Measurable g) (h0 : ∀ v, 0 ≤ g v)
    (h : ∀ᵐ v, ang v ^ p * g v ≤ W) : VelAdm p W g := by
  refine ⟨hm, h0, essSup_le_of_ae_le _ ?_⟩
  filter_upwards [h] with v hv
  rw [abs_of_nonneg (h0 v)]
  exact ENNReal.ofReal_le_ofReal hv

lemma ang_sq_mul_le {p W : ℝ} {g : Vec3 → ℝ} {v : Vec3} (h : g v ≤ W * ang v ^ (-p)) :
    ang v ^ 2 * g v ≤ W * ang v ^ (-(p - 2)) := by
  have h2 : ang v ^ (-(p - 2)) = ang v ^ 2 * ang v ^ (-p) := by
    rw [show -(p - 2) = 2 + -p by ring, Real.rpow_add (ang_pos v)]
    norm_num
  rw [h2]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg (ang v))
  linarith

lemma integrable_ang_sq_mul {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    Integrable (fun v => ang v ^ 2 * g v) ∧
      (∫ v, ang v ^ 2 * g v) ≤ W * ∫ v : Vec3, ang v ^ (-(p - 2)) := by
  have hi : Integrable (fun v : Vec3 => W * ang v ^ (-(p - 2))) := (integrable_ang_rpow_neg (by linarith)).const_mul W
  have hma : Measurable (ang : Vec3 → ℝ) := by unfold ang angR; fun_prop
  have hi2 : Integrable (fun v => ang v ^ 2 * g v) := by
    refine hi.mono' ((hma.pow_const 2).mul hg.meas).aestronglyMeasurable ?_
    filter_upwards [velAdm_ae hW hg] with v hv
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg.nonneg v))]
    exact ang_sq_mul_le hv
  refine ⟨hi2, ?_⟩
  rw [← integral_const_mul]
  refine integral_mono_ae hi2 hi ?_
  filter_upwards [velAdm_ae hW hg] with v hv using ang_sq_mul_le hv

/-- The parameters of a function with a bound for its norm. -/
lemma adm_par {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) : ∃ C ≥ (1 : ℝ), ∀ g : Vec3 → ℝ, VelAdm p W g → Adm C (par g) := by
  have hW0 : 0 ≤ W := by linarith
  set J : ℝ := W * ∫ v : Vec3, ang v ^ (-(p - 2))
  set V : ℝ := (volume (Metric.ball (0 : Vec3) 1)).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hJ : 0 ≤ J := mul_nonneg hW0 (integral_nonneg fun v => Real.rpow_nonneg (ang_pos v).le _)
  refine ⟨1 + J + 41 * W * V, by nlinarith [mul_nonneg hW0 hV], fun g hg => ?_⟩
  have hJC : J ≤ 1 + J + 41 * W * V := by nlinarith [mul_nonneg hW0 hV]
  obtain ⟨hi2, hJ2⟩ := integrable_ang_sq_mul hp hW0 hg
  have hma : Measurable (ang : Vec3 → ℝ) := by unfold ang angR; fun_prop
  have h1 : ∀ v : Vec3, g v ≤ ang v ^ 2 * g v := fun v => by
    have := one_le_ang v
    have h3 : 1 ≤ ang v ^ 2 := by nlinarith
    nlinarith [hg.nonneg v]
  have hi0 : Integrable g := hi2.mono' hg.meas.aestronglyMeasurable
    (Eventually.of_forall fun v => by rw [Real.norm_of_nonneg (hg.nonneg v)]; exact h1 v)
  have hn1 : ∀ v : Vec3, ‖v‖ * g v ≤ ang v ^ 2 * g v := fun v => by
    have := ang_sq v
    have h3 : ‖v‖ ≤ ang v ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
    exact mul_le_mul_of_nonneg_right h3 (hg.nonneg v)
  have hn2 : ∀ v : Vec3, ‖v‖ ^ 2 * g v ≤ ang v ^ 2 * g v := fun v => by
    have := ang_sq v
    exact mul_le_mul_of_nonneg_right (by linarith) (hg.nonneg v)
  have hiv : Integrable (fun v => g v • v) := hi2.mono' (hg.meas.smul measurable_id).aestronglyMeasurable
    (Eventually.of_forall fun v => by
      rw [norm_smul, Real.norm_of_nonneg (hg.nonneg v), mul_comm]; exact hn1 v)
  have hiv2 : Integrable (fun v => ‖v‖ ^ 2 * g v) := hi2.mono'
    ((measurable_norm.pow_const 2).mul hg.meas).aestronglyMeasurable
    (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg.nonneg v))]; exact hn2 v)
  set ρ := dens g with hρdef
  set U := meanV g with hUdef
  set θ := tempV g with hθdef
  have hρ0 : 0 ≤ ρ := integral_nonneg hg.nonneg
  have hρJ : ρ ≤ J := (integral_mono hi0 hi2 h1).trans hJ2
  have hθ0 : 0 ≤ θ := mul_nonneg (inv_nonneg.mpr (by positivity))
    (integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hg.nonneg v))
  have hρU : ρ • U = if ρ = 0 then 0 else ∫ v, g v • v := by
    split_ifs with h
    · rw [h, zero_smul]
    · rw [hUdef, meanV, smul_smul, mul_inv_cancel₀ h, one_smul]
  have hUJ : ρ * ‖U‖ ≤ J := by
    have : ρ * ‖U‖ = ‖ρ • U‖ := by rw [norm_smul, Real.norm_of_nonneg hρ0]
    rw [this, hρU]
    split_ifs with h
    · simpa using hJ
    · refine (norm_integral_le_integral_norm _).trans ((integral_mono hiv.norm hi2 fun v => ?_).trans hJ2)
      rw [norm_smul, Real.norm_of_nonneg (hg.nonneg v), mul_comm]; exact hn1 v
  have hiU : Integrable (fun v => ‖v - U‖ ^ 2 * g v) := by
    have : Integrable (fun v => 2 * (‖v‖ ^ 2 * g v) + 2 * ‖U‖ ^ 2 * g v) := (hiv2.const_mul 2).add (hi0.const_mul _)
    refine this.mono' (((measurable_id.sub_const U).norm.pow_const 2).mul hg.meas).aestronglyMeasurable
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hg.nonneg v))]
    have h2 : ‖v - U‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖U‖ ^ 2 := by
      have := norm_sub_le v U
      nlinarith [norm_nonneg (v - U), sq_nonneg (‖v‖ - ‖U‖)]
    nlinarith [hg.nonneg v]
  have hθint : 3 * (ρ * θ) = if ρ = 0 then 0 else ∫ v, ‖v - U‖ ^ 2 * g v := by
    split_ifs with h
    · rw [h]; ring
    · rw [hθdef, tempV, ← hρdef, ← hUdef]; field_simp
  have hvar : ρ ≠ 0 → (∫ v, ‖v - U‖ ^ 2 * g v) ≤ J := by
    intro h
    have hin : (∫ v, inner ℝ U (g v • v)) = ρ * ‖U‖ ^ 2 := by
      rw [integral_inner hiv U]
      have : (∫ v, g v • v) = ρ • U := by rw [hρU, ite_eq_right h]
      rw [this, inner_smul_right, real_inner_self_eq_norm_sq]
    have hiin : Integrable (fun v => inner ℝ U (g v • v)) := hiv.const_inner U
    have hexp : (∫ v, ‖v - U‖ ^ 2 * g v) = (∫ v, ‖v‖ ^ 2 * g v) - 2 * (ρ * ‖U‖ ^ 2) + ‖U‖ ^ 2 * ρ := by
      have hisub : Integrable (fun v => ‖v‖ ^ 2 * g v - 2 * inner ℝ U (g v • v)) := hiv2.sub (hiin.const_mul 2)
      rw [← hin, hρdef, dens, ← integral_const_mul, ← integral_const_mul, ← integral_sub hiv2 (hiin.const_mul 2),
        ← integral_add hisub (hi0.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      simp only
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm]
      ring
    have h2 := (integral_mono hiv2 hi2 hn2).trans hJ2
    rw [hexp]
    nlinarith [mul_nonneg hρ0 (sq_nonneg ‖U‖)]
  have hρθ : ρ * θ ≤ J := by
    have h0 : 0 ≤ ρ * θ := mul_nonneg hρ0 hθ0
    have : 3 * (ρ * θ) ≤ J := by
      rw [hθint]; split_ifs with h
      · exact hJ
      · exact hvar h
    linarith
  have hlow : ∀ r > 0, ρ ≤ W * V * r ^ 3 + 3 * (ρ * θ) / r ^ 2 := by
    intro r hr
    by_cases h : ρ = 0
    · rw [h]; positivity
    have hb : Integrable (fun v : Vec3 => (Metric.ball U r).indicator (fun _ => W) v) :=
      (integrable_indicator_iff measurableSet_ball).mpr
        (integrableOn_const (measure_ball_lt_top (μ := (volume : Measure Vec3))).ne)
    have h2 : ρ ≤ ∫ v, ((Metric.ball U r).indicator (fun _ => W) v + (1 / r ^ 2) * (‖v - U‖ ^ 2 * g v)) := by
      refine integral_mono_ae hi0 (hb.add (hiU.const_mul _)) ?_
      filter_upwards [velAdm_ae hW0 hg] with v hv
      by_cases hvb : v ∈ Metric.ball U r
      · rw [indicator_of_mem hvb]
        have h3 : g v ≤ W := by
          refine hv.trans ?_
          have : ang v ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)
          nlinarith
        have : 0 ≤ 1 / r ^ 2 * (‖v - U‖ ^ 2 * g v) :=
          mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hg.nonneg v))
        linarith
      · rw [indicator_of_notMem hvb, zero_add]
        rw [mem_ball_iff_norm, not_lt] at hvb
        have h4 : 1 ≤ ‖v - U‖ ^ 2 / r ^ 2 := by
          rw [le_div_iff₀ (by positivity), one_mul]
          gcongr
        calc g v = 1 * g v := (one_mul _).symm
          _ ≤ (‖v - U‖ ^ 2 / r ^ 2) * g v := mul_le_mul_of_nonneg_right h4 (hg.nonneg v)
          _ = _ := by ring
    rw [integral_add hb (hiU.const_mul _), integral_const_mul, integral_indicator_const _ measurableSet_ball] at h2
    rw [hθint, ite_eq_right h]
    have h5 : volume.real (Metric.ball U r) = r ^ 3 * V := by
      rw [measureReal_def, Measure.addHaar_ball volume U hr.le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      simp [V]
    rw [h5, smul_eq_mul] at h2
    calc ρ ≤ _ := h2
      _ = _ := by ring
  refine ⟨hρ0, hρJ.trans hJC, hUJ.trans hJC, hθ0, hρθ.trans hJC, ?_⟩
  change ρ ≤ (1 + J + 41 * W * V) * Real.sqrt θ ^ 3
  have hWV : 0 ≤ W * V := mul_nonneg hW0 hV
  rcases hθ0.eq_or_lt with h0 | h0
  · rw [← h0]
    simp only [Real.sqrt_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    by_contra hneg
    push Not at hneg
    set r := min 1 (ρ / (2 * (W * V + 1)))
    have hr : 0 < r := lt_min one_pos (by positivity)
    have h2 := hlow r hr
    rw [← h0, mul_zero, mul_zero, zero_div, add_zero] at h2
    have hr1 : r ≤ 1 := min_le_left _ _
    have hr2 : r * (2 * (W * V + 1)) ≤ ρ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hr3 : r ^ 3 ≤ r := by nlinarith [sq_nonneg r, mul_nonneg hr.le (sub_nonneg.mpr hr1)]
    nlinarith [mul_le_mul_of_nonneg_left hr3 hWV]
  · have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr h0
    have h2 := hlow (3 * Real.sqrt θ) (by positivity)
    have h3 : 3 * (ρ * θ) / (3 * Real.sqrt θ) ^ 2 = ρ / 3 := by
      rw [mul_pow, Real.sq_sqrt h0.le]; field_simp; try ring
    rw [h3, mul_pow] at h2
    have h4 : 0 ≤ Real.sqrt θ ^ 3 := by positivity
    nlinarith [mul_nonneg hWV h4, mul_nonneg hJ h4]

/-! ### The distance to the local Maxwellian -/

lemma ofReal_dens {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    (∫⁻ v, ENNReal.ofReal (g v)) = ENNReal.ofReal (dens g) := by
  obtain ⟨hi2, -⟩ := integrable_ang_sq_mul hp hW hg
  have hi0 : Integrable g := hi2.mono' hg.meas.aestronglyMeasurable
    (Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (hg.nonneg v)]
      have := one_le_ang v
      have h3 : 1 ≤ ang v ^ 2 := by nlinarith
      nlinarith [hg.nonneg v])
  exact (ofReal_integral_eq_lintegral_ofReal hi0 (Eventually.of_forall hg.nonneg)).symm

/-- `∫ (√g - √M_g)² dv`. -/
noncomputable def hell (g : Vec3 → ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal ((Real.sqrt (g v) - Real.sqrt (locMax g v)) ^ 2)

lemma hell_le {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) {g : Vec3 → ℝ} (hg : VelAdm p W g) :
    hell g ≤ 2 * ENNReal.ofReal (dens g) := by
  obtain ⟨C, -, hC⟩ := adm_par hp hW
  have ha := hC g hg
  have hM : (∫⁻ v, ENNReal.ofReal (locMax g v)) ≤ ENNReal.ofReal (dens g) := by
    rcases ha.ρ0.eq_or_lt with h0 | h0
    · have : ∀ v, locMax g v = 0 := fun v => by
        have h1 : dens g = 0 := h0.symm
        simp [locMax, maxwellian, h1]
      simp [this]
    · exact (lintegral_mx (z := par g) h0.le (ha.θ_pos h0)).le
  calc hell g ≤ ∫⁻ v, (ENNReal.ofReal (g v) + ENNReal.ofReal (locMax g v)) := by
        refine lintegral_mono fun v => ?_
        have hn : 0 ≤ locMax g v := mx_nonneg (z := par g) ha.ρ0 ha.θ0 v
        rw [← ENNReal.ofReal_add (hg.nonneg v) hn]
        exact ENNReal.ofReal_le_ofReal (sqrt_sub_sq_le_add (hg.nonneg v) hn)
    _ = (∫⁻ v, ENNReal.ofReal (g v)) + ∫⁻ v, ENNReal.ofReal (locMax g v) := lintegral_add_left hg.meas.ennreal_ofReal _
    _ ≤ ENNReal.ofReal (dens g) + ENNReal.ofReal (dens g) := by rw [ofReal_dens hp (by linarith) hg]; gcongr
    _ = _ := (two_mul _).symm

/-- If the entropy production tends to zero, the distance to the local Maxwellian does. -/
lemma hell_tendsto (H : CitedInputs) {p W : ℝ} (hp : 6 < p) (hW : 1 ≤ W) {g : ℕ → Vec3 → ℝ}
    (hg : ∀ n, VelAdm p W (g n)) (hD : Tendsto (fun n => entProd (g n)) atTop (𝓝 0)) :
    Tendsto (fun n => hell (g n)) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨r, hr0, hrε⟩ : ∃ r : ℝ, 0 < r ∧ 2 * ENNReal.ofReal r ≤ ε := by
    rcases eq_or_ne ε ⊤ with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    · refine ⟨ε.toReal / 2, by have := ENNReal.toReal_pos hε.ne' h; positivity, ?_⟩
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_toReal h]
  obtain ⟨C, hC, hbound⟩ := hellinger_le_entProd H hp hW hr0
  have hlim : Tendsto (fun n => ENNReal.ofReal C * entProd (g n)) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hD (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [hlim.eventually (ge_mem_nhds hε)] with n hn
  rcases le_total r (dens (g n)) with h | h
  · refine le_trans ?_ ((hbound (g n) (hg n) h).trans hn)
    refine lintegral_mono fun v => ENNReal.ofReal_le_ofReal ?_
    nlinarith [one_le_ang v, sq_nonneg (Real.sqrt (g n v) - Real.sqrt (locMax (g n) v))]
  · refine (hell_le hp hW (hg n)).trans (le_trans ?_ hrε)
    gcongr

/-! ### Two facts on sequences and sets -/

/-- Functions whose integrals over each set of an exhaustion tend to zero converge almost everywhere along a subsequence. -/
lemma exists_subseq_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {B : ℕ → Set Ω} (hB : Monotone B)
    (hBm : ∀ k, MeasurableSet (B k)) (hU : ∀ z, ∃ k, z ∈ B k) {F : ℕ → Ω → ℝ≥0∞} (hF : ∀ n, AEMeasurable (F n) μ)
    (h : ∀ k, Tendsto (fun n => ∫⁻ z in B k, F n z ∂μ) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z ∂μ, Tendsto (fun n => F (φ n) z) atTop (𝓝 0) := by
  have hpos : ∀ k : ℕ, (0 : ℝ≥0∞) < (1 / 2) ^ k := fun k => ENNReal.pow_pos (by simp) k
  obtain ⟨φ, hφ, hφk⟩ := extraction_forall_of_eventually (P := fun k n => ∫⁻ z in B k, F n z ∂μ ≤ (1 / 2) ^ k)
    (fun k => (h k).eventually (ge_mem_nhds (hpos k)))
  refine ⟨φ, hφ, ?_⟩
  have hK : ∀ K : ℕ, ∀ᵐ z ∂μ, z ∈ B K → Tendsto (fun n => F (φ n) z) atTop (𝓝 0) := by
    intro K
    rw [← ae_restrict_iff' (hBm K)]
    have hsum : ∫⁻ z in B K, ∑' k, F (φ (k + K)) z ∂μ ≠ ⊤ := by
      rw [lintegral_tsum fun k => (hF _).restrict]
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun k =>
        (lintegral_mono_set (hB (Nat.le_add_left K k))).trans (hφk (k + K)))
      have h1 : ∀ k : ℕ, ((1 / 2 : ℝ≥0∞)) ^ (k + K) ≤ (1 / 2) ^ k := fun k => by
        rw [pow_add]
        exact mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le (by simp))
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
      rw [ENNReal.tsum_geometric]
      simp
    have hae := ae_lt_top' (AEMeasurable.tsum fun k => (hF (φ (k + K))).restrict) hsum
    filter_upwards [hae] with z hz
    have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
    exact (tendsto_add_atTop_iff_nat K).mp h1
  filter_upwards [ae_all_iff.mpr hK] with z hz
  obtain ⟨k, hk⟩ := hU z
  exact hz k hk

/-- A function with a finite integral over the line is small at some generic point far away. -/
lemma pick {E : ℝ → ℝ≥0∞} (hE : Measurable E) (hfin : (∫⁻ x, E x) ≠ ⊤) {T : ℝ} (hT : T ≠ 0) (x : ℝ) {P : ℝ → Prop}
    (hP : ∀ᵐ α, P α) {ε : ℝ≥0∞} (hε : 0 < ε) (k : ℝ) : ∃ α, k < α ∧ P α ∧ E (x + T * α) < ε := by
  by_contra hcon
  push Not at hcon
  have hint : (∫⁻ α, E (x + T * α)) ≠ ⊤ := by
    have h1 := (Real.map_volume_mul_left hT)
    have h2 : (∫⁻ α, E (x + T * α)) = ENNReal.ofReal |T⁻¹| * ∫⁻ y, E y := by
      calc (∫⁻ α, E (x + T * α)) = ∫⁻ y, E (x + y) ∂(Measure.map (fun α => T * α) volume) :=
            (lintegral_map (hE.comp (measurable_const_add x)) (measurable_const_mul T)).symm
        _ = ENNReal.ofReal |T⁻¹| * ∫⁻ y, E (x + y) := by
            rw [h1, lintegral_smul_measure]; rfl
        _ = _ := by rw [lintegral_add_left_eq_self]
    rw [h2]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin
  have hm : Measurable fun α => E (x + T * α) := hE.comp (by fun_prop)
  have hmk := mul_meas_ge_le_lintegral hm ε (μ := volume)
  have htop : volume {α : ℝ | ε ≤ E (x + T * α)} = ⊤ := by
    rw [← top_le_iff, ← Real.volume_Ioi (a := k)]
    refine measure_mono_ae ?_
    filter_upwards [hP] with α hα hk
    exact hcon α hk hα
  rw [htop, ENNReal.mul_top hε.ne'] at hmk
  exact hint (top_le_iff.mp hmk)

end GasFollowsEuler.MeansAux
