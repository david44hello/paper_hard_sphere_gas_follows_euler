-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlow

public import Mathlib.Analysis.Calculus.FDeriv.Measurable

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-!
# Helpers for the expanding flow as a reference: scaling, an extension to all times, integrals of powers
-/

namespace GasFollowsEuler.XRef

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-! ### Scaling -/

theorem deriv_scale_time {t₀ : ℝ} (f : ℝ → ℝ) (t : ℝ) : deriv (fun t => f (t / t₀ - 1)) t = deriv f (t / t₀ - 1) / t₀ := by
  have h1 := deriv_comp_mul_left t₀⁻¹ (fun x => f (x - 1)) t
  rw [deriv_comp_sub_const, smul_eq_mul] at h1
  have e : (fun t => f (t / t₀ - 1)) = fun t => f (t₀⁻¹ * t - 1) := by funext t; rw [div_eq_inv_mul]
  rw [e, h1, div_eq_inv_mul, div_eq_inv_mul]

theorem deriv_scale_space {t₀ : ℝ} (f : ℝ → ℝ) (y : ℝ) : deriv (fun y => f (y / t₀)) y = deriv f (y / t₀) / t₀ := by
  have h1 := deriv_comp_mul_left t₀⁻¹ f y
  rw [smul_eq_mul] at h1
  have e : (fun y => f (y / t₀)) = fun y => f (t₀⁻¹ * y) := by funext y; rw [div_eq_inv_mul]
  rw [e, h1, div_eq_inv_mul, div_eq_inv_mul]

theorem second_scale {t₀ : ℝ} (k : ℝ → ℝ → ℝ) (t y : ℝ) :
    Ref.second (fun t y => k (t / t₀ - 1) (y / t₀)) t y = Ref.second k (t / t₀ - 1) (y / t₀) / t₀ ^ 2 := by
  have e1 : (fun s => deriv (fun s' => k (s' / t₀ - 1) (y / t₀)) s) =
      fun s => (fun x => deriv (fun s' => k s' (y / t₀)) x / t₀) (s / t₀ - 1) :=
    funext fun s => deriv_scale_time (fun s' => k s' (y / t₀)) s
  have e2 : (fun s => deriv (fun y' => k (s / t₀ - 1) (y' / t₀)) y) =
      fun s => (fun x => deriv (k x) (y / t₀) / t₀) (s / t₀ - 1) :=
    funext fun s => deriv_scale_space (k (s / t₀ - 1)) y
  have e3 : (deriv fun y' => k (t / t₀ - 1) (y' / t₀)) = fun y' => (fun x => deriv (k (t / t₀ - 1)) x / t₀) (y' / t₀) :=
    funext fun y' => deriv_scale_space (k (t / t₀ - 1)) y'
  unfold Ref.second
  rw [e1, e2, e3, deriv_scale_time (fun x => deriv (fun s' => k s' (y / t₀)) x / t₀),
    deriv_scale_time (fun x => deriv (k x) (y / t₀) / t₀), deriv_scale_space (fun x => deriv (k (t / t₀ - 1)) x / t₀),
    deriv_div_const, deriv_div_const, deriv_div_const]
  simp only [abs_div, div_div]
  rw [← sq, abs_of_nonneg (sq_nonneg t₀)]
  ring

theorem lintegral_scale {t₀ : ℝ} (ht₀ : 0 < t₀) (g : ℝ → ℝ≥0∞) : (∫⁻ y, g (y / t₀)) = ENNReal.ofReal t₀ * ∫⁻ y, g y := by
  have himg : (fun z => z / t₀) '' univ = univ := image_univ_of_surjective fun y => ⟨y * t₀, by field_simp⟩
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := fun z => z / t₀) (f' := fun _ => 1 / t₀)
    MeasurableSet.univ (fun z _ => ((hasDerivAt_id z).div_const t₀).hasDerivWithinAt)
    (fun z _ z' _ h => by
      have : z / t₀ = z' / t₀ := h
      field_simp at this; exact this) g
  rw [himg] at h1
  simp only [Measure.restrict_univ] at h1
  rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, ← ENNReal.ofReal_mul ht₀.le,
    abs_of_pos (by positivity), mul_one_div_cancel ht₀.ne', ENNReal.ofReal_one, one_mul]

/-! ### Functions that agree near a point -/

theorem second_congr {f g : ℝ → ℝ → ℝ} {t y : ℝ} (h : Function.uncurry f =ᶠ[𝓝 (t, y)] Function.uncurry g) :
    Ref.second f t y = Ref.second g t y := by
  have ht : Tendsto (fun t' : ℝ => ((t', y) : ℝ × ℝ)) (𝓝 t) (𝓝 (t, y)) :=
    (by fun_prop : Continuous fun t' : ℝ => ((t', y) : ℝ × ℝ)).tendsto t
  have hy : Tendsto (fun y' : ℝ => ((t, y') : ℝ × ℝ)) (𝓝 y) (𝓝 (t, y)) :=
    (by fun_prop : Continuous fun y' : ℝ => ((t, y') : ℝ × ℝ)).tendsto y
  have h1 : (fun t' => f t' y) =ᶠ[𝓝 t] fun t' => g t' y := ht.eventually h
  have h2 : (f t) =ᶠ[𝓝 y] g t := hy.eventually h
  have h3 : (fun s => deriv (f s) y) =ᶠ[𝓝 t] fun s => deriv (g s) y := by
    filter_upwards [ht.eventually (eventually_eventually_nhds.2 h)] with s hs
    have hy' : Tendsto (fun y' : ℝ => ((s, y') : ℝ × ℝ)) (𝓝 y) (𝓝 (s, y)) :=
      (by fun_prop : Continuous fun y' : ℝ => ((s, y') : ℝ × ℝ)).tendsto y
    exact Filter.EventuallyEq.deriv_eq (hy'.eventually hs)
  unfold Ref.second
  rw [h1.deriv.deriv_eq, h2.deriv.deriv_eq, h3.deriv_eq]

/-! ### Continuity of the second derivatives -/

theorem continuousAt_partials {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} {n : WithTop ℕ∞} (hn : 1 ≤ n) (hf : ContDiffAt ℝ n f q) :
    HasDerivAt (fun t' => f (t', q.2)) (fderiv ℝ f q (1, 0)) q.1 ∧ HasDerivAt (fun y' => f (q.1, y')) (fderiv ℝ f q (0, 1)) q.2 := by
  have h1 := (hf.differentiableAt (by intro h; simp [h] at hn)).hasFDerivAt
  exact ⟨HasFDerivAt.comp_hasDerivAt (l := f) (f := fun t' : ℝ => ((t', q.2) : ℝ × ℝ)) q.1 h1
      ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)),
    HasFDerivAt.comp_hasDerivAt (l := f) (f := fun y' : ℝ => ((q.1, y') : ℝ × ℝ)) q.2 h1
      ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))⟩

theorem continuousAt_second {k : ℝ → ℝ → ℝ} {q : ℝ × ℝ} (hk : ContDiffAt ℝ 2 (Function.uncurry k) q) :
    ContinuousAt (fun q : ℝ × ℝ => Ref.second k q.1 q.2) q := by
  set f := Function.uncurry k with hf
  set D₁ : ℝ × ℝ → ℝ := fun q => fderiv ℝ f q (1, 0) with hD₁
  set D₂ : ℝ × ℝ → ℝ := fun q => fderiv ℝ f q (0, 1) with hD₂
  have hev : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ 2 f p := hk.eventually (by simp)
  have c1 : ∀ p, ContDiffAt ℝ 2 f p → ContDiffAt ℝ 1 D₁ p ∧ ContDiffAt ℝ 1 D₂ p := fun p hp =>
    ⟨(hp.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const,
      (hp.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const⟩
  have key : (fun p : ℝ × ℝ => Ref.second k p.1 p.2) =ᶠ[𝓝 q]
      fun p => |fderiv ℝ D₁ p (1, 0)| + |fderiv ℝ D₂ p (1, 0)| + |fderiv ℝ D₂ p (0, 1)| := by
    filter_upwards [eventually_eventually_nhds.2 hev] with p hp
    have hpp := hp.self_of_nhds
    have ht : Tendsto (fun t' : ℝ => ((t', p.2) : ℝ × ℝ)) (𝓝 p.1) (𝓝 p) :=
      (by fun_prop : Continuous fun t' : ℝ => ((t', p.2) : ℝ × ℝ)).tendsto p.1
    have hy : Tendsto (fun y' : ℝ => ((p.1, y') : ℝ × ℝ)) (𝓝 p.2) (𝓝 p) :=
      (by fun_prop : Continuous fun y' : ℝ => ((p.1, y') : ℝ × ℝ)).tendsto p.2
    have e1 : (fun s => deriv (fun s' => k s' p.2) s) =ᶠ[𝓝 p.1] fun s => D₁ (s, p.2) := by
      filter_upwards [ht.eventually hp] with s hs
      exact (continuousAt_partials (by norm_num) hs).1.deriv
    have e2 : (fun s => deriv (k s) p.2) =ᶠ[𝓝 p.1] fun s => D₂ (s, p.2) := by
      filter_upwards [ht.eventually hp] with s hs
      exact (continuousAt_partials (by norm_num) hs).2.deriv
    have e3 : (deriv (k p.1)) =ᶠ[𝓝 p.2] fun y' => D₂ (p.1, y') := by
      filter_upwards [hy.eventually hp] with y' hy'
      exact (continuousAt_partials (by norm_num) hy').2.deriv
    unfold Ref.second
    rw [e1.deriv_eq, e2.deriv_eq, e3.deriv_eq, (continuousAt_partials le_rfl (c1 p hpp).1).1.deriv,
      (continuousAt_partials le_rfl (c1 p hpp).2).1.deriv, (continuousAt_partials le_rfl (c1 p hpp).2).2.deriv]
  refine ContinuousAt.congr ?_ key.symm
  have d1 := ((c1 q hk).1.fderiv_right (m := 0) (by norm_num)).continuousAt
  have d2 := ((c1 q hk).2.fderiv_right (m := 0) (by norm_num)).continuousAt
  exact (((d1.clm_apply continuousAt_const).abs).add ((d2.clm_apply continuousAt_const).abs)).add
    ((d2.clm_apply continuousAt_const).abs)

theorem continuousAt_dy {k : ℝ → ℝ → ℝ} {q : ℝ × ℝ} (hk : ContDiffAt ℝ 2 (Function.uncurry k) q) :
    ContinuousAt (fun q : ℝ × ℝ => deriv (k q.1) q.2) q := by
  have hev : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ 2 (Function.uncurry k) p := hk.eventually (by simp)
  have key : (fun p : ℝ × ℝ => deriv (k p.1) p.2) =ᶠ[𝓝 q] fun p => fderiv ℝ (Function.uncurry k) p (0, 1) := by
    filter_upwards [hev] with p hp using (continuousAt_partials (by norm_num) hp).2.deriv
  refine ContinuousAt.congr ?_ key.symm
  exact ((hk.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const

/-! ### An extension of the flow to all times -/

/-- An open set that contains `[0, ∞) × ℝ` contains the points `(s, y)` with `s ≥ -h(y)` for a continuous function `h > 0`. -/
theorem exists_margin {O : Set (ℝ × ℝ)} (hO : IsOpen O) (h0 : ∀ s ≥ 0, ∀ y, ((s, y) : ℝ × ℝ) ∈ O) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ y, 0 < h y) ∧ ∀ s y, -(h y) ≤ s → ((s, y) : ℝ × ℝ) ∈ O := by
  rcases (Oᶜ).eq_empty_or_nonempty with hE | hE
  · refine ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun s y _ => ?_⟩
    rw [compl_empty_iff] at hE; rw [hE]; exact mem_univ _
  · refine ⟨fun y => Metric.infDist ((0, y) : ℝ × ℝ) Oᶜ / 2, ?_, fun y => ?_, fun s y hs => ?_⟩
    · exact ((Metric.continuous_infDist_pt _).comp (by fun_prop : Continuous fun y : ℝ => ((0, y) : ℝ × ℝ))).div_const 2
    · have := (hO.isClosed_compl.notMem_iff_infDist_pos hE).1 (fun h => h (h0 0 le_rfl y))
      linarith
    · rcases le_total 0 s with h | h
      · exact h0 s h y
      · by_contra hcon
        have h1 := Metric.infDist_le_dist_of_mem (x := ((0, y) : ℝ × ℝ)) (show ((s, y) : ℝ × ℝ) ∈ Oᶜ from hcon)
        have h2 : dist ((0, y) : ℝ × ℝ) (s, y) = -s := by
          rw [Prod.dist_eq]; simp [abs_of_nonpos h, h]
        have h3 := (hO.isClosed_compl.notMem_iff_infDist_pos hE).1 (fun h => h (h0 0 le_rfl y))
        rw [h2] at h1
        linarith

/-! ### Integrals of powers -/

theorem time_integral_le {t₀ w : ℝ} (ht₀ : 1 ≤ t₀) (hw0 : 0 ≤ w) (hw : w < 1) :
    (∫⁻ t in Icc t₀ (t₀ + t₀ ^ 2), ENNReal.ofReal ((t / t₀) ^ (-w))) ≤ ENNReal.ofReal (2 / (1 - w) * t₀ ^ (2 - w)) := by
  have h0 : 0 < t₀ := by linarith
  have hab : t₀ ≤ t₀ + t₀ ^ 2 := by nlinarith
  have hw1 : 0 < 1 - w := by linarith
  have hc : ContinuousOn (fun t : ℝ => (t / t₀) ^ (-w)) (Icc t₀ (t₀ + t₀ ^ 2)) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_
    have : 0 < t := h0.trans_le ht.1
    positivity
  have hI : IntegrableOn (fun t : ℝ => (t / t₀) ^ (-w)) (Icc t₀ (t₀ + t₀ ^ 2)) := hc.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hI (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have : 0 < t := h0.trans_le ht.1
    exact Real.rpow_nonneg (by positivity) _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ∫ t in Icc t₀ (t₀ + t₀ ^ 2), (t / t₀) ^ (-w) = ∫ t in t₀..(t₀ + t₀ ^ 2), t₀ ^ w * t ^ (-w) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hab] at ht
    have : 0 < t := h0.trans_le ht.1
    rw [Real.div_rpow this.le h0.le, Real.rpow_neg h0.le, div_inv_eq_mul, mul_comm]
  rw [e1, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
  have e2 : -w + 1 = 1 - w := by ring
  rw [e2]
  have h1 : (t₀ + t₀ ^ 2) ^ (1 - w) ≤ 2 * t₀ ^ (2 - 2 * w) := by
    calc (t₀ + t₀ ^ 2) ^ (1 - w) ≤ (2 * t₀ ^ 2) ^ (1 - w) :=
          Real.rpow_le_rpow (by positivity) (by nlinarith) hw1.le
      _ = 2 ^ (1 - w) * t₀ ^ (2 - 2 * w) := by
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast t₀ 2, ← Real.rpow_mul h0.le]
          congr 2; push_cast; ring
      _ ≤ 2 ^ (1 : ℝ) * t₀ ^ (2 - 2 * w) := by
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : 1 - w ≤ 1)
          gcongr
      _ = _ := by rw [Real.rpow_one]
  have h2 : 0 ≤ t₀ ^ (1 - w) := by positivity
  calc t₀ ^ w * (((t₀ + t₀ ^ 2) ^ (1 - w) - t₀ ^ (1 - w)) / (1 - w)) ≤ t₀ ^ w * ((2 * t₀ ^ (2 - 2 * w)) / (1 - w)) := by
        gcongr; linarith
    _ = 2 / (1 - w) * (t₀ ^ w * t₀ ^ (2 - 2 * w)) := by ring
    _ = _ := by rw [← Real.rpow_add h0]; congr 2; ring

/-- The exponent `ϖ_l`. -/
noncomputable def expW (k : ℕ) (l : ℝ) : ℝ := 1 / 2 * (1 - 1 / l) + (1 - 1 / (k : ℝ)) * (1 / l)

theorem expW_props {k : ℕ} (hk : 2 ≤ k) {l : ℝ} (hl : 1 < l) : 0 ≤ expW k l ∧ expW k l < 1 := by
  have h1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 0 < 1 / (k : ℝ) := by positivity
  have h3 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h4 : 0 < 1 / l := by positivity
  have h5 : 1 / l < 1 := by rw [div_lt_one (by linarith)]; exact hl
  unfold expW
  constructor
  · have : 0 ≤ (1 - 1 / (k : ℝ)) * (1 / l) := mul_nonneg (by linarith) h4.le
    linarith
  · nlinarith [mul_pos h2 h4]

/-- The norm in `L^l` from the supremum and the integral. -/
theorem lintegral_rpow_le {d : ℝ → ℝ} {t₀ q D l : ℝ} {k : ℕ} (ht₀ : 1 ≤ t₀) (hq : 1 ≤ q) (hD : 0 < D) (hl : 1 < l)
    (h0 : ∀ y, 0 ≤ d y) (h1 : ∀ y, d y ≤ D * q ^ (-(1 / 2) : ℝ))
    (h2 : (∫⁻ y, ENNReal.ofReal (d y)) ≤ ENNReal.ofReal (D * q ^ (-1 + 1 / (k : ℝ)))) :
    (∫⁻ y, ENNReal.ofReal ((d (y / t₀) / t₀ ^ 2) ^ l)) ^ (1 / l) ≤
      ENNReal.ofReal (D * t₀ ^ (1 / l - 2) * q ^ (-(expW k l))) := by
  have ht : 0 < t₀ := by linarith
  have hq0 : 0 < q := by linarith
  have hl0 : 0 < l := by linarith
  set E : ℝ := D * q ^ (-(1 / 2) : ℝ) with hE
  have hE0 : 0 < E := by positivity
  set I : ℝ := D * q ^ (-1 + 1 / (k : ℝ)) with hI
  have hI0 : 0 < I := by positivity
  have b1 : ∀ y, ENNReal.ofReal ((d (y / t₀) / t₀ ^ 2) ^ l) ≤
      ENNReal.ofReal (E ^ (l - 1) / (t₀ ^ 2) ^ l) * ENNReal.ofReal (d (y / t₀)) := by
    intro y
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.div_rpow (h0 _) (by positivity), div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rcases (h0 (y / t₀)).eq_or_lt with h | h
    · rw [← h, Real.zero_rpow hl0.ne', mul_zero]
    · calc d (y / t₀) ^ l = d (y / t₀) ^ (l - 1) * d (y / t₀) := by
            rw [← Real.rpow_add_one h.ne']; congr 1; ring
        _ ≤ E ^ (l - 1) * d (y / t₀) := by
            have := Real.rpow_le_rpow h.le (h1 (y / t₀)) (by linarith : 0 ≤ l - 1)
            gcongr
  have b2 : (∫⁻ y, ENNReal.ofReal ((d (y / t₀) / t₀ ^ 2) ^ l)) ≤ ENNReal.ofReal (E ^ (l - 1) / (t₀ ^ 2) ^ l * (t₀ * I)) := by
    refine (lintegral_mono b1).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_scale ht (fun y => ENNReal.ofReal (d y)),
      ENNReal.ofReal_mul (by positivity : 0 ≤ E ^ (l - 1) / (t₀ ^ 2) ^ l), ENNReal.ofReal_mul ht.le]
    gcongr
  refine (ENNReal.rpow_le_rpow b2 (by positivity)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  -- all numbers are positive: compare the logarithms
  have hpos1 : 0 < (E ^ (l - 1) / (t₀ ^ 2) ^ l * (t₀ * I)) ^ (1 / l) := by positivity
  have hpos2 : 0 < D * t₀ ^ (1 / l - 2) * q ^ (-(expW k l)) := by positivity
  refine Real.log_injOn_pos hpos1 hpos2 ?_
  have g1 : Real.log E = Real.log D + -(1 / 2) * Real.log q := by
    rw [hE, Real.log_mul hD.ne' (by positivity), Real.log_rpow hq0]
  have g2 : Real.log I = Real.log D + (-1 + 1 / (k : ℝ)) * Real.log q := by
    rw [hI, Real.log_mul hD.ne' (by positivity), Real.log_rpow hq0]
  rw [Real.log_rpow (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_rpow hE0, Real.log_rpow (by positivity), Real.log_pow, Real.log_mul ht.ne' hI0.ne', g1, g2,
    Real.log_mul (by positivity) (by positivity), Real.log_mul hD.ne' (by positivity), Real.log_rpow ht, Real.log_rpow hq0]
  unfold expW
  push_cast
  field_simp
  ring

/-- The integral over the time of the norms in `L^l`. -/
theorem time_norm_le {t₀ D l l₀ : ℝ} {k : ℕ} (hk : 2 ≤ k) (ht₀ : 1 ≤ t₀) (hD : 0 < D) (hl₀ : 1 < l₀) (hl : l₀ ≤ l)
    (hkl : 1 / (k : ℝ) ≤ (1 - 1 / l₀) / 4) {N : ℝ → ℝ≥0∞}
    (hN : ∀ t ∈ Icc t₀ (t₀ + t₀ ^ 2), N t ≤ ENNReal.ofReal (D * t₀ ^ (1 / l - 2) * (t / t₀) ^ (-(expW k l)))) :
    (∫⁻ t in Icc t₀ (t₀ + t₀ ^ 2), N t) ≤ ENNReal.ofReal (2 * D / (1 - expW k l) * t₀ ^ (-((1 - 1 / l₀) / 4))) := by
  have h0 : 0 < t₀ := by linarith
  have hl1 : 1 < l := hl₀.trans_le hl
  obtain ⟨w0, w1⟩ := expW_props hk hl1
  have hw1 : 0 < 1 - expW k l := by linarith
  calc _ ≤ ∫⁻ t in Icc t₀ (t₀ + t₀ ^ 2), ENNReal.ofReal (D * t₀ ^ (1 / l - 2)) * ENNReal.ofReal ((t / t₀) ^ (-(expW k l))) := by
        refine setLIntegral_mono' measurableSet_Icc fun t ht => ?_
        rw [← ENNReal.ofReal_mul (by positivity)]; exact hN t ht
    _ = ENNReal.ofReal (D * t₀ ^ (1 / l - 2)) * ∫⁻ t in Icc t₀ (t₀ + t₀ ^ 2), ENNReal.ofReal ((t / t₀) ^ (-(expW k l))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (D * t₀ ^ (1 / l - 2)) * ENNReal.ofReal (2 / (1 - expW k l) * t₀ ^ (2 - expW k l)) := by
        gcongr; exact time_integral_le ht₀ w0 w1
    _ = ENNReal.ofReal (2 * D / (1 - expW k l) * t₀ ^ (1 / l - expW k l)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : t₀ ^ (1 / l - expW k l) = t₀ ^ (1 / l - 2) * t₀ ^ (2 - expW k l) := by
          rw [← Real.rpow_add h0]; congr 1; ring
        rw [this]; ring
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
        refine Real.rpow_le_rpow_of_exponent_le ht₀ ?_
        have g1 : 1 / l ≤ 1 / l₀ := one_div_le_one_div_of_le (by linarith) hl
        have g2 : 0 < 1 / l := by positivity
        have g3 : 1 / l < 1 := by rw [div_lt_one (by linarith)]; exact hl1
        have g4 : 0 < 1 / (k : ℝ) := by
          have : (2 : ℝ) ≤ k := by exact_mod_cast hk
          positivity
        have g5 : 1 / (k : ℝ) * (1 / l) ≤ (1 - 1 / l₀) / 4 := by
          calc 1 / (k : ℝ) * (1 / l) ≤ 1 / (k : ℝ) * 1 := by gcongr
            _ ≤ _ := by linarith
        unfold expW
        nlinarith

end GasFollowsEuler.XRef
