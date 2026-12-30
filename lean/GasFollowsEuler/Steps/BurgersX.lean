-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.BurgersXAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The solution by characteristics and its derivatives. -/
private theorem burgers_solution {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) {G : ℝ}
    (h0 : ∀ z, 0 ≤ deriv φ z) (hG : ∀ z, deriv φ z ≤ G) :
    ∃ (Z : ℝ → ℝ → ℝ), ∃ δ > (0 : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry Z) (Ioi (-δ) ×ˢ univ) ∧ (∀ s > -δ, ∀ y, Z s y + s * φ (Z s y) = y) ∧
      (∀ s > -δ, ∀ z, Z s (z + s * φ z) = z) ∧ (∀ s > -δ, ∀ z, 0 < 1 + s * deriv φ z) ∧
      (∀ s > -δ, ∀ y, HasDerivAt (Z s) (1 + s * deriv φ (Z s y))⁻¹ y) ∧
      (∀ s > -δ, ∀ y, HasDerivAt (fun s' => Z s' y) (-(φ (Z s y)) * (1 + s * deriv φ (Z s y))⁻¹) s) := by
  have hφD : ∀ z, HasDerivAt φ (deriv φ z) z := fun z => ((hφ.differentiable (by simp)) z).hasDerivAt
  have hG0 : 0 ≤ G := (h0 0).trans (hG 0)
  set δ : ℝ := 1 / (2 * (G + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hpos : ∀ s > -δ, ∀ z, 1 / 2 ≤ 1 + s * deriv φ z := by
    intro s hs z
    rcases le_total 0 s with h | h
    · nlinarith [h0 z, mul_nonneg h (h0 z)]
    · have h1 : δ * (G + 1) = 1 / 2 := by rw [hδ]; field_simp
      nlinarith [h0 z, hG z, mul_nonneg (neg_nonneg.2 h) (h0 z)]
  have hpos' : ∀ s > -δ, ∀ z, 0 < 1 + s * deriv φ z := fun s hs z => by linarith [hpos s hs z]
  let P : ℝ → ℝ → ℝ := fun s z => z + s * φ z
  have hPD : ∀ s z, HasDerivAt (P s) (1 + s * deriv φ z) z := fun s z =>
    (hasDerivAt_id z).add ((hφD z).const_mul s)
  have hPmono : ∀ s > -δ, StrictMono (P s) := fun s hs =>
    strictMono_of_deriv_pos fun z => by rw [(hPD s z).deriv]; exact hpos' s hs z
  have hPc : ∀ s, Continuous (P s) := fun s => continuous_iff_continuousAt.2 fun z => (hPD s z).continuousAt
  have hPsurj : ∀ s > -δ, Function.Surjective (P s) := by
    intro s hs
    have hm : Monotone fun z => P s z - 1 / 2 * z := by
      have hdm : ∀ z, HasDerivAt (fun z => P s z - 1 / 2 * z) (1 + s * deriv φ z - 1 / 2) z := fun z => by
        have := (hPD s z).fun_sub ((hasDerivAt_id' z).const_mul (1 / 2 : ℝ))
        rwa [mul_one] at this
      refine monotone_of_deriv_nonneg (fun z => (hdm z).differentiableAt) fun z => ?_
      rw [(hdm z).deriv]
      linarith [hpos s hs z]
    refine (hPc s).surjective ?_ ?_
    · refine tendsto_atTop_mono' _ (f₁ := fun z => P s 0 + 1 / 2 * z) ?_ ?_
      · filter_upwards [eventually_ge_atTop 0] with z hz
        have := hm hz
        simp only at this; linarith
      · exact tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (by norm_num))
    · refine tendsto_atBot_mono' _ (f₁ := fun z => P s 0 + 1 / 2 * z) ?_ ?_
      · filter_upwards [eventually_le_atBot 0] with z hz
        have := hm hz
        simp only at this; linarith
      · exact tendsto_atBot_add_const_left _ _ (tendsto_id.const_mul_atBot (by norm_num))
  have hex : ∀ s y, ∃ z, s > -δ → P s z = y := fun s y => by
    by_cases hs : s > -δ
    · obtain ⟨z, hz⟩ := hPsurj s hs y; exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose Z hZ using hex
  have hnear : ∀ s > -δ, ∀ᶠ s' in 𝓝 s, s' > -δ := fun s hs => isOpen_Ioi.mem_nhds hs
  have hZat : ∀ s > -δ, ∀ y, ContDiffAt ℝ (⊤ : ℕ∞) (Function.uncurry Z) (s, y) := by
    intro s hs y
    refine contDiffAt_family_inverse (by simp) (P := P) ?_ (hPD s (Z s y)) (hpos' s hs _).ne' ?_ ?_
    · have : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry P) := by
        have h1 : ContDiff ℝ (⊤ : ℕ∞) fun q : ℝ × ℝ => φ q.2 := hφ.comp contDiff_snd
        exact contDiff_snd.add (contDiff_fst.mul h1)
      exact this.contDiffAt
    · filter_upwards [hnear s hs] with s' hs' using (hPmono s' hs').injective
    · filter_upwards [hnear s hs] with s' hs' y' using hZ s' y' hs'
  refine ⟨Z, δ, hδ0, fun q hq => (hZat q.1 hq.1 q.2).contDiffWithinAt, fun s hs y => hZ s y hs,
    fun s hs z => (hPmono s hs).injective (hZ s _ hs), hpos', ?_, ?_⟩
  · intro s hs y
    have h1 : ContinuousAt (Z s) y := by
      have := (hZat s hs y).continuousAt
      exact this.comp (f := fun y' : ℝ => (s, y')) (by fun_prop)
    exact HasDerivAt.of_local_left_inverse h1 (hPD s (Z s y)) (hpos' s hs _).ne'
      (Eventually.of_forall fun y' => hZ s y' hs)
  · intro s hs y
    have h1 : DifferentiableAt ℝ (fun s' => Z s' y) s := by
      have := (hZat s hs y).differentiableAt (by simp)
      exact this.comp (f := fun s' : ℝ => (s', y)) s (by fun_prop)
    have h2 : HasDerivAt (fun s' => Z s' y + s' * φ (Z s' y))
        (deriv (fun s' => Z s' y) s + (1 * φ (Z s y) + s * (deriv φ (Z s y) * deriv (fun s' => Z s' y) s))) s :=
      h1.hasDerivAt.add ((hasDerivAt_id s).mul ((hφD (Z s y)).comp s h1.hasDerivAt))
    have h3 : HasDerivAt (fun s' => Z s' y + s' * φ (Z s' y)) 0 s := by
      refine (hasDerivAt_const s y).congr_of_eventuallyEq ?_
      filter_upwards [hnear s hs] with s' hs' using hZ s' y hs'
    have h4 := h2.unique h3
    have h5 : deriv (fun s' => Z s' y) s = -(φ (Z s y)) * (1 + s * deriv φ (Z s y))⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ (hpos' s hs _).ne']; linarith
    rw [← h5]
    exact h1.hasDerivAt

/-- **Lemma 5.6:** the solution of Burgers' equation with a smooth nondecreasing datum whose slope is zero outside of a bounded
interval, and the decay of its second derivative. -/
theorem burgers_expanding {φ : ℝ → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hmono : Monotone φ) {R : ℝ}
    (hR : ∀ y, R ≤ |y| → deriv φ y = 0) :
    ∃ (C : ℕ → ℝ) (w : ℝ → ℝ → ℝ), ∃ δ > (0 : ℝ),
      ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry w) (Ioi (-δ) ×ˢ univ) ∧ (∀ y, w 0 y = φ y) ∧
      (∀ s ≥ 0, ∀ z, w s (z + s * φ z) = φ z) ∧
      (∀ s > -δ, ∀ y, deriv (fun s' => w s' y) s + w s y * deriv (w s) y = 0) ∧
      (∀ s ≥ 0, ∀ y, 0 ≤ deriv (w s) y ∧ deriv (w s) y ≤ C 0 / (1 + s)) ∧
      ∀ k ≥ 2, ∀ s ≥ 0, (∀ y, |deriv (deriv (w s)) y| ≤ C k * (1 + s) ^ (-(1 / 2) : ℝ)) ∧
        (∫⁻ y, ENNReal.ofReal |deriv (deriv (w s)) y|) ≤ ENNReal.ofReal (C k * (1 + s) ^ (-1 + 1 / (k : ℝ))) := by
  have hφD : ∀ z, HasDerivAt φ (deriv φ z) z := fun z => ((hφ.differentiable (by simp)) z).hasDerivAt
  set g : ℝ → ℝ := deriv φ with hgdef
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := ((contDiff_infty_iff_deriv).1 hφ).2
  have hgd : ContDiff ℝ (⊤ : ℕ∞) (deriv g) := ((contDiff_infty_iff_deriv).1 hg).2
  have hgD : ∀ z, HasDerivAt g (deriv g z) z := fun z => ((hg.differentiable (by simp)) z).hasDerivAt
  have hg0 : ∀ z, 0 ≤ g z := fun z => hmono.deriv_nonneg
  have hsupp : ∀ y, max R 0 ≤ |y| → g y = 0 := fun y hy => hR y ((le_max_left _ _).trans hy)
  have hcs : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(max R 0)) (b := max R 0)) fun x hx => ?_
    by_contra hcon
    refine hx (hsupp x ?_)
    by_contra h
    exact hcon (abs_le.1 (not_le.1 h).le)
  obtain ⟨G, hG⟩ := hcs.exists_bound_of_continuous hg.continuous
  have hG' : ∀ z, g z ≤ G := fun z => (le_abs_self _).trans (hG z)
  have hG0 : 0 ≤ G := (hg0 0).trans (hG' 0)
  obtain ⟨K₀, hK₀⟩ := hcs.deriv.deriv.exists_bound_of_continuous
    (((contDiff_infty_iff_deriv).1 hgd).2.continuous)
  have hK₀0 : 0 ≤ K₀ := (norm_nonneg _).trans (hK₀ 0)
  have hsq := sq_deriv_le hg hg0 (K := K₀ + 1) (by linarith) (fun x => (hK₀ x).trans (by linarith))
  choose! Ck hCk0 hCk using fun k hk => integral_slope_bound hg hg0 (le_max_right R 0) hsupp k hk
  obtain ⟨Z, δ, hδ, hZs, hZ1, hZ2, hpos, hZy, hZt⟩ := burgers_solution hφ hg0 hG'
  have hpos0 : ∀ s ≥ (0 : ℝ), s > -δ := fun s hs => by linarith
  have hwy : ∀ s > -δ, ∀ y, HasDerivAt (fun y' => φ (Z s y')) (g (Z s y) * (1 + s * g (Z s y))⁻¹) y :=
    fun s hs y => (hφD (Z s y)).comp y (hZy s hs y)
  have hwyy : ∀ s > -δ, ∀ y, HasDerivAt (deriv fun y' => φ (Z s y'))
      (deriv g (Z s y) * ((1 + s * g (Z s y)) ^ 3)⁻¹) y := by
    intro s hs y
    have h1 : (deriv fun y' => φ (Z s y')) = fun y' => (fun z => g z * (1 + s * g z)⁻¹) (Z s y') :=
      funext fun y' => (hwy s hs y').deriv
    rw [h1]
    have hp := hpos s hs (Z s y)
    have h2 : HasDerivAt (fun z => g z * (1 + s * g z)⁻¹) (deriv g (Z s y) * ((1 + s * g (Z s y)) ^ 2)⁻¹) (Z s y) := by
      have := (hgD (Z s y)).fun_mul ((((hgD (Z s y)).const_mul s).const_add 1).fun_inv hp.ne')
      convert this using 1
      field_simp
      ring
    refine (h2.comp y (hZy s hs y)).congr_deriv ?_
    have hp' : 1 + s * g (Z s y) ≠ 0 := hp.ne'
    change deriv g (Z s y) * ((1 + s * g (Z s y)) ^ 2)⁻¹ * (1 + s * g (Z s y))⁻¹ = _
    field_simp
  set c₁ : ℝ := (4 * (K₀ + 1) * (G + 1)) ^ (1 / 2 : ℝ) with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  refine ⟨fun k => if k < 2 then G + 1 else Ck k + c₁, fun s y => φ (Z s y), δ, hδ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hφ.comp_contDiffOn hZs
  · intro y
    have := hZ2 0 (hpos0 0 le_rfl) y
    simp only [zero_mul, add_zero] at this
    simp only [this]
  · intro s hs z
    simp only [hZ2 s (hpos0 s hs) z]
  · intro s hs y
    have h1 : HasDerivAt (fun s' => φ (Z s' y)) (g (Z s y) * (-(φ (Z s y)) * (1 + s * g (Z s y))⁻¹)) s :=
      (hφD (Z s y)).comp s (hZt s hs y)
    rw [h1.deriv, (hwy s hs y).deriv]
    ring
  · intro s hs y
    have hp := hpos s (hpos0 s hs) (Z s y)
    have h1s : 0 < 1 + s := by linarith
    rw [(hwy s (hpos0 s hs) y).deriv]
    refine ⟨mul_nonneg (hg0 _) (inv_nonneg.2 hp.le), ?_⟩
    simp only [Nat.zero_lt_two, if_true]
    rw [← div_eq_mul_inv, div_le_div_iff₀ hp h1s]
    nlinarith [hg0 (Z s y), hG' (Z s y), mul_nonneg hs (hg0 (Z s y)), mul_nonneg hG0 (mul_nonneg hs (hg0 (Z s y)))]
  · intro k hk s hs
    have h1s : 0 < 1 + s := by linarith
    have hk' : ¬ k < 2 := not_lt.2 hk
    simp only [hk', if_false]
    have hs' := hpos0 s hs
    have hden : ∀ z, 1 ≤ 1 + s * g z := fun z => by linarith [mul_nonneg hs (hg0 z)]
    constructor
    · intro y
      rw [(hwyy s hs' y).deriv]
      set z := Z s y
      have h1 : |deriv g z| ≤ (4 * (K₀ + 1) * g z) ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.abs_le_sqrt (hsq z)
      have h2 : 4 * (K₀ + 1) * g z ≤ (4 * (K₀ + 1) * (G + 1)) * (1 + s)⁻¹ * (1 + s * g z) ^ 2 := by
        have h3 : g z * (1 + s) ≤ (G + 1) * (1 + s * g z) ^ 2 := by
          have h4 : g z * (1 + s) ≤ (G + 1) * (1 + s * g z) := by
            nlinarith [hg0 z, hG' z, mul_nonneg hs (hg0 z), mul_nonneg hG0 (mul_nonneg hs (hg0 z))]
          have h5 : 1 + s * g z ≤ (1 + s * g z) ^ 2 := by nlinarith [hden z]
          exact h4.trans (mul_le_mul_of_nonneg_left h5 (by linarith))
        have h6 : g z ≤ (G + 1) * (1 + s * g z) ^ 2 * (1 + s)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ h1s]; exact h3
        calc 4 * (K₀ + 1) * g z ≤ 4 * (K₀ + 1) * ((G + 1) * (1 + s * g z) ^ 2 * (1 + s)⁻¹) := by gcongr
          _ = _ := by ring
      have h7 : |deriv g z| ≤ c₁ * (1 + s) ^ (-(1 / 2) : ℝ) * (1 + s * g z) := by
        refine h1.trans ((Real.rpow_le_rpow (by have := hg0 z; positivity) h2 (by norm_num)).trans_eq ?_)
        have hd := hden z
        rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow h1s.le, ← Real.rpow_neg h1s.le, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        rw [show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one]
      have hd := hden z
      rw [abs_mul, abs_of_nonneg (inv_nonneg.2 (pow_nonneg (zero_le_one.trans hd) 3)), ← div_eq_mul_inv,
        div_le_iff₀ (by positivity)]
      have h8 : 0 ≤ (1 + s) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg h1s.le _
      have h9 : 1 + s * g z ≤ (1 + s * g z) ^ 3 := le_self_pow₀ hd (by norm_num)
      calc |deriv g z| ≤ c₁ * (1 + s) ^ (-(1 / 2) : ℝ) * (1 + s * g z) := h7
        _ ≤ (Ck k + c₁) * (1 + s) ^ (-(1 / 2) : ℝ) * (1 + s * g z) ^ 3 := by
          have := hCk0 k hk
          gcongr
          linarith
    · have himg : (fun z => z + s * φ z) '' univ = univ :=
        image_univ_of_surjective fun y => ⟨Z s y, hZ1 s hs' y⟩
      have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := fun z => z + s * φ z)
        (f' := fun z => 1 + s * g z) MeasurableSet.univ
        (fun z _ => ((hasDerivAt_id z).add ((hφD z).const_mul s)).hasDerivWithinAt)
        (fun z _ z' _ h => by
          have h2 := congrArg (Z s) h
          simpa only [hZ2 s hs'] using h2)
        (fun y => ENNReal.ofReal |deriv (deriv fun y' => φ (Z s y')) y|)
      rw [himg] at h1
      simp only [Measure.restrict_univ] at h1
      rw [h1]
      have h2 : ∀ z, ENNReal.ofReal |1 + s * g z| * ENNReal.ofReal |deriv (deriv fun y' => φ (Z s y')) (z + s * φ z)| =
          ENNReal.ofReal (|deriv g z| / (1 + s * g z) ^ 2) := by
        intro z
        have hd := hden z
        rw [← ENNReal.ofReal_mul (abs_nonneg _), (hwyy s hs' _).deriv, hZ2 s hs' z, ← abs_mul]
        have h3 : (1 + s * g z) * (deriv g z * ((1 + s * g z) ^ 3)⁻¹) = deriv g z / (1 + s * g z) ^ 2 := by
          have : 1 + s * g z ≠ 0 := by positivity
          field_simp
        rw [h3, abs_div, abs_of_nonneg (by positivity : 0 ≤ (1 + s * g z) ^ 2)]
      simp only [h2]
      refine (hCk k hk s hs).trans (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ (1 + s) ^ (-1 + 1 / (k : ℝ)) := Real.rpow_nonneg h1s.le _
      gcongr
      linarith

end GasFollowsEuler
