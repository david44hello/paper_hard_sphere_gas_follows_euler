-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.HomogeneousAuxEx

public import GasFollowsEuler.Steps.HomogeneousAuxRelax

import Mathlib.MeasureTheory.Function.Floor

import Mathlib.Tactic

@[expose] public section

/-! # Homogeneous solutions for all times -/

namespace GasFollowsEuler.HomAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma hom_ang_sq_Q {p W : ℝ} (hp : 6 < p) (hW : 0 ≤ W) {g : Vec3 → ℝ} (hg : Measurable g) (hgn : ∀ v, 0 ≤ g v)
    (hgb : ∀ᵐ v : Vec3, g v ≤ W * ang v ^ (-p)) : ∫ v, ang v ^ 2 * Q g v = 0 := by
  have h := (integral_mul_Q_eq_quarter hp hW zero_le_one hg (linS_measurable_ang.pow_const 2) hgn
    (linS_norm_le hgn hgb) (fun v => by rw [abs_of_nonneg (sq_nonneg _), one_mul])).2.2
  rw [h]
  have h1 : ∀ q : (Vec3 × Vec3) × Sphere2, ang q.1.1 ^ 2 + ang q.1.2 ^ 2 - ang (vPost q.1.1 q.1.2 q.2.1) ^ 2 -
      ang (wPost q.1.1 q.1.2 q.2.1) ^ 2 = 0 := by
    intro q
    have := norm_sq_vPost_add_wPost q.1.1 q.1.2 q.2
    simp only [ang_sq]; linarith
  simp only [h1, mul_zero, zero_mul, integral_zero]

/-- Conservation of `∫ ang² φ`. -/
lemma hom_energy (H : CitedInputs) {p T : ℝ} (hp : 6 < p) {φ : ℝ → Vec3 → ℝ} {g₀ : Vec3 → ℝ}
    (h : HomSol p 0 (Icc 0 T) φ g₀) : ∀ t ∈ Icc 0 T, ∫ v, ang v ^ 2 * φ t v = ∫ v, ang v ^ 2 * g₀ v := by
  intro t ht
  have hT : 0 ≤ T := ht.1.trans ht.2
  obtain ⟨W0, hW0, hWb⟩ := h.bounded T ⟨hT, le_rfl⟩
  let W := W0 + 1
  have hW : 0 < W := by positivity
  have hb : ∀ s ∈ Icc 0 T, ∀ᵐ v : Vec3, φ s v ≤ W * ang v ^ (-p) := by
    intro s hs
    filter_upwards [hWb s hs] with v hv
    rw [abs_of_nonneg (h.nonneg s hs v)] at hv
    exact hom_unweight.mp (hv.trans (by simp only [W]; linarith))
  have hsm : ∀ s, Measurable (φ s) := fun s => h.meas.comp (by fun_prop : Measurable fun w : Vec3 => (s, w))
  obtain ⟨C, hC, hQ⟩ := hom_Q_bound H hp hW
  have ham := linS_measurable_ang
  have hQm : Measurable fun q : ℝ × Vec3 => Q (φ q.1) q.2 := hom_Q_meas h.meas
  let F : ℝ → Vec3 → ℝ := fun s v => ang v ^ 2 * Q (φ s) v
  have hFm : Measurable (Function.uncurry F) := ((ham.comp measurable_snd).pow_const 2).mul hQm
  have hI := (integrable_ang_rpow_neg (show (3 : ℝ) < p - 3 by linarith)).const_mul C
  have hFb : ∀ s ∈ Icc 0 T, ∀ᵐ v : Vec3, ‖F s v‖ ≤ C * ang v ^ (-(p - 3)) := by
    intro s hs
    filter_upwards [hb s hs] with v hv
    have hav := ang_pos v
    have h1 := hom_unweight.mp (hQ (φ s) (hsm s) (h.nonneg s hs) (hb s hs) v hv)
    simp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ ang v ^ 2 * (C * ang v * ang v ^ (-p)) := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = C * (ang v ^ (3 : ℝ) * ang v ^ (-p)) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
      _ = _ := by rw [← Real.rpow_add hav]; congr 2; ring
  have hFs : ∀ s, Measurable (F s) := fun s => measurable_curry_left hFm s
  have hFi : ∀ s ∈ Icc 0 T, Integrable (F s) := fun s hs =>
    hI.mono' (hFs s).aestronglyMeasurable (hFb s hs)
  have hmem : ∀ᵐ s ∂volume.restrict (Ioc 0 t), s ∈ Icc 0 T := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ⟨hs.1.le, hs.2.trans ht.2⟩
  have hprod : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 t)).prod volume) := by
    refine (integrable_prod_iff hFm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hmem] with s hs
      exact hFi s hs
    · refine Integrable.mono' (g := fun _ => ∫ v : Vec3, C * ang v ^ (-(p - 3))) (integrable_const _)
        (hFm.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable ?_
      filter_upwards [hmem] with s hs
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun v => norm_nonneg _)]
      exact integral_mono_ae (hFi s hs).norm hI (hFb s hs)
  have hswap := integral_integral_swap hprod
  have hz : ∫ s in Ioc 0 t, ∫ v, F s v = 0 := by
    rw [integral_congr_ae (g := fun _ => 0) (by
      filter_upwards [hmem] with s hs
      exact hom_ang_sq_Q hp hW.le (hsm s) (h.nonneg s hs) (hb s hs))]
    simp
  rw [hz] at hswap
  have h0T : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hd : ∀ᵐ v : Vec3, (∫ s in Ioc 0 t, F s v) = ang v ^ 2 * φ t v - ang v ^ 2 * φ 0 v := by
    filter_upwards [h.mild] with v hv
    obtain ⟨_, h2⟩ := hv t ht
    rw [h2, intervalIntegral.integral_of_le ht.1]
    simp only [F]
    rw [integral_const_mul]; ring
  have hie : ∀ s ∈ Icc 0 T, Integrable fun v => ang v ^ 2 * φ s v := fun s hs =>
    (linS_int_ang_sq hp (hsm s) (h.nonneg s hs) (hb s hs)).1
  have hs2 : (∫ v, ∫ s in Ioc 0 t, F s v) = (∫ v, ang v ^ 2 * φ t v) - ∫ v, ang v ^ 2 * φ 0 v := by
    rw [integral_congr_ae hd, integral_sub (hie t ht) (hie 0 h0T)]
  have h3 : ∫ v, ang v ^ 2 * φ 0 v = ∫ v, ang v ^ 2 * g₀ v := integral_congr_ae (by
    filter_upwards [h.init] with v hv; rw [hv])
  have h4 : (0 : ℝ) = (∫ v, ang v ^ 2 * φ t v) - ∫ v, ang v ^ 2 * φ 0 v := hswap.trans hs2
  rw [← h3]; linarith

/-- The gain term with a bound for the energy. -/
lemma hom_gain_energy (H : CitedInputs) {p E : ℝ} (hp : 6 < p) (hE : 0 ≤ E) :
    ∃ ζ ∈ Ioo (0 : ℝ) (1 / 2), ∃ C ≥ (0 : ℝ), ∀ g : Vec3 → ℝ, Measurable g → (∀ w, 0 ≤ g w) →
      ∫ v, ang v ^ 2 * g v ≤ E → ∀ Y > 0, (∀ᵐ w : Vec3, g w ≤ Y * ang w ^ (-p)) → ∀ v : Vec3,
        0 ≤ nu g v ∧ ang v ^ p * |Q g v + nu g v * g v| ≤ (1 - ζ) * nu g v * Y + C * Y := by
  obtain ⟨ζ, Cp, hζ0, hζ1, hCp, hZ⟩ := H.gainLoss p hp
  refine ⟨ζ, ⟨hζ0, hζ1⟩, Cp * ((1 + 1 / ζ) * E), by positivity, ?_⟩
  intro g hg hgn hgE Y hY hgb v
  have hv := ang_pos v
  have hN : 0 ≤ nu g v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hgn w)
  refine ⟨hN, ?_⟩
  have hnorm := linS_norm_le hgn hgb
  have hnorm' : weightedNormVel p g ≤ Y := by
    unfold weightedNormVel
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hnorm
    rwa [ENNReal.toReal_ofReal hY.le] at this
  have hZv := hZ g hg hgn (lt_of_le_of_lt hnorm ENNReal.ofReal_lt_top) v
  have hi2 := (linS_int_ang_sq hp hg hgn hgb).1
  have hT : (∫ w in {w : Vec3 | ζ * ang v ≤ ang w}, |w 0 - v 0| * g w) ≤ (1 + 1 / ζ) * E := by
    have hSm : MeasurableSet {w : Vec3 | ζ * ang v ≤ ang w} :=
      measurableSet_le measurable_const linS_measurable_ang
    have hz : 0 ≤ 1 + 1 / ζ := by positivity
    have hle : ∀ w ∈ {w : Vec3 | ζ * ang v ≤ ang w}, |w 0 - v 0| * g w ≤ (1 + 1 / ζ) * (ang w ^ 2 * g w) := by
      intro w hw
      have hw' : ζ * ang v ≤ ang w := hw
      have hw1 := one_le_ang w
      have h1 : |w 0 - v 0| ≤ ‖w - v‖ := PiLp.norm_apply_le (w - v) 0
      have h2 : ang v ≤ 1 / ζ * ang w := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hζ0]; linarith
      have h3 : |w 0 - v 0| ≤ (1 + 1 / ζ) * ang w := by
        have := norm_sub_le w v
        have := norm_le_ang w
        have := norm_le_ang v
        linarith
      have h4 : (1 + 1 / ζ) * ang w ≤ (1 + 1 / ζ) * ang w ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hz
      calc _ ≤ ((1 + 1 / ζ) * ang w ^ 2) * g w := mul_le_mul_of_nonneg_right (h3.trans h4) (hgn w)
        _ = _ := by ring
    calc _ ≤ ∫ w in {w : Vec3 | ζ * ang v ≤ ang w}, (1 + 1 / ζ) * (ang w ^ 2 * g w) := by
          refine integral_mono_of_nonneg
            (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hgn w))
            (hi2.const_mul _).integrableOn ?_
          filter_upwards [ae_restrict_mem hSm] with w hw
          exact hle w hw
      _ ≤ ∫ w, (1 + 1 / ζ) * (ang w ^ 2 * g w) :=
          setIntegral_le_integral (hi2.const_mul _)
            (Eventually.of_forall fun w => mul_nonneg hz (mul_nonneg (sq_nonneg _) (hgn w)))
      _ = (1 + 1 / ζ) * ∫ w, ang w ^ 2 * g w := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hgE hz
  have e : Q g v + nu g v * g v = Qplus g g v := by unfold Q; ring
  have hQ0 : 0 ≤ Qplus g g v := integral_nonneg fun w => integral_nonneg fun σ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (hgn _) (hgn _))
  rw [e, abs_of_nonneg hQ0]
  have h1 : 0 ≤ (1 - ζ) * nu g v := mul_nonneg (by linarith) hN
  have h2 := mul_le_mul_of_nonneg_left hT hCp.le
  have h3 : 0 ≤ Cp * ((1 + 1 / ζ) * E) := by positivity
  calc _ ≤ _ := hZv
    _ ≤ weightedNormVel p g * ((1 - ζ) * nu g v + Cp * ((1 + 1 / ζ) * E)) :=
        mul_le_mul_of_nonneg_left (by linarith) ENNReal.toReal_nonneg
    _ ≤ Y * ((1 - ζ) * nu g v + Cp * ((1 + 1 / ζ) * E)) :=
        mul_le_mul_of_nonneg_right hnorm' (by linarith)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- A bound for homogeneous solutions on bounded time intervals. -/
lemma hom_apriori (H : CitedInputs) {p P : ℝ} (hp : 6 < p) (hP : 1 ≤ P) (T : ℝ) :
    ∃ B ≥ (1 : ℝ), ∀ t₁ ≤ T, ∀ φ g₀, VelAdm p P g₀ → HomSol p 0 (Icc 0 t₁) φ g₀ →
      ∀ t ∈ Icc 0 t₁, ∀ᵐ v : Vec3, ang v ^ p * |φ t v| ≤ B := by
  have hP0 : 0 < P := by linarith
  set I2 := ∫ w : Vec3, ang w ^ (-(p - 2)) with hI2
  have hI2n : 0 ≤ I2 := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  obtain ⟨ζ, hζ, C, hC, hgain⟩ := hom_gain_energy H hp (by positivity : 0 ≤ P * I2)
  have hζ0 := hζ.1
  have hζ1 := hζ.2
  let τ := ζ / (2 * (C + 1))
  have hτ : 0 < τ := by positivity
  have hCτ : C * τ ≤ ζ / 2 := by
    simp only [τ]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hq : 1 ≤ 2 / ζ := by rw [le_div_iff₀ hζ0]; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge (T / τ)
  rw [div_le_iff₀ hτ] at hN
  refine ⟨(2 / ζ) ^ N * P, one_le_mul_of_one_le_of_one_le (one_le_pow₀ hq) hP, ?_⟩
  intro t₁ ht₁ φ g₀ hg h
  have hgb : ∀ᵐ v : Vec3, ang v ^ p * |g₀ v| ≤ P := (hom_velNorm_iff hP0.le g₀).mp hg.bound
  have hsm : ∀ s, Measurable (φ s) := fun s => h.meas.comp (by fun_prop : Measurable fun w : Vec3 => (s, w))
  have hen : ∀ t ∈ Icc 0 t₁, ∫ v, ang v ^ 2 * φ t v ≤ P * I2 := by
    intro t ht
    rw [hom_energy H hp h t ht]
    refine (linS_int_ang_sq hp hg.meas hg.nonneg ?_).2
    filter_upwards [hgb] with v hv
    rw [abs_of_nonneg (hg.nonneg v)] at hv
    exact hom_unweight.mp hv
  have hNm : Measurable fun q : ℝ × Vec3 => nu (φ q.1) q.2 := hom_nu_meas h.meas
  have hQm : Measurable fun q : ℝ × Vec3 => Q (φ q.1) q.2 := hom_Q_meas h.meas
  have hφm : Measurable fun q : ℝ × Vec3 => φ q.1 q.2 := h.meas
  have ha2 : Measurable fun q : ℝ × Vec3 => ang q.2 := linS_measurable_ang.comp measurable_snd
  have hwin : ∀ a e, 0 ≤ a → a ≤ e → e ≤ t₁ → e ≤ a + τ → ∀ Ya > 0, (∀ᵐ v : Vec3, ang v ^ p * |φ a v| ≤ Ya) →
      ∀ t ∈ Icc a e, ∀ᵐ v : Vec3, ang v ^ p * |φ t v| ≤ 2 / ζ * Ya := by
    intro a e ha hae he heτ Ya hYa hφa
    refine hom_absorb (θ := 1 - ζ / 2) ⟨by linarith, by linarith⟩ ?_ ?_
    · obtain ⟨W, hW, hWb⟩ := h.bounded t₁ ⟨ha.trans (hae.trans he), le_rfl⟩
      refine ⟨W, fun s hs => ?_⟩
      filter_upwards [hWb s ⟨ha.trans hs.1, hs.2.trans he⟩] with v hv
      have : 0 ≤ 2 / ζ * Ya := by positivity
      linarith
    · intro Y' hY' hb t ht
      let Y := 2 / ζ * Ya + Y'
      have hY : 0 < Y := by positivity
      have hin : ∀ r ∈ Icc a t, r ∈ Icc 0 t₁ := fun r hr => ⟨ha.trans hr.1, hr.2.trans (ht.2.trans he)⟩
      have hpt : ∀ᵐ v : Vec3, ∀ᵐ r ∂volume.restrict (Icc a t), 0 ≤ nu (φ r) v ∧
          ang v ^ p * |Q (φ r) v + nu (φ r) v * φ r v| ≤ (1 - ζ) * nu (φ r) v * Y + C * Y := by
        refine hom_ae_swap (P := fun q => 0 ≤ nu (φ q.1) q.2 ∧
          ang q.2 ^ p * |Q (φ q.1) q.2 + nu (φ q.1) q.2 * φ q.1 q.2| ≤ (1 - ζ) * nu (φ q.1) q.2 * Y + C * Y)
          ((measurableSet_le measurable_const hNm).inter (measurableSet_le
            ((ha2.pow_const p).mul (hQm.add (hNm.mul hφm)).norm)
            (((hNm.const_mul _).mul_const _).add_const _))) ?_
        intro r hr
        refine Eventually.of_forall fun v => ?_
        refine hgain (φ r) (hsm r) (h.nonneg r (hin r hr)) (hen r (hin r hr)) Y hY ?_ v
        filter_upwards [hb r ⟨hr.1, hr.2.trans ht.2⟩] with w hw
        rw [abs_of_nonneg (h.nonneg r (hin r hr) w)] at hw
        exact hom_unweight.mp hw
      filter_upwards [hpt, h.mild, hφa] with v hv hm h0
      have hq0 := Real.rpow_pos_of_pos (ang_pos v) p
      have hma := hm a (hin a ⟨le_rfl, ht.1⟩)
      have hii : ∀ r ∈ Icc a t, IntervalIntegrable (fun s => Q (φ s) v) volume a r := fun r hr =>
        hma.1.symm.trans (hm r (hin r hr)).1
      have hmain := linS_scalar_abs (y := fun s => φ s v) (D := fun s => Q (φ s) v) (k := fun s => nu (φ s) v)
        (L := (ang v ^ p)⁻¹ * ((1 - ζ) * Y)) (h := (ang v ^ p)⁻¹ * (C * Y)) ht.1 (by positivity)
        (hii t ⟨ht.1, le_rfl⟩)
        (fun r hr => by
          rw [(hm r (hin r hr)).2, hma.2, add_assoc,
            intervalIntegral.integral_add_adjacent_intervals hma.1 (hii r hr)])
        (by
          have h1 := ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self (a := a) (b := t)) le_rfl) hv
          filter_upwards [h1] with r hr
          refine ⟨hr.1, ?_⟩
          have h2 : |Q (φ r) v + nu (φ r) v * φ r v| ≤
              (ang v ^ p)⁻¹ * ((1 - ζ) * nu (φ r) v * Y + C * Y) := by
            rw [← div_eq_inv_mul, le_div_iff₀ hq0, mul_comm]; exact hr.2
          refine h2.trans (le_of_eq ?_)
          ring)
      have h3 := mul_le_mul_of_nonneg_left hmain hq0.le
      have h4 : ang v ^ p * (max |φ a v| ((ang v ^ p)⁻¹ * ((1 - ζ) * Y)) + (ang v ^ p)⁻¹ * (C * Y) * (t - a)) =
          max (ang v ^ p * |φ a v|) ((1 - ζ) * Y) + C * (t - a) * Y := by
        rw [mul_add, mul_max_of_nonneg _ _ hq0.le]
        congr 1
        · congr 1; field_simp
        · field_simp
      rw [h4] at h3
      refine h3.trans ?_
      have h5 : C * (t - a) * Y ≤ ζ / 2 * Y := by
        refine mul_le_mul_of_nonneg_right (le_trans ?_ hCτ) hY.le
        exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hC
      have e1 : ζ / 2 * Y = Ya + ζ / 2 * Y' := by simp only [Y]; field_simp
      have e2 : Ya * 1 ≤ Ya * (2 / ζ - 1) := by
        refine mul_le_mul_of_nonneg_left ?_ hYa.le
        have : 4 ≤ 2 / ζ := by rw [le_div_iff₀ hζ0]; linarith
        linarith
      have e3 : ζ / 2 * Y' ≤ (1 - ζ / 2) * Y' := mul_le_mul_of_nonneg_right (by linarith) hY'.le
      have h6 : max (ang v ^ p * |φ a v|) ((1 - ζ) * Y) ≤ 2 / ζ * Ya + (1 - ζ / 2) * Y' - ζ / 2 * Y := by
        refine max_le ?_ ?_
        · rw [e1]
          have h7 : ζ / 2 * Y' + ζ / 2 * Y' ≤ (1 - ζ / 2) * Y' := by
            have : ζ * Y' ≤ (1 - ζ / 2) * Y' := mul_le_mul_of_nonneg_right (by linarith) hY'.le
            linarith
          have h8 : 0 ≤ ζ / 2 * Y' := by positivity
          linarith
        · have : (1 - ζ) * Y + ζ / 2 * Y = Y - ζ / 2 * Y := by ring
          have h7 : Y = 2 / ζ * Ya + Y' := rfl
          linarith
      linarith
  have hind : ∀ k : ℕ, ∀ t ∈ Icc 0 t₁, t ≤ k * τ → ∀ᵐ v : Vec3, ang v ^ p * |φ t v| ≤ (2 / ζ) ^ k * P := by
    intro k
    induction k with
    | zero =>
      intro t ht htk
      have : t = 0 := le_antisymm (by simpa using htk) ht.1
      subst this
      filter_upwards [hgb, h.init] with v h1 h2
      rw [h2, pow_zero, one_mul]; exact h1
    | succ k ih =>
      intro t ht htk
      push_cast at htk
      have hkτ : 0 ≤ (k : ℝ) * τ := by positivity
      let a := max 0 (t - τ)
      have ha0 : 0 ≤ a := le_max_left _ _
      have hat : a ≤ t := max_le ht.1 (by linarith)
      have hak : a ≤ k * τ := max_le hkτ (by linarith)
      have htτ : t ≤ a + τ := by have : t - τ ≤ a := le_max_right _ _; linarith
      have h1 := hwin a t ha0 hat ht.2 htτ ((2 / ζ) ^ k * P) (by positivity)
        (ih a ⟨ha0, hat.trans ht.2⟩ hak) t ⟨hat, le_rfl⟩
      filter_upwards [h1] with v hv
      rw [pow_succ']; linarith
  intro t ht
  exact hind N t ht (ht.2.trans (ht₁.trans hN))

/-- A solution can be continued by one unit of time. -/
lemma hom_extend (H : CitedInputs) {p P : ℝ} (hp : 6 < p) (hP : 1 ≤ P) {g₀ : Vec3 → ℝ} (hg : VelAdm p P g₀)
    (n : ℕ) (φ : ℝ → Vec3 → ℝ) (h : HomSol p 0 (Icc 0 n) φ g₀) :
    ∃ φ' : ℝ → Vec3 → ℝ, HomSol p 0 (Icc 0 ((n + 1 : ℕ) : ℝ)) φ' g₀ ∧ ∀ t ≤ (n : ℝ), φ' t = φ t := by
  obtain ⟨B, hB, hap⟩ := hom_apriori H hp hP (n + 1)
  obtain ⟨δ, hδ, hloc⟩ := hom_local H hp hB
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hind : ∀ j : ℕ, ∃ φ' : ℝ → Vec3 → ℝ, HomSol p 0 (Icc 0 (min (n + j * δ) (n + 1))) φ' g₀ ∧
      ∀ t ≤ (n : ℝ), φ' t = φ t := by
    intro j
    induction j with
    | zero =>
      refine ⟨φ, ?_, fun _ _ => rfl⟩
      have : min ((n : ℝ) + ((0 : ℕ) : ℝ) * δ) (n + 1) = n := by
        rw [Nat.cast_zero, zero_mul, add_zero]; exact min_eq_left (by linarith)
      rw [this]; exact h
    | succ j ih =>
      obtain ⟨φ', h1, h2⟩ := ih
      set T₁ := min ((n : ℝ) + j * δ) (n + 1) with hT₁
      have hj : 0 ≤ (j : ℝ) * δ := by positivity
      have hnT : (n : ℝ) ≤ T₁ := le_min (by linarith) (by linarith)
      have hT0 : 0 ≤ T₁ := hn.trans hnT
      have hTm : T₁ ∈ Icc 0 T₁ := ⟨hT0, le_rfl⟩
      have hadm : VelAdm p B (φ' T₁) :=
        ⟨h1.meas.comp (by fun_prop : Measurable fun w : Vec3 => (T₁, w)), h1.nonneg T₁ hTm,
          (hom_velNorm_iff (by linarith) _).mpr (hap T₁ (min_le_right _ _) φ' g₀ hg h1 T₁ hTm)⟩
      obtain ⟨ψ, hψ⟩ := hloc T₁ (φ' T₁) hadm
      have h3 := solution_glue hp hT0 (by linarith : T₁ ≤ T₁ + δ) (homSol_iff.mpr h1) (homSol_iff.mpr hψ)
      let χ : ℝ → Vec3 → ℝ := fun t => if t ≤ T₁ then φ' t else ψ t
      have e : (fun t => if t ≤ T₁ then (fun z : Phase => φ' t z.2) else fun z => ψ t z.2) =
          fun t z => χ t z.2 := by
        funext t z
        simp only [χ]
        split_ifs <;> rfl
      have h4 : IsSolution 1 p 0 (Icc 0 (T₁ + δ)) (fun t z => χ t z.2) fun z => g₀ z.2 := by
        rw [← e]; exact h3
      refine ⟨χ, (homSol_iff.mp h4).mono (Icc_subset_Icc_right ?_), fun t ht => ?_⟩
      · push_cast
        rw [hT₁, ← min_add_add_right]
        exact min_le_min (by linarith) (by linarith)
      · simp only [χ, if_pos (ht.trans hnT)]
        exact h2 t ht
  obtain ⟨j, hj⟩ := exists_nat_ge (1 / δ)
  rw [div_le_iff₀ hδ] at hj
  obtain ⟨φ', h1, h2⟩ := hind j
  refine ⟨φ', ?_, h2⟩
  have : min ((n : ℝ) + j * δ) (n + 1) = ((n + 1 : ℕ) : ℝ) := by
    push_cast; exact min_eq_right (by linarith)
  rwa [this] at h1

/-- Existence for all times. -/
lemma hom_exists (H : CitedInputs) {p P : ℝ} (hp : 6 < p) (hP : 1 ≤ P) {g₀ : Vec3 → ℝ} (hg : VelAdm p P g₀) :
    ∃ φ : ℝ → Vec3 → ℝ, HomSol p 0 (Ici 0) φ g₀ := by
  have h0 : HomSol p 0 (Icc 0 ((0 : ℕ) : ℝ)) (fun _ => g₀) g₀ := by
    have hz : ∀ t ∈ Icc (0 : ℝ) ((0 : ℕ) : ℝ), t = 0 := fun t ht => le_antisymm (by simpa using ht.2) ht.1
    refine ⟨hg.meas.comp measurable_snd, fun t _ v => hg.nonneg v,
      fun T _ => ⟨P, by linarith, fun t _ => (hom_velNorm_iff (by linarith) g₀).mp hg.bound⟩,
      Eventually.of_forall fun v => rfl, Eventually.of_forall fun v t ht => ?_⟩
    rw [hz t ht]
    simp
  let Φ : (n : ℕ) → {φ : ℝ → Vec3 → ℝ // HomSol p 0 (Icc 0 (n : ℝ)) φ g₀} := fun n =>
    Nat.rec ⟨fun _ => g₀, h0⟩ (fun n φ => ⟨(hom_extend H hp hP hg n φ.1 φ.2).choose,
      (hom_extend H hp hP hg n φ.1 φ.2).choose_spec.1⟩) n
  have hstep : ∀ n : ℕ, ∀ t ≤ (n : ℝ), (Φ (n + 1)).1 t = (Φ n).1 t := fun n =>
    (hom_extend H hp hP hg n (Φ n).1 (Φ n).2).choose_spec.2
  have hagree : ∀ n k : ℕ, ∀ t ≤ (n : ℝ), (Φ (n + k)).1 t = (Φ n).1 t := by
    intro n k
    induction k with
    | zero => intro t _; rfl
    | succ k ih =>
      intro t ht
      have h1 : t ≤ ((n + k : ℕ) : ℝ) := ht.trans (by exact_mod_cast Nat.le_add_right n k)
      exact (hstep (n + k) t h1).trans (ih t ht)
  let φ : ℝ → Vec3 → ℝ := fun t => (Φ ⌈t⌉₊).1 t
  have hφ : ∀ n : ℕ, ∀ t ≤ (n : ℝ), φ t = (Φ n).1 t := by
    intro n t ht
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.ceil_le.mpr ht)
    have := hagree ⌈t⌉₊ k t (Nat.le_ceil t)
    rw [← hk] at this
    exact this.symm
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Measurable fun x : ℕ × (ℝ × Vec3) => (Φ x.1).1 x.2.1 x.2.2 :=
      measurable_from_prod_countable_right fun n => (Φ n).2.meas
    exact h1.comp ((Nat.measurable_ceil.comp measurable_fst).prodMk measurable_id)
  · intro t ht v
    exact (Φ ⌈t⌉₊).2.nonneg t ⟨ht, Nat.le_ceil t⟩ v
  · intro T hT
    obtain ⟨W, hW, hWb⟩ := (Φ ⌈T⌉₊).2.bounded T ⟨hT, Nat.le_ceil T⟩
    refine ⟨W, hW, fun t ht => ?_⟩
    rw [hφ ⌈T⌉₊ t (ht.2.trans (Nat.le_ceil T))]
    exact hWb t ht
  · rw [hφ 0 0 (by simp)]
    exact (Φ 0).2.init
  · have h1 := ae_all_iff.mpr fun n : ℕ => (Φ n).2.mild
    filter_upwards [h1] with v hv t ht
    obtain ⟨h2, h3⟩ := hv ⌈t⌉₊ t ⟨ht, Nat.le_ceil t⟩
    have ht0 : (0 : ℝ) ≤ t := ht
    have hc : ∀ s ∈ uIcc 0 t, Q ((Φ ⌈t⌉₊).1 s) v = Q (φ s) v := by
      intro s hs
      rw [uIcc_of_le ht0] at hs
      rw [hφ ⌈t⌉₊ s (hs.2.trans (Nat.le_ceil t))]
    refine ⟨h2.congr fun s hs => hc s (uIoc_subset_uIcc hs), ?_⟩
    rw [hφ ⌈t⌉₊ 0 (Nat.cast_nonneg _), ← intervalIntegral.integral_congr hc]
    exact h3

end GasFollowsEuler.HomAux
