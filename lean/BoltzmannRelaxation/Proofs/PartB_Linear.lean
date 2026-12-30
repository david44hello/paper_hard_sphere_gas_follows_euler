-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import BoltzmannRelaxation.Proofs.PartB_NearBase

import all BoltzmannRelaxation.Proofs.PartB_NearBase

@[expose] public section

namespace BoltzmannRelaxation

open MeasureTheory Filter Set

open scoped ENNReal RealInnerProductSpace Topology

/-! ### The linearized operator in weighted spaces -/

private noncomputable def linXWeight (M : Vec3 → ℝ) (v : Vec3) : ℝ :=
  ang v ^ 2 / Real.sqrt (M v)

private lemma linXWeight_pos {M : Vec3 → ℝ} {v : Vec3} (hM : 0 < M v) :
    0 < linXWeight M v := by
  unfold linXWeight
  exact div_pos (sq_pos_of_pos (ang_pos v)) (Real.sqrt_pos.mpr hM)

private def LinXBound (M : Vec3 → ℝ) (A : ℝ) (g : Vec3 → ℝ) : Prop :=
  Measurable g ∧ ∀ v, linXWeight M v * |g v| ≤ A

private lemma lin_xBound_to_nearVBound
    {m0 temp q A : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hq : 0 ≤ q) (hA : 0 ≤ A)
    {g : Vec3 → ℝ} (hg : LinXBound (maxwellian m0 u temp) A g) :
    NearVBound q (Real.sqrt (nearEnvelope (2 * q) (m0, u, temp)) * A) g := by
  let M := maxwellian m0 u temp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  refine ⟨hg.1, fun v => ?_⟩
  have hM2q : ang v ^ (2 * q) * M v ≤ nearEnvelope (2 * q) (m0, u, temp) :=
    near_envelope_bound (by linarith) (p := (m0, u, temp)) hm0 htemp v
  have hsqrt : ang v ^ q * Real.sqrt (M v) ≤ Real.sqrt (nearEnvelope (2 * q) (m0, u, temp)) := by
    have hsq : (ang v ^ q * Real.sqrt (M v)) ^ 2 = ang v ^ (2 * q) * M v := by
      rw [mul_pow, Real.sq_sqrt (hMp v).le, ← Real.rpow_natCast (ang v ^ q) 2,
        ← Real.rpow_mul (ang_pos v).le]
      congr 2; ring
    have h1 := Real.sqrt_le_sqrt hM2q
    rw [← hsq, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg (ang_pos v).le q) (Real.sqrt_nonneg _))] at h1
    exact h1
  have hdiv : |g v| / Real.sqrt (M v) ≤ A := by
    have h1 := hg.2 v
    unfold linXWeight at h1
    have h2 : 1 ≤ ang v ^ 2 := one_le_pow₀ (one_le_ang v)
    have h3 : |g v| / Real.sqrt (M v) ≤ ang v ^ 2 / Real.sqrt (M v) * |g v| := by
      rw [div_mul_eq_mul_div, mul_comm (ang v ^ 2)]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (abs_nonneg _) h2) (Real.sqrt_nonneg _)
    exact h3.trans h1
  have heq : ang v ^ q * |g v| = (ang v ^ q * Real.sqrt (M v)) * (|g v| / Real.sqrt (M v)) := by
    have hr := (Real.sqrt_pos.mpr (hMp v)).ne'
    field_simp
  rw [heq]
  exact mul_le_mul hsqrt hdiv (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

private lemma lin_xBound_integrable
    {m0 temp A : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) (hA : 0 ≤ A)
    {g : Vec3 → ℝ} (hg : LinXBound (maxwellian m0 u temp) A g) :
    let M := maxwellian m0 u temp
    Integrable g ∧ Integrable (fun v => g v • v) ∧
    Integrable (fun v => ‖v‖ ^ 2 * g v) ∧
    Integrable (fun v => (g v / Real.sqrt (M v)) ^ 2) ∧
    Integrable (fun v => g v ^ 2 / M v) := by
  intro M
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have h7 := lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hA hg
  let B7 := Real.sqrt (nearEnvelope (2 * 7) (m0, u, temp)) * A
  have hB7 : 0 ≤ B7 := mul_nonneg (Real.sqrt_nonneg _) hA
  have hi_sq : Integrable (fun v => (g v / Real.sqrt (M v)) ^ 2) := by
    refine (nearWeight_integrable.const_mul (A ^ 2)).mono'
      ((hg.1.div hMm.sqrt).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ang v ^ 2 * |g v / Real.sqrt (M v)| ≤ A := by
      calc ang v ^ 2 * |g v / Real.sqrt (M v)|
          = linXWeight M v * |g v| := by
            unfold linXWeight
            rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr (hMp v))]
            ring
        _ ≤ A := hg.2 v
    have h2 : (ang v ^ 2 * |g v / Real.sqrt (M v)|) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (abs_nonneg _)) h1 2
    rw [mul_pow, sq_abs] at h2
    have hpos : 0 < (ang v ^ 2) ^ 2 := pow_pos (sq_pos_of_pos (ang_pos v)) 2
    have h3 : (g v / Real.sqrt (M v)) ^ 2 ≤ A ^ 2 * ((ang v ^ 2) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
      exact h2
    refine h3.trans_eq ?_
    unfold nearWeight
    rw [ang_sq]
  have hi_div : Integrable (fun v => g v ^ 2 / M v) := by
    refine hi_sq.congr (Eventually.of_forall fun v => ?_)
    dsimp only
    rw [div_pow, Real.sq_sqrt (hMp v).le]
  have hi0 : Integrable g := by
    refine (nearWeight_integrable.const_mul B7).mono' hg.1.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs]
    have h1 : |g v| ≤ |g v| * ang v ^ 2 := le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (one_le_ang v))
    exact h1.trans (near_perturbation_weight (by norm_num : (6 : ℝ) < 7) hB7 v (g v) (h7.2 v))
  have hi1 : Integrable (fun v => g v • v) := by
    refine (nearWeight_integrable.const_mul B7).mono' (hg.1.smul measurable_id).aestronglyMeasurable ?_
    filter_upwards with v
    rw [norm_smul, Real.norm_eq_abs]
    have hnv : ‖v‖ ≤ ang v ^ 2 := by rw [ang_sq]; nlinarith [sq_nonneg (‖v‖ - 1)]
    exact (mul_le_mul_of_nonneg_left hnv (abs_nonneg _)).trans
      (near_perturbation_weight (by norm_num : (6 : ℝ) < 7) hB7 v (g v) (h7.2 v))
  have hi2 : Integrable (fun v => ‖v‖ ^ 2 * g v) := by
    refine (nearWeight_integrable.const_mul B7).mono'
      ((measurable_norm.pow_const 2).mul hg.1).aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
    have hnv : ‖v‖ ^ 2 ≤ ang v ^ 2 := by rw [ang_sq]; linarith
    exact (mul_le_mul_of_nonneg_left hnv (abs_nonneg _)).trans
      (near_perturbation_weight (by norm_num : (6 : ℝ) < 7) hB7 v (g v) (h7.2 v))
  exact ⟨hi0, hi1, hi2, hi_sq, hi_div⟩

private lemma lin_K_eq_kernel
    (hZ5 : ZhuCarlemanZ5) {m0 temp A : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hA : 0 ≤ A)
    {g : Vec3 → ℝ} (hg : LinXBound (maxwellian m0 u temp) A g) (v : Vec3) :
    linOpK (maxwellian m0 u temp) g v =
      Real.sqrt (maxwellian m0 u temp v) *
        ∫ w : Vec3, gradKernel m0 temp u v w * (g w / Real.sqrt (maxwellian m0 u temp w)) := by
  obtain ⟨hi0, hi1, _, hi_sq, _⟩ := lin_xBound_integrable hm0 htemp hA hg
  exact grad_linOpK_general hZ5 m0 temp u hm0 htemp g hg.1 hi0 hi1 hi_sq v

private lemma lin_K_xBound
    (hZ5 : ZhuCarlemanZ5) {m0 temp A Ck : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hA : 0 ≤ A)
    (hrow : ∀ v : Vec3, Integrable (gradRow (gradKernel m0 temp u) v) ∧
      (∫ w : Vec3, gradRow (gradKernel m0 temp u) v w) ≤ Ck)
    {g : Vec3 → ℝ} (hg : LinXBound (maxwellian m0 u temp) A g) :
    LinXBound (maxwellian m0 u temp) (Ck * A) (linOpK (maxwellian m0 u temp) g) := by
  let M := maxwellian m0 u temp
  let k := gradKernel m0 temp u
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hkm : Measurable (Function.uncurry k) := gradKernel_measurable m0 temp u
  have heq : linOpK M g = fun v => Real.sqrt (M v) * ∫ w, k v w * (g w / Real.sqrt (M w)) :=
    funext fun v => lin_K_eq_kernel hZ5 hm0 htemp hA hg v
  have hmeas : Measurable (linOpK M g) := by
    rw [heq]
    have hprod : Measurable (fun p : Vec3 × Vec3 => k p.1 p.2 * (g p.2 / Real.sqrt (M p.2))) :=
      hkm.mul ((hg.1.div hMm.sqrt).comp measurable_snd)
    exact hMm.sqrt.mul hprod.stronglyMeasurable.integral_prod_right.measurable
  refine ⟨hmeas, fun v => ?_⟩
  rw [lin_K_eq_kernel hZ5 hm0 htemp hA hg v]
  have hcancel : linXWeight M v * |Real.sqrt (M v) * ∫ w, k v w * (g w / Real.sqrt (M w))| =
      ang v ^ 2 * |∫ w, k v w * (g w / Real.sqrt (M w))| := by
    unfold linXWeight
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (hMp v))]
    have hr := (Real.sqrt_pos.mpr (hMp v)).ne'
    field_simp
  rw [hcancel]
  have hdom (w : Vec3) :
      ang v ^ 2 * |k v w * (g w / Real.sqrt (M w))| ≤ A * gradRow k v w := by
    rw [abs_mul, abs_div, abs_of_pos (Real.sqrt_pos.mpr (hMp w))]
    have hgw : ang w ^ 2 * |g w| / Real.sqrt (M w) ≤ A := by
      simpa only [linXWeight, div_mul_eq_mul_div] using hg.2 w
    have hkw : (ang v ^ 2 / ang w ^ 2) * |k v w| ≤ gradRow k v w := by
      unfold gradRow gradSize
      have h1 : ang v ^ 2 / ang w ^ 2 ≤ 1 + ang v ^ 2 / ang w ^ 2 := by linarith
      have h2 : 1 ≤ 1 + ‖v‖ + ‖w‖ + |k v w| := by linarith [norm_nonneg v, norm_nonneg w, abs_nonneg (k v w)]
      calc (ang v ^ 2 / ang w ^ 2) * |k v w|
          ≤ (1 + ang v ^ 2 / ang w ^ 2) * |k v w| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
        _ ≤ (1 + ang v ^ 2 / ang w ^ 2) * |k v w| * (1 + ‖v‖ + ‖w‖ + |k v w|) :=
            le_mul_of_one_le_right (mul_nonneg (by positivity) (abs_nonneg _)) h2
    have haw : 0 < ang w ^ 2 := sq_pos_of_pos (ang_pos w)
    calc ang v ^ 2 * (|k v w| * (|g w| / Real.sqrt (M w)))
        = ((ang v ^ 2 / ang w ^ 2) * |k v w|) * (ang w ^ 2 * |g w| / Real.sqrt (M w)) := by
          have haw0 : ang w ≠ 0 := (ang_pos w).ne'
          have hsq0 : Real.sqrt (M w) ≠ 0 := (Real.sqrt_pos.mpr (hMp w)).ne'
          field_simp
      _ ≤ gradRow k v w * A :=
          mul_le_mul hkw hgw (by positivity) (by unfold gradRow gradSize; positivity)
      _ = A * gradRow k v w := mul_comm _ _
  have hint : Integrable (fun w => k v w * (g w / Real.sqrt (M w))) := by
    obtain ⟨_, _, _, hi_sq, _⟩ := lin_xBound_integrable hm0 htemp hA hg
    exact grad_row_mul_integrable k hkm (grad_row_estimate m0 temp u hm0 htemp)
      (fun w => g w / Real.sqrt (M w)) (hg.1.div hMm.sqrt) hi_sq v
  calc ang v ^ 2 * |∫ w, k v w * (g w / Real.sqrt (M w))|
      ≤ ang v ^ 2 * ∫ w, |k v w * (g w / Real.sqrt (M w))| :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (sq_nonneg _)
    _ = ∫ w, ang v ^ 2 * |k v w * (g w / Real.sqrt (M w))| := (integral_const_mul _ _).symm
    _ ≤ ∫ w, A * gradRow k v w := integral_mono (hint.abs.const_mul _) ((hrow v).1.const_mul A) hdom
    _ = A * ∫ w, gradRow k v w := integral_const_mul _ _
    _ ≤ A * Ck := mul_le_mul_of_nonneg_left (hrow v).2 hA
    _ = Ck * A := mul_comm _ _

private lemma lin_K_add
    (hZ5 : ZhuCarlemanZ5) {m0 temp A B : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f g : Vec3 → ℝ} (hf : LinXBound (maxwellian m0 u temp) A f)
    (hg : LinXBound (maxwellian m0 u temp) B g) (v : Vec3) :
    linOpK (maxwellian m0 u temp) (fun w => f w + g w) v =
      linOpK (maxwellian m0 u temp) f v + linOpK (maxwellian m0 u temp) g v := by
  let M := maxwellian m0 u temp
  let k := gradKernel m0 temp u
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hfg : LinXBound M (A + B) (fun w => f w + g w) := by
    refine ⟨hf.1.add hg.1, fun w => ?_⟩
    calc linXWeight M w * |f w + g w|
        ≤ linXWeight M w * (|f w| + |g w|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (linXWeight_pos (maxwellian_pos hm0 htemp u w)).le
      _ = linXWeight M w * |f w| + linXWeight M w * |g w| := mul_add _ _ _
      _ ≤ A + B := add_le_add (hf.2 w) (hg.2 w)
  rw [lin_K_eq_kernel hZ5 hm0 htemp (add_nonneg hA hB) hfg v,
    lin_K_eq_kernel hZ5 hm0 htemp hA hf v, lin_K_eq_kernel hZ5 hm0 htemp hB hg v, ← mul_add]
  congr 1
  obtain ⟨_, _, _, hfi, _⟩ := lin_xBound_integrable hm0 htemp hA hf
  obtain ⟨_, _, _, hgi, _⟩ := lin_xBound_integrable hm0 htemp hB hg
  have h1 := grad_row_mul_integrable k (gradKernel_measurable m0 temp u)
    (grad_row_estimate m0 temp u hm0 htemp) (fun w => f w / Real.sqrt (M w)) (hf.1.div hMm.sqrt) hfi v
  have h2 := grad_row_mul_integrable k (gradKernel_measurable m0 temp u)
    (grad_row_estimate m0 temp u hm0 htemp) (fun w => g w / Real.sqrt (M w)) (hg.1.div hMm.sqrt) hgi v
  rw [← integral_add h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun w => by ring)

private lemma lin_K_sub
    (hZ5 : ZhuCarlemanZ5) {m0 temp A B : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f g : Vec3 → ℝ} (hf : LinXBound (maxwellian m0 u temp) A f)
    (hg : LinXBound (maxwellian m0 u temp) B g) (v : Vec3) :
    linOpK (maxwellian m0 u temp) (fun w => f w - g w) v =
      linOpK (maxwellian m0 u temp) f v - linOpK (maxwellian m0 u temp) g v := by
  let M := maxwellian m0 u temp
  have hneg : LinXBound M B (fun w => -g w) := ⟨hg.1.neg, fun w => by simpa [abs_neg] using hg.2 w⟩
  have hsum := lin_K_add hZ5 hm0 htemp hA hB hf hneg v
  have hnegK : linOpK M (fun w => -g w) v = -linOpK M g v := by
    rw [lin_K_eq_kernel hZ5 hm0 htemp hB hneg v, lin_K_eq_kernel hZ5 hm0 htemp hB hg v]
    have heq : (fun w => gradKernel m0 temp u v w * (-g w / Real.sqrt (M w))) =
        fun w => -(gradKernel m0 temp u v w * (g w / Real.sqrt (M w))) := by funext w; ring
    rw [heq, integral_neg, mul_neg]
  rw [hnegK] at hsum
  simpa only [sub_eq_add_neg] using hsum

private lemma lin_K_meas_phase
    (hZ5 : ZhuCarlemanZ5) {m0 temp : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp)
    {f : ℝ → NearPhase → ℝ} (hf : Measurable (Function.uncurry f))
    (hbd : ∀ t x, ∃ A ≥ 0, LinXBound (maxwellian m0 u temp) A (fun w => f t (x, w))) :
    Measurable (fun p : ℝ × NearPhase =>
      linOpK (maxwellian m0 u temp) (fun w => f p.1 (p.2.1, w)) p.2.2) := by
  let M := maxwellian m0 u temp
  let k := gradKernel m0 temp u
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hkm : Measurable (Function.uncurry k) := gradKernel_measurable m0 temp u
  have heq : (fun p : ℝ × NearPhase => linOpK M (fun w => f p.1 (p.2.1, w)) p.2.2) =
      fun p => Real.sqrt (M p.2.2) *
        ∫ w : Vec3, k p.2.2 w * (f p.1 (p.2.1, w) / Real.sqrt (M w)) := by
    funext p
    obtain ⟨A, hA, hbx⟩ := hbd p.1 p.2.1
    exact lin_K_eq_kernel hZ5 hm0 htemp hA hbx p.2.2
  rw [heq]
  have hprod : Measurable (fun q : (ℝ × NearPhase) × Vec3 =>
      k q.1.2.2 q.2 * (f q.1.1 (q.1.2.1, q.2) / Real.sqrt (M q.2))) :=
    (hkm.comp (measurable_fst.snd.snd.prodMk measurable_snd)).mul
      ((hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk measurable_snd))).div
        (hMm.sqrt.comp measurable_snd))
  exact (hMm.sqrt.comp measurable_snd.snd).mul hprod.stronglyMeasurable.integral_prod_right.measurable

private lemma lin_two_Qbilin_eq_L (M g : Vec3 → ℝ) (v : Vec3) :
    2 * Qbilin M g v = linOpL M g v := by
  unfold Qbilin linOpL linOpK
  rw [near_Qplus_symm M g v]
  ring

private lemma lin_integral_mul_L_eq_zero
    {q m0 temp A : ℝ} {u : Vec3}
    (hq : 6 < q) (hm0 : 0 < m0) (htemp : 0 < temp) (hA : 0 ≤ A)
    {g : Vec3 → ℝ} (hg : NearVBound q A g)
    (ψ : Vec3 → ℝ) (hψm : Measurable ψ) (hψb : ∀ v, |ψ v| ≤ ang v ^ 2)
    (hψinv : ∀ v w : Vec3, ∀ σ : Sphere2,
      ψ v + ψ w = ψ (vPost v w σ.1) + ψ (wPost v w σ.1)) :
    Integrable (fun v => ψ v * linOpL (maxwellian m0 u temp) g v) ∧
      (∫ v : Vec3, ψ v * linOpL (maxwellian m0 u temp) g v) = 0 := by
  let M := maxwellian m0 u temp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  let KM := nearEnvelope q (m0, u, temp)
  have hKM : 0 ≤ KM := (mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp) (Real.exp_pos _)).le
  have hM : NearVBound q KM M := by
    refine ⟨hMm, fun v => ?_⟩
    rw [abs_of_pos (hMp v)]
    exact near_envelope_bound (by linarith) (p := (m0, u, temp)) hm0 htemp v
  -- Helper for nonnegative `h` with `NearVBound q A h`: `linOpL M h = Q(M+h) - Q(M) - Q(h)`
  have hnonneg_case : ∀ (h : Vec3 → ℝ), NearVBound q A h → (∀ v, 0 ≤ h v) →
      Integrable (fun v => ψ v * linOpL M h v) ∧ (∫ v, ψ v * linOpL M h v) = 0 := by
    intro h hh hnn
    have hMh : NearVBound q (KM + A) (fun v => M v + h v) := near_vbound_add hM hh
    have hQ_zero : ∀ (F : Vec3 → ℝ) (C : ℝ), 0 ≤ C → NearVBound q C F → (∀ v, 0 ≤ F v) →
        Integrable (fun v => ψ v * Q F v) ∧ (∫ v, ψ v * Q F v) = 0 := by
      intro F C hC hF hFnn
      have hsup : weightedSupENNVel q F ≤ ENNReal.ofReal C :=
        essSup_le_of_ae_le _ (Eventually.of_forall fun v => ENNReal.ofReal_le_ofReal (hF.2 v))
      have hqtr := integral_mul_Q_eq_quarter hq hC zero_le_one hF.1 hψm hFnn hsup
        (fun v => by simpa only [one_mul] using hψb v)
      refine ⟨hqtr.1, ?_⟩
      rw [hqtr.2.2]
      have hz : (∫ q' : (Vec3 × Vec3) × Sphere2,
          ‖q'.1.1 - q'.1.2‖ *
            (ψ q'.1.1 + ψ q'.1.2 - ψ (vPost q'.1.1 q'.1.2 q'.2.1) - ψ (wPost q'.1.1 q'.1.2 q'.2.1)) *
            (F (vPost q'.1.1 q'.1.2 q'.2.1) * F (wPost q'.1.1 q'.1.2 q'.2.1) - F q'.1.1 * F q'.1.2)
          ∂collMeasure) = 0 := by
        refine integral_eq_zero_of_ae (Eventually.of_forall fun q' => ?_)
        have hinv := hψinv q'.1.1 q'.1.2 q'.2
        have hsub : ψ q'.1.1 + ψ q'.1.2 - ψ (vPost q'.1.1 q'.1.2 q'.2.1) -
            ψ (wPost q'.1.1 q'.1.2 q'.2.1) = 0 := by linarith
        dsimp only
        rw [hsub, mul_zero, zero_mul]
        rfl
      rw [hz, mul_zero]
    have h1 := hQ_zero (fun v => M v + h v) (KM + A) (add_nonneg hKM hA) hMh
      (fun v => add_nonneg (hMp v).le (hnn v))
    have h2 := hQ_zero M KM hKM hM (fun v => (hMp v).le)
    have h3 := hQ_zero h A hA hh hnn
    have hpt (v : Vec3) : linOpL M h v = Q (fun w => M w + h w) v - Q M v - Q h v := by
      have hi1 := near_kernel_integral hq (add_nonneg hKM hA) (add_nonneg hKM hA) hMh hMh (-1) v
      have hi2 := near_kernel_integral hq hKM hKM hM hM (-1) v
      have hi3 := near_kernel_integral hq hA hA hh hh (-1) v
      have hi4 := near_kernel_integral hq hKM hA hM hh (-1) v
      have hi5 := near_kernel_integral hq hA hKM hh hM (-1) v
      have hid : (fun z => nearKernel (-1) v (fun w => M w + h w) (fun w => M w + h w) z -
          nearKernel (-1) v M M z - nearKernel (-1) v h h z) =
          fun z => nearKernel (-1) v M h z + nearKernel (-1) v h M z := by
        funext z; unfold nearKernel; ring
      have hint : (∫ z, (nearKernel (-1) v (fun w => M w + h w) (fun w => M w + h w) z -
          nearKernel (-1) v M M z - nearKernel (-1) v h h z) ∂nearPairMeasure) =
          ∫ z, (nearKernel (-1) v M h z + nearKernel (-1) v h M z) ∂nearPairMeasure := by rw [hid]
      have h12 : Integrable (fun z => nearKernel (-1) v (fun w => M w + h w) (fun w => M w + h w) z -
          nearKernel (-1) v M M z) nearPairMeasure := hi1.1.sub hi2.1
      rw [integral_sub h12 hi3.1, integral_sub hi1.1 hi2.1,
        integral_add hi4.1 hi5.1, hi1.2, hi2.2, hi3.2, hi4.2, hi5.2] at hint
      have hsym := near_Qplus_symm M h v
      unfold linOpL linOpK Q
      linarith
    have heq : (fun v => ψ v * linOpL M h v) =
        fun v => ψ v * Q (fun w => M w + h w) v - ψ v * Q M v - ψ v * Q h v := by
      funext v; rw [hpt v]; ring
    rw [heq]
    have h12i : Integrable (fun v => ψ v * Q (fun w => M w + h w) v - ψ v * Q M v) := h1.1.sub h2.1
    refine ⟨h12i.sub h3.1, ?_⟩
    rw [integral_sub h12i h3.1, integral_sub h1.1 h2.1, h1.2, h2.2, h3.2]
    ring
  -- Split `g = g_+ - g_-`
  let gp : Vec3 → ℝ := fun v => max (g v) 0
  let gm : Vec3 → ℝ := fun v => max (-g v) 0
  have hgp : NearVBound q A gp := ⟨hg.1.max measurable_const, fun v => by
    have hle : |gp v| ≤ |g v| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (ang_pos v).le _)).trans (hg.2 v)⟩
  have hgm : NearVBound q A gm := ⟨hg.1.neg.max measurable_const, fun v => by
    have hle : |gm v| ≤ |g v| := by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg (ang_pos v).le _)).trans (hg.2 v)⟩
  have hp := hnonneg_case gp hgp (fun v => le_max_right _ _)
  have hm := hnonneg_case gm hgm (fun v => le_max_right _ _)
  have hsub (v : Vec3) : linOpL M g v = linOpL M gp v - linOpL M gm v := by
    have hg_eq : g = fun w => gp w - gm w := by
      funext w; unfold gp gm
      rcases le_total 0 (g w) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
    have hi1 := near_kernel_integral hq hKM hA hM hgp 0 v
    have hi2 := near_kernel_integral hq hKM hA hM hgm 0 v
    have hi3 := near_kernel_integral hq hKM hA hM hg 0 v
    simp only [zero_mul, add_zero] at hi1 hi2 hi3
    have hQp : Qplus M g v = Qplus M gp v - Qplus M gm v := by
      rw [← hi3.2, ← hi1.2, ← hi2.2, ← integral_sub hi1.1 hi2.1]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      unfold nearKernel
      have h1 : g (wPost v z.1 z.2.1) = gp (wPost v z.1 z.2.1) - gm (wPost v z.1 z.2.1) :=
        congrFun hg_eq _
      rw [h1]; ring
    have hνg : nu g v = nu gp v - nu gm v := by
      unfold nu
      rw [← integral_sub (near_frequency_integrable hq hA hgp v)
        (near_frequency_integrable hq hA hgm v)]
      refine integral_congr_ae (Eventually.of_forall fun w => ?_)
      dsimp only
      have h1 : g w = gp w - gm w := congrFun hg_eq w
      rw [h1]; ring
    have hgv : g v = gp v - gm v := congrFun hg_eq v
    unfold linOpL linOpK
    rw [hQp, hνg, hgv]; ring
  have heq : (fun v => ψ v * linOpL M g v) = fun v => ψ v * linOpL M gp v - ψ v * linOpL M gm v := by
    funext v; rw [hsub v]; ring
  rw [heq]
  refine ⟨hp.1.sub hm.1, ?_⟩
  rw [integral_sub hp.1 hm.1, hp.2, hm.2, sub_self]

private def LinXDist (M : Vec3 → ℝ) (L A : ℝ) (f g : ℝ → NearPhase → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ z, linXWeight M z.2 * |f t z - g t z| ≤ A * Real.exp (L * t)

private def LinXTube (M : Vec3 → ℝ) (L A : ℝ) (f : ℝ → NearPhase → ℝ) : Prop :=
  Measurable (Function.uncurry f) ∧
  (∀ t < 0, ∀ z, f t z = 0) ∧
  LinXDist M L A f (fun _ _ => 0)

set_option maxHeartbeats 1400000 in
private lemma lin_picard_fixed
    {M : Vec3 → ℝ} (hMp : ∀ v, 0 < M v) {L A : ℝ} (hA : 0 ≤ A)
    (Φ : (ℝ → NearPhase → ℝ) → ℝ → NearPhase → ℝ)
    (hmap : ∀ f, LinXTube M L A f → LinXTube M L A (Φ f))
    (hcontract : ∀ f g, LinXTube M L A f → LinXTube M L A g →
      ∀ B : ℝ, 0 ≤ B → LinXDist M L B f g →
        LinXDist M L ((1 / 2 : ℝ) * B) (Φ f) (Φ g)) :
    ∃ f, LinXTube M L A f ∧ Φ f = f := by
  let u : ℕ → ℝ → NearPhase → ℝ := Nat.rec (fun _ _ => 0) (fun _ f => Φ f)
  have hu (n : ℕ) : LinXTube M L A (u n) := by
    induction n with
    | zero =>
      refine ⟨measurable_const, fun _ _ _ => rfl, fun t _ z => ?_⟩
      change linXWeight M z.2 * |(0 : ℝ) - 0| ≤ A * Real.exp (L * t)
      simp only [sub_self, abs_zero, mul_zero]
      exact mul_nonneg hA (Real.exp_pos (L * t)).le
    | succ n ih => exact hmap _ ih
  let D : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n * A
  have hD (n : ℕ) : 0 ≤ D n := mul_nonneg (by positivity) hA
  have hD0 : Tendsto D atTop (𝓝 0) := by
    simpa only [D, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const A
  have hpair (n k : ℕ) : LinXDist M L (D n) (u (k + n)) (u n) := by
    induction n with
    | zero =>
      change LinXDist M L ((1 / 2 : ℝ) ^ 0 * A) (u k) (fun _ _ => 0)
      rw [pow_zero, one_mul]
      exact (hu k).2.2
    | succ n ih =>
      have he : D (n + 1) = (1 / 2 : ℝ) * D n := by unfold D; rw [pow_succ]; ring
      rw [he, Nat.add_succ]
      exact hcontract _ _ (hu (k + n)) (hu n) _ (hD n) ih
  have htail (n m : ℕ) (hnm : n ≤ m) : LinXDist M L (D n) (u m) (u n) := by
    simpa only [Nat.sub_add_cancel hnm] using hpair n (m - n)
  have hc (t : ℝ) (z : NearPhase) : CauchySeq (fun n => u n t z) := by
    by_cases ht : 0 ≤ t
    · have hw : 0 < linXWeight M z.2 := linXWeight_pos (hMp z.2)
      have hlim : Tendsto (fun n => D n * Real.exp (L * t)) atTop (𝓝 0) := by
        simpa only [zero_mul] using hD0.mul_const (Real.exp (L * t))
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨n, hn⟩ := eventually_atTop.mp
        (hlim.eventually (gt_mem_nhds (mul_pos hw (half_pos hε))))
      have hclose (m : ℕ) (hm : n ≤ m) : dist (u m t z) (u n t z) < ε / 2 := by
        rw [Real.dist_eq]
        apply lt_of_mul_lt_mul_left _ hw.le
        exact lt_of_le_of_lt (htail n m hm t ht z) (hn n le_rfl)
      refine ⟨n, fun i hi j hj => ?_⟩
      calc dist (u i t z) (u j t z)
          ≤ dist (u i t z) (u n t z) + dist (u n t z) (u j t z) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := by
            rw [dist_comm (u n t z) (u j t z)]
            exact add_lt_add (hclose i hi) (hclose j hj)
        _ = ε := add_halves ε
    · push Not at ht
      have hconst : (fun n => u n t z) = fun _ => 0 := funext fun n => (hu n).2.1 t ht z
      rw [hconst]; exact cauchySeq_const 0
  choose f hf using fun t z => cauchySeq_tendsto_of_complete (hc t z)
  have hfm : Measurable (Function.uncurry f) :=
    measurable_of_tendsto_metrizable (f := fun n => Function.uncurry (u n))
      (fun n => (hu n).1) (tendsto_pi_nhds.mpr fun p => hf p.1 p.2)
  have hdist_lim : ∀ {B : ℝ} {h : ℝ → NearPhase → ℝ},
      (∀ᶠ n in atTop, LinXDist M L B (u n) h) → LinXDist M L B f h := by
    intro B h hb t ht z
    have hlim := ((hf t z).sub_const (h t z)).abs.const_mul (linXWeight M z.2)
    exact le_of_tendsto hlim (hb.mono fun n hn => hn t ht z)
  have hft : LinXTube M L A f := by
    refine ⟨hfm, fun t ht z => ?_, hdist_lim (Eventually.of_forall fun n => (hu n).2.2)⟩
    have hconst : (fun n => u n t z) = fun _ => 0 := funext fun n => (hu n).2.1 t ht z
    have hlim := hf t z
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hfu (n : ℕ) : LinXDist M L (D n) f (u n) :=
    hdist_lim ((eventually_ge_atTop n).mono fun m hm => htail n m hm)
  refine ⟨f, hft, ?_⟩
  funext t z
  by_cases ht : 0 ≤ t
  · have hlim : Tendsto (fun n => (1 / 2 : ℝ) * D n * Real.exp (L * t)) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hD0.const_mul (1 / 2 : ℝ)).mul_const (Real.exp (L * t))
    have hs : Tendsto (fun n => u (n + 1) t z) atTop (𝓝 (f t z)) :=
      (hf t z).comp (tendsto_add_atTop_nat 1)
    have hl : Tendsto (fun n => linXWeight M z.2 * |Φ f t z - u (n + 1) t z|)
        atTop (𝓝 (linXWeight M z.2 * |Φ f t z - f t z|)) :=
      ((tendsto_const_nhds.sub hs).abs).const_mul _
    have hz : linXWeight M z.2 * |Φ f t z - f t z| ≤ 0 :=
      le_of_tendsto_of_tendsto hl hlim (Eventually.of_forall fun n =>
        hcontract f (u n) hft (hu n) _ (hD n) (hfu n) t ht z)
    have hw : 0 < linXWeight M z.2 := linXWeight_pos (hMp z.2)
    have hh : |Φ f t z - f t z| ≤ 0 :=
      le_of_mul_le_mul_left (by rw [mul_zero]; exact hz) hw
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hh (abs_nonneg _)))
  · push Not at ht
    rw [(hmap f hft).2.1 t ht z, hft.2.1 t ht z]

private lemma lin_duh_integrable
    {D L C t : ℝ} (ht : 0 ≤ t) {P : ℝ → ℝ}
    (hPm : Measurable P) (hPbd : ∀ s ∈ Icc (0 : ℝ) t, |P s| ≤ C * Real.exp (L * s)) :
    IntegrableOn (nearAccum D P) (Ioc (0 : ℝ) t) volume := by
  have hcont : Continuous (fun s : ℝ => max C 0 * Real.exp ((D + L) * s)) := by fun_prop
  refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
    ((show Measurable (fun s => Real.exp (D * s)) by fun_prop).mul hPm).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  unfold nearAccum
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := hPbd s ⟨hs.1.le, hs.2⟩
  calc Real.exp (D * s) * |P s|
      ≤ Real.exp (D * s) * (C * Real.exp (L * s)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ ≤ Real.exp (D * s) * (max C 0 * Real.exp (L * s)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = max C 0 * (Real.exp (D * s) * Real.exp (L * s)) := by ring
    _ = max C 0 * Real.exp ((D + L) * s) := by rw [← Real.exp_add]; congr 2; ring

private lemma lin_char_to_duh
    {D a T : ℝ} (hT : 0 ≤ T) {y P : ℝ → ℝ}
    (hP : IntervalIntegrable P volume 0 T)
    (hy : ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => P s - D * y s) volume 0 t ∧
      y t = a + ∫ s in (0 : ℝ)..t, (P s - D * y s)) :
    ∀ t ∈ Icc (0 : ℝ) T, y t = nearDuh D a P t := by
  intro t ht
  have hy_sub : IntervalIntegrable (fun s => P s - D * y s) volume 0 t := (hy t ht).1
  let e : ℝ → ℝ := fun s => Real.exp (D * s)
  let e' : ℝ → ℝ := fun s => D * Real.exp (D * s)
  have he' : IntervalIntegrable e' volume 0 t :=
    (show Continuous e' by unfold e'; fun_prop).intervalIntegrable _ _
  have he0 : e 0 = 1 := by simp [e]
  have hy0 : y 0 = a := by simpa using (hy 0 ⟨le_rfl, hT⟩).2
  have he_ac (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) t) : e s = e 0 + ∫ r in (0 : ℝ)..s, e' r := by
    rw [he0]; unfold e e'; rw [near_exp_integral]; ring
  have hy_ac (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) :
      y s = y 0 + ∫ r in (0 : ℝ)..s, (P r - D * y r) := by
    rw [hy0]; exact (hy s ⟨hs.1, hs.2.trans ht.2⟩).2
  have hp := ac_prod_sub_eq_integral ht.1 hy_sub he' hy_ac he_ac
  have hcomb (s : ℝ) : (P s - D * y s) * e s + y s * e' s = nearAccum D P s := by
    unfold e e' nearAccum; ring
  simp_rw [hcomb] at hp
  rw [hy0, he0, mul_one] at hp
  have he_cancel : Real.exp (-D * t) * e t = 1 := by
    unfold e; rw [← Real.exp_add, show -D * t + D * t = 0 by ring, Real.exp_zero]
  unfold nearDuh
  rw [← intervalIntegral.integral_of_le ht.1]
  have h1 : y t * e t = a + ∫ s in (0 : ℝ)..t, nearAccum D P s := by linarith
  calc y t = (Real.exp (-D * t) * e t) * y t := by rw [he_cancel, one_mul]
    _ = Real.exp (-D * t) * (y t * e t) := by ring
    _ = Real.exp (-D * t) * (a + ∫ s in (0 : ℝ)..t, nearAccum D P s) := by rw [h1]

private lemma lin_shift_arg_meas_1 :
    Measurable (fun p : (ℝ × NearPhase) × ℝ =>
      (p.2, ((shift3D (p.2 - p.1.1) p.1.2).1, p.1.2.2))) :=
  measurable_snd.prodMk
    ((measurable_fst.comp (near_shift3D_meas.comp
      ((measurable_snd.sub measurable_fst.fst).prodMk measurable_fst.snd))).prodMk
      measurable_fst.snd.snd)

private lemma lin_shift_arg_meas_2 (t : ℝ) (z : NearPhase) :
    Measurable (fun s : ℝ => (s, ((shift3D (s - t) z).1, z.2))) :=
  measurable_id.prodMk
    ((measurable_fst.comp (near_shift3D_meas.comp
      ((measurable_id.sub measurable_const).prodMk measurable_const))).prodMk measurable_const)

private lemma lin_shift_arg_meas_3 (z : NearPhase) :
    Measurable (fun s : ℝ => (s, ((shift3D s z).1, z.2))) :=
  measurable_id.prodMk
    ((measurable_fst.comp (near_shift3D_meas.comp
      (measurable_id.prodMk measurable_const))).prodMk measurable_const)

private lemma lin_shift_arg_meas_4 :
    Measurable (fun p : NearPhase × ℝ => (p.2, ((shift3D p.2 p.1).1, p.1.2))) :=
  measurable_snd.prodMk
    ((measurable_fst.comp (near_shift3D_meas.comp
      (measurable_snd.prodMk measurable_fst))).prodMk measurable_fst.snd)

set_option maxHeartbeats 1600000 in
private lemma lin_mild_unique
    (hZ5 : ZhuCarlemanZ5) {m0 temp T B : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hT : 0 ≤ T) (hB : 0 ≤ B)
    {f1 f2 : ℝ → NearPhase → ℝ}
    (hf1m : Measurable (Function.uncurry f1)) (hf2m : Measurable (Function.uncurry f2))
    (hf1b : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |f1 t z| ≤ B)
    (hf2b : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |f2 t z| ≤ B)
    (h0 : f1 0 = f2 0)
    (hch1 : ∀ z : NearPhase, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => linOpL (maxwellian m0 u temp) (fun w => f1 s ((shift3D s z).1, w)) z.2) volume 0 t ∧
      f1 t (shift3D t z) =
        f1 0 z + ∫ s in (0 : ℝ)..t, linOpL (maxwellian m0 u temp) (fun w => f1 s ((shift3D s z).1, w)) z.2)
    (hch2 : ∀ z : NearPhase, ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => linOpL (maxwellian m0 u temp) (fun w => f2 s ((shift3D s z).1, w)) z.2) volume 0 t ∧
      f2 t (shift3D t z) =
        f2 0 z + ∫ s in (0 : ℝ)..t, linOpL (maxwellian m0 u temp) (fun w => f2 s ((shift3D s z).1, w)) z.2) :
    ∀ t ∈ Icc (0 : ℝ) T, f1 t = f2 t := by
  let M := maxwellian m0 u temp
  obtain ⟨Ck, hCk, hrow⟩ := grad_row_estimate m0 temp u hm0 htemp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hνnn (v : Vec3) : 0 ≤ nu M v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hMp w).le
  let Llin : ℝ := 2 * Ck + 1
  have hLlin : 0 < Llin := by unfold Llin; positivity
  let wT : ℝ → NearPhase → ℝ := fun t z => if t ∈ Icc (0 : ℝ) T then f1 t z - f2 t z else 0
  have hwTm : Measurable (Function.uncurry wT) :=
    Measurable.ite ((measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) T)).preimage measurable_fst)
      (hf1m.sub hf2m) measurable_const
  have hwTb (t : ℝ) (z : NearPhase) : linXWeight M z.2 * |wT t z| ≤ 2 * B := by
    by_cases ht : t ∈ Icc (0 : ℝ) T
    · simp only [wT, if_pos ht]
      calc linXWeight M z.2 * |f1 t z - f2 t z|
          ≤ linXWeight M z.2 * (|f1 t z| + |f2 t z|) :=
            mul_le_mul_of_nonneg_left (abs_sub _ _) (linXWeight_pos (hMp z.2)).le
        _ = linXWeight M z.2 * |f1 t z| + linXWeight M z.2 * |f2 t z| := mul_add _ _ _
        _ ≤ B + B := add_le_add (hf1b t ht z) (hf2b t ht z)
        _ = 2 * B := by ring
    · simp only [wT, if_neg ht, abs_zero, mul_zero]; positivity
  have hKwTm : Measurable (fun p : ℝ × NearPhase =>
      linOpK M (fun u' => wT p.1 (p.2.1, u')) p.2.2) :=
    lin_K_meas_phase hZ5 hm0 htemp hwTm fun s x =>
      ⟨2 * B, by positivity,
        hwTm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
        fun v => hwTb s (x, v)⟩
  have hwT_duh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) (z : NearPhase) :
      wT t z = nearDuh (nu M z.2) 0
        (fun s => linOpK M (fun u' => wT s ((shift3D (s - t) z).1, u')) z.2) t := by
    let z0 := shift3D (-t) z
    have hz0_sh (s : ℝ) : shift3D s z0 = shift3D (s - t) z := by
      unfold z0; rw [near_shift_add]; congr 1; ring
    have hz0_t : shift3D t z0 = z := by rw [hz0_sh t, sub_self, near_shift_zero]
    let P : ℝ → ℝ := fun s => linOpK M (fun u' => wT s ((shift3D s z0).1, u')) z.2
    let y : ℝ → ℝ := fun s => wT s (shift3D s z0)
    have hPm : Measurable P := by
      change Measurable ((fun p : ℝ × NearPhase => linOpK M (fun u' => wT p.1 (p.2.1, u')) p.2.2) ∘
        (fun s : ℝ => (s, ((shift3D s z0).1, z.2))))
      exact hKwTm.comp (lin_shift_arg_meas_3 z0)
    have hP_int : IntervalIntegrable P volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
      refine (integrableOn_const (C := Ck * (2 * B) / linXWeight M z.2)
        (by simp)).mono' hPm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      rw [Real.norm_eq_abs]
      have hslice : LinXBound M (2 * B) (fun u' => wT s ((shift3D s z0).1, u')) :=
        ⟨hwTm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
          fun u' => hwTb s ((shift3D s z0).1, u')⟩
      have hkb := (lin_K_xBound hZ5 hm0 htemp (by positivity) hrow hslice).2 z.2
      have hw := linXWeight_pos (hMp z.2)
      rw [le_div_iff₀ hw, mul_comm]
      exact hkb
    have hy_char : ∀ r ∈ Icc (0 : ℝ) T,
        IntervalIntegrable (fun s => P s - nu M z.2 * y s) volume 0 r ∧
        y r = 0 + ∫ s in (0 : ℝ)..r, (P s - nu M z.2 * y s) := by
      intro r hr
      have h1 := hch1 z0 r hr
      have h2 := hch2 z0 r hr
      have hLsub (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) :
          linOpL M (fun u' => f1 s ((shift3D s z0).1, u')) z.2 -
          linOpL M (fun u' => f2 s ((shift3D s z0).1, u')) z.2 = P s - nu M z.2 * y s := by
        have hfs : LinXBound M B (fun u' => f1 s ((shift3D s z0).1, u')) :=
          ⟨hf1m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
            fun u' => hf1b s hs ((shift3D s z0).1, u')⟩
        have hgs : LinXBound M B (fun u' => f2 s ((shift3D s z0).1, u')) :=
          ⟨hf2m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
            fun u' => hf2b s hs ((shift3D s z0).1, u')⟩
        have hKe := lin_K_sub hZ5 hm0 htemp hB hB hfs hgs z.2
        have hweq : (fun u' => wT s ((shift3D s z0).1, u')) =
            fun u' => f1 s ((shift3D s z0).1, u') - f2 s ((shift3D s z0).1, u') := by
          funext u'; simp only [wT, if_pos hs]
        have hsh_pair : ((shift3D s z0).1, z.2) = shift3D s z0 := rfl
        unfold P y
        rw [hweq, hKe]
        simp only [wT, if_pos hs, linOpL, hsh_pair]
        ring
      have hcongr_int : IntervalIntegrable (fun s => P s - nu M z.2 * y s) volume 0 r := by
        refine (h1.1.sub h2.1).congr fun s hs => ?_
        rw [uIoc_of_le hr.1] at hs
        exact hLsub s ⟨hs.1.le, hs.2.trans hr.2⟩
      refine ⟨hcongr_int, ?_⟩
      have hint_eq : (∫ s in (0 : ℝ)..r, (P s - nu M z.2 * y s)) =
          (∫ s in (0 : ℝ)..r, linOpL M (fun u' => f1 s ((shift3D s z0).1, u')) z.2) -
          (∫ s in (0 : ℝ)..r, linOpL M (fun u' => f2 s ((shift3D s z0).1, u')) z.2) := by
        have h1i : IntervalIntegrable (fun s => linOpL M (fun u' => f1 s ((shift3D s z0).1, u')) z.2) volume 0 r := h1.1
        have h2i : IntervalIntegrable (fun s => linOpL M (fun u' => f2 s ((shift3D s z0).1, u')) z.2) volume 0 r := h2.1
        rw [← intervalIntegral.integral_sub h1i h2i,
          intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs =>
          (hLsub s ⟨hs.1.le, hs.2.trans hr.2⟩).symm
      rw [zero_add, hint_eq]
      have hf0z : f1 0 z0 = f2 0 z0 := congrFun h0 z0
      change wT r (shift3D r z0) = _
      simp only [wT, if_pos hr]
      have he1 : f1 r (shift3D r z0) =
          f1 0 z0 + ∫ s in (0 : ℝ)..r, linOpL M (fun u' => f1 s ((shift3D s z0).1, u')) z.2 := h1.2
      have he2 : f2 r (shift3D r z0) =
          f2 0 z0 + ∫ s in (0 : ℝ)..r, linOpL M (fun u' => f2 s ((shift3D s z0).1, u')) z.2 := h2.2
      linarith
    have hduh_eq := lin_char_to_duh hT hP_int hy_char t ht
    change wT t (shift3D t z0) = nearDuh (nu M z.2) 0 P t at hduh_eq
    rw [hz0_t] at hduh_eq
    rw [hduh_eq]
    unfold nearDuh
    congr 1; congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    unfold nearAccum P
    rw [hz0_sh s]
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) T, ∀ z : NearPhase,
      linXWeight M z.2 * |wT t z| ≤ (1 / 2 : ℝ) ^ n * (2 * B) * Real.exp (Llin * t) := by
    intro n
    induction n with
    | zero =>
      intro t ht z
      rw [pow_zero, one_mul]
      have hexp : 1 ≤ Real.exp (Llin * t) := Real.one_le_exp (mul_nonneg hLlin.le ht.1)
      exact (hwTb t z).trans (le_mul_of_one_le_right (by positivity) hexp)
    | succ n ih =>
      intro t ht z
      have h0 : nearDuh (nu M z.2) 0 (fun _ => 0) t = 0 := by simp [nearDuh, nearAccum]
      rw [show wT t z = wT t z - nearDuh (nu M z.2) 0 (fun _ => 0) t by rw [h0, sub_zero], hwT_duh t ht z]
      have hP_int_t : IntegrableOn (nearAccum (nu M z.2)
          (fun s => linOpK M (fun u' => wT s ((shift3D (s - t) z).1, u')) z.2))
          (Ioc (0 : ℝ) t) volume := by
        have hPm : Measurable (fun s => linOpK M (fun u' => wT s ((shift3D (s - t) z).1, u')) z.2) := by
          change Measurable ((fun p : ℝ × NearPhase => linOpK M (fun u' => wT p.1 (p.2.1, u')) p.2.2) ∘
            (fun s : ℝ => (s, ((shift3D (s - t) z).1, z.2))))
          exact hKwTm.comp (lin_shift_arg_meas_2 t z)
        refine lin_duh_integrable ht.1 hPm (C := Ck * (2 * B) / linXWeight M z.2) (L := 0) fun s _ => ?_
        rw [zero_mul, Real.exp_zero, mul_one]
        have hslice : LinXBound M (2 * B) (fun u' => wT s ((shift3D (s - t) z).1, u')) :=
          ⟨hwTm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
            fun u' => hwTb s ((shift3D (s - t) z).1, u')⟩
        have hkb := (lin_K_xBound hZ5 hm0 htemp (by positivity) hrow hslice).2 z.2
        have hw := linXWeight_pos (hMp z.2)
        rw [le_div_iff₀ hw, mul_comm]
        exact hkb
      have hpow : (1 / 2 : ℝ) ^ (n + 1) * (2 * B) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (2 * B)) := by
        rw [pow_succ]; ring
      rw [hpow]
      refine near_duh_estimate ht.1 (linXWeight_pos (hMp z.2)).le hP_int_t
        (by
          have hze : nearAccum (nu M z.2) (fun _ => 0) = fun _ => 0 := by funext s; simp [nearAccum]
          rw [hze]; exact integrableOn_zero)
        (by rw [sub_self, abs_zero, mul_zero]; positivity) ?_
      intro s hs
      rw [sub_zero]
      have hsT : s ∈ Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
      have hslice : LinXBound M ((1 / 2 : ℝ) ^ n * (2 * B) * Real.exp (Llin * s))
          (fun u' => wT s ((shift3D (s - t) z).1, u')) :=
        ⟨hwTm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
          fun u' => ih s hsT ((shift3D (s - t) z).1, u')⟩
      have hkb := (lin_K_xBound hZ5 hm0 htemp (by positivity) hrow hslice).2 z.2
      have h3 : Ck ≤ (1 / 2 : ℝ) * (nu M z.2 + Llin) := by linarith [hνnn z.2]
      have h4 : Ck * ((1 / 2 : ℝ) ^ n * (2 * B) * Real.exp (Llin * s)) ≤
          (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (2 * B)) * Real.exp (Llin * s) * (nu M z.2 + Llin) := by
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ n * (2 * B) * Real.exp (Llin * s) := by positivity
        nlinarith
      exact hkb.trans h4
  intro t ht
  funext z
  have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * (2 * B) * Real.exp (Llin * t)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (2 * B)).mul_const
        (Real.exp (Llin * t))
  have hle0 : linXWeight M z.2 * |wT t z| ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall fun n => hiter n t ht z)
  have hzero : |wT t z| ≤ 0 :=
    le_of_mul_le_mul_left (by rw [mul_zero]; exact hle0) (linXWeight_pos (hMp z.2))
  have hw0 : wT t z = 0 := abs_eq_zero.mp (le_antisymm hzero (abs_nonneg _))
  simp only [wT, if_pos ht] at hw0
  exact sub_eq_zero.mp hw0

set_option maxHeartbeats 1800000 in
private lemma lin_semigroup_exists
    (hZ5 : ZhuCarlemanZ5) {m0 temp : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    ∃ (Llin : ℝ) (S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ),
      0 < Llin ∧
      (∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
        Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
        Measurable (Function.uncurry (S g0)) ∧
        S g0 0 = g0 ∧
        (∀ t ≥ 0, ∀ z, linXWeight M z.2 * |S g0 t z| ≤ (2 * A) * Real.exp (Llin * t)) ∧
        (∀ t ≥ 0, ∀ z : NearPhase,
          S g0 t z = nearDuh (nu M z.2) (g0 (shift3D (-t) z))
            (fun s => linOpK M (fun w => S g0 s ((shift3D (s - t) z).1, w)) z.2) t) ∧
        (∀ z : NearPhase, ∀ t ≥ 0,
          IntervalIntegrable (fun s => linOpL M (fun w => S g0 s ((shift3D s z).1, w)) z.2) volume 0 t ∧
          S g0 t (shift3D t z) =
            g0 z + ∫ s in (0 : ℝ)..t, linOpL M (fun w => S g0 s ((shift3D s z).1, w)) z.2)) := by
  intro M
  classical
  obtain ⟨Ck, hCk, hrow⟩ := grad_row_estimate m0 temp u hm0 htemp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hνnn (v : Vec3) : 0 ≤ nu M v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hMp w).le
  have hνm : Measurable (nu M) := by
    unfold nu
    have hm : Measurable (fun p : Vec3 × Vec3 => ‖p.1 - p.2‖ * M p.2) := by fun_prop
    exact hm.stronglyMeasurable.integral_prod_right.measurable
  let Llin : ℝ := 2 * Ck + 1
  have hLlin : 0 < Llin := by unfold Llin; positivity
  have hCk_half : Ck ≤ (1 / 2 : ℝ) * Llin := by unfold Llin; linarith
  -- Construct solution for each bounded initial datum `g0`
  have hexists : ∀ (g0 : NearPhase → ℝ) (A : ℝ), 0 ≤ A →
      Measurable g0 → (∀ z, linXWeight M z.2 * |g0 z| ≤ A) →
      ∃ f : ℝ → NearPhase → ℝ,
        Measurable (Function.uncurry f) ∧
        f 0 = g0 ∧
        (∀ t ≥ 0, ∀ z, linXWeight M z.2 * |f t z| ≤ (2 * A) * Real.exp (Llin * t)) ∧
        (∀ t ≥ 0, ∀ z : NearPhase,
          f t z = nearDuh (nu M z.2) (g0 (shift3D (-t) z))
            (fun s => linOpK M (fun w => f s ((shift3D (s - t) z).1, w)) z.2) t) ∧
        (∀ z : NearPhase, ∀ t ≥ 0,
          IntervalIntegrable (fun s => linOpL M (fun w => f s ((shift3D s z).1, w)) z.2) volume 0 t ∧
          f t (shift3D t z) =
            g0 z + ∫ s in (0 : ℝ)..t, linOpL M (fun w => f s ((shift3D s z).1, w)) z.2) := by
    intro g0 A hA hg0m hg0b
    let Φ : (ℝ → NearPhase → ℝ) → ℝ → NearPhase → ℝ := fun f t z =>
      if 0 ≤ t then
        nearDuh (nu M z.2) (g0 (shift3D (-t) z))
          (fun s => linOpK M (fun w => f s ((shift3D (s - t) z).1, w)) z.2) t
      else 0
    have hKtube : ∀ (f : ℝ → NearPhase → ℝ) (B : ℝ), 0 ≤ B → LinXTube M Llin B f →
        Measurable (fun p : ℝ × NearPhase => linOpK M (fun w => f p.1 (p.2.1, w)) p.2.2) ∧
        (∀ t ≥ 0, ∀ z : NearPhase, linXWeight M z.2 * |linOpK M (fun w => f t (z.1, w)) z.2| ≤
          Ck * B * Real.exp (Llin * t)) := by
      intro f B hB hf
      have hxb (t : ℝ) (x : Torus3) :
          ∃ C ≥ 0, LinXBound M C (fun w => f t (x, w)) := by
        by_cases ht : 0 ≤ t
        · refine ⟨B * Real.exp (Llin * t), mul_nonneg hB (Real.exp_pos _).le,
            hf.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
            fun w => by simpa only [sub_zero] using hf.2.2 t ht (x, w)⟩
        · push Not at ht
          refine ⟨0, le_rfl,
            hf.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
            fun w => by simp [hf.2.1 t ht (x, w)]⟩
      refine ⟨lin_K_meas_phase hZ5 hm0 htemp hf.1 hxb, fun t ht z => ?_⟩
      have hslice : LinXBound M (B * Real.exp (Llin * t)) (fun w => f t (z.1, w)) :=
        ⟨hf.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
          fun w => by simpa only [sub_zero] using hf.2.2 t ht (z.1, w)⟩
      simpa only [mul_assoc] using (lin_K_xBound hZ5 hm0 htemp
        (mul_nonneg hB (Real.exp_pos _).le) hrow hslice).2 z.2
    have hΦ_meas : ∀ f, LinXTube M Llin (2 * A) f → Measurable (Function.uncurry (Φ f)) := by
      intro f hf
      have hKm := (hKtube f (2 * A) (by positivity) hf).1
      have hG : Measurable (fun p : (ℝ × NearPhase) × ℝ =>
          nearAccum (nu M p.1.2.2)
            (fun s => linOpK M (fun w => f s ((shift3D (s - p.1.1) p.1.2).1, w)) p.1.2.2) p.2) := by
        unfold nearAccum
        have h1 : Measurable (fun p : (ℝ × NearPhase) × ℝ => Real.exp (nu M p.1.2.2 * p.2)) :=
          ((hνm.comp measurable_fst.snd.snd).mul measurable_snd).exp
        have harg : Measurable (fun p : (ℝ × NearPhase) × ℝ =>
            (p.2, ((shift3D (p.2 - p.1.1) p.1.2).1, p.1.2.2))) :=
          lin_shift_arg_meas_1
        exact h1.mul (hKm.comp harg)
      have hI : Measurable (fun p : ℝ × NearPhase =>
          ∫ s in Ioc (0 : ℝ) p.1,
            nearAccum (nu M p.2.2)
              (fun s => linOpK M (fun w => f s ((shift3D (s - p.1) p.2).1, w)) p.2.2) s) := by
        have hset : MeasurableSet {q : (ℝ × NearPhase) × ℝ | q.2 ∈ Ioc (0 : ℝ) q.1.1} :=
          (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_le measurable_snd measurable_fst.fst)
        have hind : Measurable (fun q : (ℝ × NearPhase) × ℝ =>
            if q.2 ∈ Ioc (0 : ℝ) q.1.1 then
              nearAccum (nu M q.1.2.2)
                (fun s => linOpK M (fun w => f s ((shift3D (s - q.1.1) q.1.2).1, w)) q.1.2.2) q.2
            else 0) := Measurable.ite hset hG measurable_const
        have heq : (fun p : ℝ × NearPhase =>
            ∫ s in Ioc (0 : ℝ) p.1,
              nearAccum (nu M p.2.2)
                (fun s => linOpK M (fun w => f s ((shift3D (s - p.1) p.2).1, w)) p.2.2) s) =
            fun p => ∫ s : ℝ,
              if s ∈ Ioc (0 : ℝ) p.1 then
                nearAccum (nu M p.2.2)
                  (fun s => linOpK M (fun w => f s ((shift3D (s - p.1) p.2).1, w)) p.2.2) s
              else 0 := by
          funext p
          rw [← integral_indicator measurableSet_Ioc]
          exact integral_congr_ae (Eventually.of_forall fun s => by
            by_cases hs : s ∈ Ioc (0 : ℝ) p.1 <;> simp [hs])
        rw [heq]
        exact hind.stronglyMeasurable.integral_prod_right.measurable
      have hpos_m : Measurable (fun p : ℝ × NearPhase =>
          nearDuh (nu M p.2.2) (g0 (shift3D (-p.1) p.2))
            (fun s => linOpK M (fun w => f s ((shift3D (s - p.1) p.2).1, w)) p.2.2) p.1) := by
        unfold nearDuh
        have he : Measurable (fun p : ℝ × NearPhase => Real.exp (-nu M p.2.2 * p.1)) :=
          (((hνm.comp measurable_snd.snd).neg).mul measurable_fst).exp
        have ha : Measurable (fun p : ℝ × NearPhase => g0 (shift3D (-p.1) p.2)) :=
          hg0m.comp (near_shift3D_meas.comp (measurable_fst.neg.prodMk measurable_snd))
        exact he.mul (ha.add hI)
      exact Measurable.ite (measurableSet_le measurable_const measurable_fst) hpos_m measurable_const
    have hP_int : ∀ (f : ℝ → NearPhase → ℝ) (B : ℝ), 0 ≤ B → LinXTube M Llin B f →
        ∀ t ≥ 0, ∀ z : NearPhase,
          IntegrableOn (nearAccum (nu M z.2)
            (fun s => linOpK M (fun w => f s ((shift3D (s - t) z).1, w)) z.2))
            (Ioc (0 : ℝ) t) volume := by
      intro f B hB hf t ht z
      obtain ⟨hKm, hKb⟩ := hKtube f B hB hf
      have hPm : Measurable (fun s => linOpK M (fun w => f s ((shift3D (s - t) z).1, w)) z.2) := by
        change Measurable ((fun p : ℝ × NearPhase => linOpK M (fun w => f p.1 (p.2.1, w)) p.2.2) ∘
          (fun s : ℝ => (s, ((shift3D (s - t) z).1, z.2))))
        exact hKm.comp (lin_shift_arg_meas_2 t z)
      refine lin_duh_integrable ht hPm (C := Ck * B / linXWeight M z.2) (L := Llin) fun s hs => ?_
      have hw := linXWeight_pos (hMp z.2)
      have hb := hKb s hs.1 ((shift3D (s - t) z).1, z.2)
      rw [div_mul_eq_mul_div, le_div_iff₀ hw, mul_comm]
      exact hb
    have hmap : ∀ f, LinXTube M Llin (2 * A) f → LinXTube M Llin (2 * A) (Φ f) := by
      intro f hf
      refine ⟨hΦ_meas f hf, fun t ht z => by simp [Φ, not_le.mpr ht], fun t ht z => ?_⟩
      simp only [Φ, if_pos ht, sub_zero]
      have h0 : nearDuh (nu M z.2) 0 (fun _ => 0) t = 0 := by simp [nearDuh, nearAccum]
      rw [show nearDuh (nu M z.2) (g0 (shift3D (-t) z))
          (fun s => linOpK M (fun w => f s ((shift3D (s - t) z).1, w)) z.2) t =
          nearDuh (nu M z.2) (g0 (shift3D (-t) z))
          (fun s => linOpK M (fun w => f s ((shift3D (s - t) z).1, w)) z.2) t -
          nearDuh (nu M z.2) 0 (fun _ => 0) t by rw [h0, sub_zero]]
      refine near_duh_estimate ht (linXWeight_pos (hMp z.2)).le
        (hP_int f (2 * A) (by positivity) hf t ht z)
        (by
          have hze : nearAccum (nu M z.2) (fun _ => 0) = fun _ => 0 := by funext s; simp [nearAccum]
          rw [hze]; exact integrableOn_zero) ?_ ?_
      · rw [sub_zero]
        have h1 := hg0b (shift3D (-t) z)
        change linXWeight M z.2 * |g0 (shift3D (-t) z)| ≤ A at h1
        linarith
      · intro s hs
        rw [sub_zero]
        have h1 := (hKtube f (2 * A) (by positivity) hf).2 s hs.1 ((shift3D (s - t) z).1, z.2)
        have h2 : Ck * (2 * A) * Real.exp (Llin * s) ≤
            2 * A * Real.exp (Llin * s) * (nu M z.2 + Llin) := by
          have h3 : Ck ≤ nu M z.2 + Llin := by linarith [hνnn z.2, hCk_half, hLlin]
          have hnn : 0 ≤ 2 * A * Real.exp (Llin * s) := mul_nonneg (by positivity) (Real.exp_pos _).le
          nlinarith [h3, hnn]
        exact h1.trans h2
    have hcontract : ∀ f g, LinXTube M Llin (2 * A) f → LinXTube M Llin (2 * A) g →
        ∀ B : ℝ, 0 ≤ B → LinXDist M Llin B f g →
          LinXDist M Llin ((1 / 2 : ℝ) * B) (Φ f) (Φ g) := by
      intro f g hf hg B hB hfg t ht z
      simp only [Φ, if_pos ht]
      refine near_duh_estimate ht (linXWeight_pos (hMp z.2)).le
        (hP_int f (2 * A) (by positivity) hf t ht z)
        (hP_int g (2 * A) (by positivity) hg t ht z) ?_ ?_
      · rw [sub_self, abs_zero, mul_zero]; positivity
      · intro s hs
        have hfs : LinXBound M (2 * A * Real.exp (Llin * s))
            (fun w => f s ((shift3D (s - t) z).1, w)) :=
          ⟨hf.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
            fun w => by simpa only [sub_zero] using hf.2.2 s hs.1 ((shift3D (s - t) z).1, w)⟩
        have hgs : LinXBound M (2 * A * Real.exp (Llin * s))
            (fun w => g s ((shift3D (s - t) z).1, w)) :=
          ⟨hg.1.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
            fun w => by simpa only [sub_zero] using hg.2.2 s hs.1 ((shift3D (s - t) z).1, w)⟩
        have hds : LinXBound M (B * Real.exp (Llin * s))
            (fun w => f s ((shift3D (s - t) z).1, w) - g s ((shift3D (s - t) z).1, w)) :=
          ⟨hfs.1.sub hgs.1, fun w => hfg s hs.1 ((shift3D (s - t) z).1, w)⟩
        rw [← lin_K_sub hZ5 hm0 htemp (by positivity) (by positivity) hfs hgs z.2]
        have hkb := (lin_K_xBound hZ5 hm0 htemp (mul_nonneg hB (Real.exp_pos _).le) hrow hds).2 z.2
        have h3 : Ck ≤ (1 / 2 : ℝ) * (nu M z.2 + Llin) := by linarith [hνnn z.2, hCk_half]
        have h4 : Ck * (B * Real.exp (Llin * s)) ≤
            (1 / 2 : ℝ) * B * Real.exp (Llin * s) * (nu M z.2 + Llin) := by
          have hnn : 0 ≤ B * Real.exp (Llin * s) := mul_nonneg hB (Real.exp_pos _).le
          nlinarith [h3, hnn]
        exact hkb.trans h4
    obtain ⟨f, hft, hfix⟩ := lin_picard_fixed hMp (by positivity) Φ hmap hcontract
    have hduh (t : ℝ) (ht : 0 ≤ t) (z : NearPhase) :
        f t z = nearDuh (nu M z.2) (g0 (shift3D (-t) z))
          (fun s => linOpK M (fun w => f s ((shift3D (s - t) z).1, w)) z.2) t := by
      have h1 := congrFun (congrFun hfix t) z
      simpa only [Φ, if_pos ht] using h1.symm
    have hf0 : f 0 = g0 := by
      funext z
      rw [hduh 0 le_rfl z]
      simp [nearDuh, near_shift_zero]
    refine ⟨f, hft.1, hf0, fun t ht z => by simpa only [sub_zero] using hft.2.2 t ht z, hduh, ?_⟩
    intro z t ht
    let P : ℝ → ℝ := fun s => linOpK M (fun w => f s ((shift3D s z).1, w)) z.2
    have hsh_eq (s : ℝ) : shift3D (s - t) (shift3D t z) = shift3D s z := by
      rw [near_shift_add]; congr 1; ring
    have hduh_z (r : ℝ) (hr : 0 ≤ r) : f r (shift3D r z) = nearDuh (nu M z.2) (g0 z) P r := by
      have h1 := hduh r hr (shift3D r z)
      have h2 : shift3D (-r) (shift3D r z) = z := by
        rw [near_shift_add, add_neg_cancel, near_shift_zero]
      rw [h2] at h1
      rw [h1]
      unfold nearDuh
      congr 1; congr 1
      refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      dsimp only [nearAccum, P]
      have h3 : shift3D (s - r) (shift3D r z) = shift3D s z := by
        rw [near_shift_add]; congr 1; ring
      rw [h3]; rfl
    have hPi : IntervalIntegrable (nearAccum (nu M z.2) P) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      have h1 := hP_int f (2 * A) (by positivity) hft t ht (shift3D t z)
      refine h1.congr_fun (fun s _ => ?_) measurableSet_Ioc
      dsimp only [nearAccum, P]
      rw [hsh_eq s]; rfl
    have hac := near_duh_ac (a := g0 z) ht hPi
    have hP_int0 : IntervalIntegrable P volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      have hKm := (hKtube f (2 * A) (by positivity) hft).1
      have hPm : Measurable P := by
        change Measurable ((fun p : ℝ × NearPhase => linOpK M (fun w => f p.1 (p.2.1, w)) p.2.2) ∘
          (fun s : ℝ => (s, ((shift3D s z).1, z.2))))
        exact hKm.comp (lin_shift_arg_meas_3 z)
      have hbd : ∀ s ∈ Icc (0 : ℝ) t, |P s| ≤ (Ck * (2 * A) / linXWeight M z.2) * Real.exp (Llin * s) := by
        intro s hs
        have hw := linXWeight_pos (hMp z.2)
        have hb := (hKtube f (2 * A) (by positivity) hft).2 s hs.1 ((shift3D s z).1, z.2)
        rw [div_mul_eq_mul_div, le_div_iff₀ hw, mul_comm]
        exact hb
      have hcont : Continuous (fun s => (Ck * (2 * A) / linXWeight M z.2) * Real.exp (Llin * s)) := by fun_prop
      refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' hPm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs]; exact hbd s ⟨hs.1.le, hs.2⟩
    have hf_int0 : IntervalIntegrable (fun s => f s (shift3D s z)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
      have hfm : Measurable (fun s => f s (shift3D s z)) :=
        hft.1.comp (measurable_id.prodMk (near_shift3D_meas.comp (measurable_id.prodMk measurable_const)))
      have hcont : Continuous (fun s => (2 * A / linXWeight M z.2) * Real.exp (Llin * s)) := by fun_prop
      refine (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' hfm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs]
      have hw := linXWeight_pos (hMp z.2)
      have hsh2 : (shift3D s z).2 = z.2 := rfl
      have hb : linXWeight M z.2 * |f s (shift3D s z)| ≤ 2 * A * Real.exp (Llin * s) := by
        have hb0 := hft.2.2 s hs.1.le (shift3D s z)
        rwa [hsh2, sub_zero] at hb0
      rw [div_mul_eq_mul_div, le_div_iff₀ hw, mul_comm]
      exact hb
    have hL_eq (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) :
        linOpL M (fun w => f s ((shift3D s z).1, w)) z.2 =
          P s - nu M z.2 * nearDuh (nu M z.2) (g0 z) P s := by
      rw [← hduh_z s hs.1.le]
      change -nu M z.2 * f s (shift3D s z) + P s = P s - nu M z.2 * f s (shift3D s z)
      ring
    have hLi : IntervalIntegrable (fun s => linOpL M (fun w => f s ((shift3D s z).1, w)) z.2) volume 0 t := by
      have h1 : IntervalIntegrable (fun s => P s - nu M z.2 * f s (shift3D s z)) volume 0 t :=
        hP_int0.sub (hf_int0.const_mul _)
      refine h1.congr fun s _ => ?_
      change P s - nu M z.2 * f s (shift3D s z) = -nu M z.2 * f s (shift3D s z) + P s
      ring
    refine ⟨hLi, ?_⟩
    rw [hduh_z t ht, hac, intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => (hL_eq s hs).symm
  -- Package `S` via classical choice
  let S : (NearPhase → ℝ) → ℝ → NearPhase → ℝ := fun g0 =>
    if h : ∃ A ≥ 0, Measurable g0 ∧ ∀ z, linXWeight M z.2 * |g0 z| ≤ A then
      Classical.choose (hexists g0 (Classical.choose h) (Classical.choose_spec h).1
        (Classical.choose_spec h).2.1 (Classical.choose_spec h).2.2)
    else fun _ _ => 0
  refine ⟨Llin, S, hLlin, ?_⟩
  intro g0 A hA hg0m hg0b
  have hex : ∃ A' ≥ 0, Measurable g0 ∧ ∀ z, linXWeight M z.2 * |g0 z| ≤ A' := ⟨A, hA, hg0m, hg0b⟩
  have hS_def : S g0 = Classical.choose (hexists g0 (Classical.choose hex) (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2.1 (Classical.choose_spec hex).2.2) := by
    simp only [S, dif_pos hex]
  have hS_spec := Classical.choose_spec (hexists g0 (Classical.choose hex) (Classical.choose_spec hex).1
      (Classical.choose_spec hex).2.1 (Classical.choose_spec hex).2.2)
  rw [← hS_def] at hS_spec
  obtain ⟨f, hf_m, hf_0, hf_bd, hf_duh, hf_ch⟩ := hexists g0 A hA hg0m hg0b
  have hEq : ∀ t ≥ 0, S g0 t = f t := by
    intro t ht
    have hA' := (Classical.choose_spec hex).1
    let B := max (2 * A) (2 * Classical.choose hex) * Real.exp (Llin * t)
    exact lin_mild_unique hZ5 hm0 htemp ht (by positivity) hS_spec.1 hf_m
      (fun s hs z => (hS_spec.2.2.1 s hs.1 z).trans
        (mul_le_mul (le_max_right _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hLlin.le))
          (Real.exp_pos _).le (by positivity)))
      (fun s hs z => (hf_bd s hs.1 z).trans
        (mul_le_mul (le_max_left _ _) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hLlin.le))
          (Real.exp_pos _).le (by positivity)))
      (hS_spec.2.1.trans hf_0.symm)
      (fun z s hs => by simpa only [hS_spec.2.1] using hS_spec.2.2.2.2 z s hs.1)
      (fun z s hs => by simpa only [hf_0] using hf_ch z s hs.1) t ⟨ht, le_rfl⟩
  refine ⟨hS_spec.1, hS_spec.2.1, fun t ht z => by rw [hEq t ht]; exact hf_bd t ht z,
    hS_spec.2.2.2.1, hS_spec.2.2.2.2⟩

/-- An indicator of a nonnegative function is nonnegative almost everywhere. Stated for an arbitrary `F`, so that the kernel
never has to unfold a concrete one. -/
private lemma ae_zero_le_indicator {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α} {F : α → ℝ}
    (hF : ∀ p, 0 ≤ F p) : 0 ≤ᵐ[μ] S.indicator F :=
  Eventually.of_forall fun p => Set.indicator_nonneg (fun q _ => hF q) p

set_option maxHeartbeats 2800000 in
private lemma lin_energy_identity
    (hZ5 : ZhuCarlemanZ5) {m0 temp A t : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hA : 0 ≤ A) (ht : 0 ≤ t)
    {g : ℝ → NearPhase → ℝ}
    (hgm : Measurable (Function.uncurry g))
    (hgbd : ∀ s ∈ Icc (0 : ℝ) t, ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g s z| ≤ A)
    (hchar : ∀ z : NearPhase, ∀ s ∈ Icc (0 : ℝ) t,
      IntervalIntegrable (fun r => linOpL (maxwellian m0 u temp)
        (fun w => g r ((shift3D r z).1, w)) z.2) volume 0 s ∧
      g s (shift3D s z) = g 0 z + ∫ r in (0 : ℝ)..s,
        linOpL (maxwellian m0 u temp) (fun w => g r ((shift3D r z).1, w)) z.2) :
    let M := maxwellian m0 u temp
    Integrable (fun p : ℝ × NearPhase => nu M p.2.2 * g p.1 p.2 ^ 2 / M p.2.2)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) ∧
    Integrable (fun p : ℝ × NearPhase =>
      linOpK M (fun w => g p.1 (p.2.1, w)) p.2.2 * g p.1 p.2 / M p.2.2)
      ((volume.restrict (Ioc (0 : ℝ) t)).prod volume) ∧
    (∫ z : NearPhase, g t z ^ 2 / M z.2) +
      2 * (∫ s in Ioc (0 : ℝ) t, ∫ z : NearPhase,
        (nu M z.2 * g s z ^ 2 / M z.2 -
          linOpK M (fun w => g s (z.1, w)) z.2 * g s z / M z.2)) =
      ∫ z : NearPhase, g 0 z ^ 2 / M z.2 := by
  intro M
  obtain ⟨Ck, hCk, hrow⟩ := grad_row_estimate m0 temp u hm0 htemp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hνm : Measurable (nu M) := by
    unfold nu
    exact (show Measurable (fun p : Vec3 × Vec3 => ‖p.1 - p.2‖ * M p.2) by fun_prop).stronglyMeasurable.integral_prod_right.measurable
  have hνnn (v : Vec3) : 0 ≤ nu M v :=
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hMp w).le
  let KM7 := nearEnvelope 7 (m0, u, temp)
  have hKM7 : 0 ≤ KM7 := (mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp) (Real.exp_pos _)).le
  have hM7 : NearVBound 7 KM7 M := by
    refine ⟨hMm, fun v => ?_⟩
    rw [abs_of_pos (hMp v)]
    exact near_envelope_bound (by norm_num) (p := (m0, u, temp)) hm0 htemp v
  let J := ∫ w, nearWeight w
  have hJ : 0 ≤ J := integral_nonneg fun w => by unfold nearWeight; positivity
  have hν_upper (v : Vec3) : nu M v ≤ 2 * ang v * KM7 * J :=
    (le_abs_self _).trans (near_frequency_bound (by norm_num : (6 : ℝ) < 7) hKM7 hM7 v)
  -- Truncate `g` outside `Icc 0 t` for global measurability of `K g`
  let gT : ℝ → NearPhase → ℝ := fun s z => if s ∈ Icc (0 : ℝ) t then g s z else 0
  have hgTm : Measurable (Function.uncurry gT) :=
    Measurable.ite ((measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) t)).preimage measurable_fst)
      hgm measurable_const
  have hgTbd (s : ℝ) (z : NearPhase) : linXWeight M z.2 * |gT s z| ≤ A := by
    by_cases hs : s ∈ Icc (0 : ℝ) t
    · simp only [gT, if_pos hs]; exact hgbd s hs z
    · simp only [gT, if_neg hs, abs_zero, mul_zero]; exact hA
  have hKgTm : Measurable (fun p : ℝ × NearPhase =>
      linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2) :=
    lin_K_meas_phase hZ5 hm0 htemp hgTm fun s x =>
      ⟨A, hA, hgTm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
        fun v => hgTbd s (x, v)⟩
  have hKgTbd (s : ℝ) (z : NearPhase) :
      linXWeight M z.2 * |linOpK M (fun w => gT s (z.1, w)) z.2| ≤ Ck * A :=
    (lin_K_xBound hZ5 hm0 htemp hA hrow
      ⟨hgTm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
        fun w => hgTbd s (z.1, w)⟩).2 z.2
  -- Basic `nearWeight` domination for `g^2/M` and `Kg*g/M`
  have hsq_dom (s : ℝ) (z : NearPhase) : gT s z ^ 2 / M z.2 ≤ A ^ 2 * nearWeight z.2 := by
    have h1 := hgTbd s z
    unfold linXWeight at h1
    have h2 : (ang z.2 ^ 2 / Real.sqrt (M z.2) * |gT s z|) ^ 2 ≤ A ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, div_pow, Real.sq_sqrt (hMp z.2).le, sq_abs] at h2
    have hpos : 0 < (ang z.2 ^ 2) ^ 2 := pow_pos (sq_pos_of_pos (ang_pos z.2)) 2
    have h3 : gT s z ^ 2 / M z.2 ≤ A ^ 2 * ((ang z.2 ^ 2) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos]
      have heq : gT s z ^ 2 / M z.2 * (ang z.2 ^ 2) ^ 2 = (ang z.2 ^ 2) ^ 2 / M z.2 * gT s z ^ 2 := by ring
      rw [heq]; exact h2
    refine h3.trans_eq ?_
    unfold nearWeight; rw [ang_sq]
  have hKg_dom (s : ℝ) (z : NearPhase) :
      |linOpK M (fun w => gT s (z.1, w)) z.2 * gT s z / M z.2| ≤ Ck * A ^ 2 * nearWeight z.2 := by
    have h1 := hKgTbd s z
    have h2 := hgTbd s z
    unfold linXWeight at h1 h2
    have hmul := mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [abs_div, abs_of_pos (hMp z.2), abs_mul]
    have hpos : 0 < (ang z.2 ^ 2) ^ 2 := pow_pos (sq_pos_of_pos (ang_pos z.2)) 2
    have h3 : (|linOpK M (fun w => gT s (z.1, w)) z.2| * |gT s z| / M z.2) * (ang z.2 ^ 2) ^ 2 =
        (ang z.2 ^ 2 / Real.sqrt (M z.2) * |linOpK M (fun w => gT s (z.1, w)) z.2|) *
        (ang z.2 ^ 2 / Real.sqrt (M z.2) * |gT s z|) := by
      have hr := (Real.sqrt_pos.mpr (hMp z.2)).ne'
      have hsq : Real.sqrt (M z.2) ^ 2 = M z.2 := Real.sq_sqrt (hMp z.2).le
      field_simp
      rw [hsq, mul_div_cancel_right₀ _ (hMp z.2).ne']
    have h4 : |linOpK M (fun w => gT s (z.1, w)) z.2| * |gT s z| / M z.2 ≤
        Ck * A ^ 2 * ((ang z.2 ^ 2) ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, h3]
      calc _ ≤ (Ck * A) * A := hmul
        _ = Ck * A ^ 2 := by ring
    refine h4.trans_eq ?_
    unfold nearWeight; rw [ang_sq]
  obtain ⟨hW_phase, _⟩ := near_lift_integral nearWeight
    (by unfold nearWeight; fun_prop) nearWeight_integrable
  let μt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
  have h1_μt : Integrable (fun _ : ℝ => (1 : ℝ)) μt := integrableOn_const (by simp)
  have hW_prod : Integrable (fun p : ℝ × NearPhase => nearWeight p.2.2) (μt.prod volume) := by
    simpa only [one_mul] using h1_μt.mul_prod hW_phase
  have hKgT_int : Integrable (fun p : ℝ × NearPhase =>
      linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2 * gT p.1 p.2 / M p.2.2) (μt.prod volume) := by
    have hm : Measurable (fun p : ℝ × NearPhase =>
        linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2 * gT p.1 p.2 / M p.2.2) :=
      (hKgTm.mul hgTm).div (hMm.comp measurable_snd.snd)
    refine (hW_prod.const_mul (Ck * A ^ 2)).mono' hm.aestronglyMeasurable ?_
    filter_upwards with p
    rw [Real.norm_eq_abs]; exact hKg_dom p.1 p.2
  have hKg_ae : (fun p : ℝ × NearPhase =>
      linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2 * gT p.1 p.2 / M p.2.2) =ᵐ[μt.prod volume]
      (fun p : ℝ × NearPhase =>
      linOpK M (fun w => g p.1 (p.2.1, w)) p.2.2 * g p.1 p.2 / M p.2.2) := by
    have hs : ∀ᵐ p : ℝ × NearPhase ∂(μt.prod volume), p.1 ∈ Ioc (0 : ℝ) t :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact Eventually.of_forall fun _ => hs)
    filter_upwards [hs] with p hp
    have hp' : p.1 ∈ Icc (0 : ℝ) t := ⟨hp.1.le, hp.2⟩
    have heq : (fun w => gT p.1 (p.2.1, w)) = fun w => g p.1 (p.2.1, w) := by
      funext w; simp only [gT, if_pos hp']
    rw [heq]; simp only [gT, if_pos hp']
  have hKg_int : Integrable (fun p : ℝ × NearPhase =>
      linOpK M (fun w => g p.1 (p.2.1, w)) p.2.2 * g p.1 p.2 / M p.2.2) (μt.prod volume) :=
    hKgT_int.congr hKg_ae
  -- Pointwise characteristic square identity: `g(t, shift t z)^2 / M - g(0, z)^2 / M = 2 ∫_0^t L(g)*g / M`
  have hpt_sq (z : NearPhase) :
      g t (shift3D t z) ^ 2 / M z.2 +
        2 * ∫ s in Ioc (0 : ℝ) t, nu M z.2 * gT s (shift3D s z) ^ 2 / M z.2 =
      g 0 z ^ 2 / M z.2 +
        2 * ∫ s in Ioc (0 : ℝ) t,
          linOpK M (fun w => gT s ((shift3D s z).1, w)) z.2 * gT s (shift3D s z) / M z.2 := by
    let y : ℝ → ℝ := fun s => g s (shift3D s z)
    let y' : ℝ → ℝ := fun s => linOpL M (fun w => g s ((shift3D s z).1, w)) z.2
    have hac := ac_prod_sub_eq_integral (y := y) (w := y) ht
      (hchar z t ⟨ht, le_rfl⟩).1 (hchar z t ⟨ht, le_rfl⟩).1
      (fun s hs => by simpa only [y, near_shift_zero] using (hchar z s hs).2)
      (fun s hs => by simpa only [y, near_shift_zero] using (hchar z s hs).2)
    have h2y : (∫ s in (0 : ℝ)..t, (y' s * y s + y s * y' s)) =
        2 * ∫ s in Ioc (0 : ℝ) t, y' s * y s := by
      have h1 : (fun s => y' s * y s + y s * y' s) = fun s => 2 * (y' s * y s) := by funext s; ring
      rw [h1, intervalIntegral.integral_of_le ht, integral_const_mul]
    rw [h2y] at hac
    have hnu_int : IntegrableOn (fun s => nu M z.2 * gT s (shift3D s z) ^ 2 / M z.2)
        (Ioc (0 : ℝ) t) volume := by
      have hm : Measurable (fun s => nu M z.2 * gT s (shift3D s z) ^ 2 / M z.2) := by
        have h1 : Measurable (fun s => gT s (shift3D s z)) :=
          hgTm.comp (measurable_id.prodMk (near_shift3D_meas.comp (measurable_id.prodMk measurable_const)))
        exact (measurable_const.mul (h1.pow_const 2)).div measurable_const
      refine (integrableOn_const (C := nu M z.2 * (A ^ 2 * nearWeight z.2)) (by simp)).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (hνnn z.2) (sq_nonneg _)) (hMp z.2).le),
        mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hsq_dom s (shift3D s z)) (hνnn z.2)
    have hK_int : IntegrableOn (fun s =>
        linOpK M (fun w => gT s ((shift3D s z).1, w)) z.2 * gT s (shift3D s z) / M z.2)
        (Ioc (0 : ℝ) t) volume := by
      have hm : Measurable (fun s =>
          linOpK M (fun w => gT s ((shift3D s z).1, w)) z.2 * gT s (shift3D s z) / M z.2) := by
        have h1 : Measurable (fun s => gT s (shift3D s z)) :=
          hgTm.comp (measurable_id.prodMk (near_shift3D_meas.comp (measurable_id.prodMk measurable_const)))
        have h2 : Measurable (fun s => linOpK M (fun w => gT s ((shift3D s z).1, w)) z.2) := by
          change Measurable ((fun p : ℝ × NearPhase => linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2) ∘
            (fun s : ℝ => (s, ((shift3D s z).1, z.2))))
          exact hKgTm.comp (lin_shift_arg_meas_3 z)
        exact (h2.mul h1).div measurable_const
      refine (integrableOn_const (C := Ck * A ^ 2 * nearWeight z.2) (by simp)).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s _
      rw [Real.norm_eq_abs]; exact hKg_dom s (shift3D s z)
    have hdiv : (∫ s in Ioc (0 : ℝ) t, y' s * y s) / M z.2 =
        (∫ s in Ioc (0 : ℝ) t,
          linOpK M (fun w => gT s ((shift3D s z).1, w)) z.2 * gT s (shift3D s z) / M z.2) -
        (∫ s in Ioc (0 : ℝ) t, nu M z.2 * gT s (shift3D s z) ^ 2 / M z.2) := by
      rw [← integral_div, ← integral_sub hK_int hnu_int]
      refine setIntegral_congr_fun (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) t)) fun s hs => ?_
      have hs' : s ∈ Icc (0 : ℝ) t := ⟨hs.1.le, hs.2⟩
      have heq : (fun w => gT s ((shift3D s z).1, w)) = fun w => g s ((shift3D s z).1, w) := by
        funext w; simp only [gT, if_pos hs']
      have hsh_pair : ((shift3D s z).1, z.2) = shift3D s z := rfl
      unfold y y' linOpL
      rw [heq]; simp only [gT, if_pos hs', hsh_pair]; ring
    have hMpos := (hMp z.2).ne'
    have hsq_eq : y t ^ 2 / M z.2 - y 0 ^ 2 / M z.2 = 2 * ((∫ s in Ioc (0 : ℝ) t, y' s * y s) / M z.2) := by
      have h1 : y t ^ 2 - y 0 ^ 2 = 2 * ∫ s in Ioc (0 : ℝ) t, y' s * y s := by
        simpa only [sq] using hac
      field_simp; linarith
    rw [hdiv] at hsq_eq
    simpa only [y, near_shift_zero] using show
      y t ^ 2 / M z.2 + 2 * ∫ s in Ioc (0 : ℝ) t, nu M z.2 * gT s (shift3D s z) ^ 2 / M z.2 =
      y 0 ^ 2 / M z.2 + 2 * ∫ s in Ioc (0 : ℝ) t,
        linOpK M (fun w => gT s ((shift3D s z).1, w)) z.2 * gT s (shift3D s z) / M z.2 by linarith
  -- Integrate `hpt_sq` over velocity balls `B_n := {z : NearPhase | ‖z.2‖ ≤ n}`
  let Bn : ℕ → Set NearPhase := fun n => {z : NearPhase | ‖z.2‖ ≤ (n : ℝ)}
  have hBn_m (n : ℕ) : MeasurableSet (Bn n) :=
    measurableSet_le measurable_snd.norm measurable_const
  have hgt_int : Integrable (fun z : NearPhase => g t z ^ 2 / M z.2) := by
    refine (hW_phase.const_mul (A ^ 2)).mono'
      (((hgm.comp (measurable_const.prodMk measurable_id)).pow_const 2).div (hMm.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hMp z.2).le)]
    simpa only [gT, if_pos (show t ∈ Icc (0 : ℝ) t from ⟨ht, le_rfl⟩)] using hsq_dom t z
  have hg0_int : Integrable (fun z : NearPhase => g 0 z ^ 2 / M z.2) := by
    refine (hW_phase.const_mul (A ^ 2)).mono'
      (((hgm.comp (measurable_const.prodMk measurable_id)).pow_const 2).div (hMm.comp measurable_snd)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hMp z.2).le)]
    simpa only [gT, if_pos (show (0 : ℝ) ∈ Icc (0 : ℝ) t from ⟨le_rfl, ht⟩)] using hsq_dom 0 z
  have hball_id (n : ℕ) :
      (∫ z in Bn n, g t z ^ 2 / M z.2) +
        2 * ∫ s in Ioc (0 : ℝ) t, ∫ z in Bn n, nu M z.2 * gT s z ^ 2 / M z.2 =
      (∫ z in Bn n, g 0 z ^ 2 / M z.2) +
        2 * ∫ s in Ioc (0 : ℝ) t, ∫ z in Bn n,
          linOpK M (fun w => gT s (z.1, w)) z.2 * gT s z / M z.2 := by
    let μn : Measure NearPhase := volume.restrict (Bn n)
    have hshift_Bn (s : ℝ) : MeasurePreserving (shift3D s) μn μn := by
      refine ⟨(near_shift_mp s).measurable, ?_⟩
      ext S hS
      unfold μn
      rw [Measure.map_apply (near_shift_mp s).measurable hS,
        Measure.restrict_apply ((near_shift_mp s).measurable hS),
        Measure.restrict_apply hS]
      have hcap : shift3D s ⁻¹' S ∩ Bn n = shift3D s ⁻¹' (S ∩ Bn n) := by
        ext z; simp [Bn, shift3D]
      rw [hcap]
      exact (near_shift_mp s).measure_preimage (hS.inter (hBn_m n)).nullMeasurableSet
    have hnu_prod_n : Integrable (fun p : NearPhase × ℝ =>
        nu M p.1.2 * gT p.2 (shift3D p.2 p.1) ^ 2 / M p.1.2) (μn.prod μt) := by
      have hm : Measurable (fun p : NearPhase × ℝ =>
          nu M p.1.2 * gT p.2 (shift3D p.2 p.1) ^ 2 / M p.1.2) := by
        have h1 : Measurable (fun p : NearPhase × ℝ => gT p.2 (shift3D p.2 p.1)) :=
          hgTm.comp (measurable_snd.prodMk (near_shift3D_meas.comp (measurable_snd.prodMk measurable_fst)))
        exact ((hνm.comp measurable_fst.snd).mul (h1.pow_const 2)).div (hMm.comp measurable_fst.snd)
      have hC : Integrable (fun p : NearPhase × ℝ =>
          (2 * (1 + (n : ℝ)) * KM7 * J * A ^ 2) * nearWeight p.1.2 * (1 : ℝ)) (μn.prod μt) :=
        ((hW_phase.integrableOn.const_mul _).mul_prod h1_μt)
      have hsupp : ∀ᵐ p : NearPhase × ℝ ∂(μn.prod μt), p.1 ∈ Bn n :=
        (Measure.ae_prod_iff_ae_ae ((hBn_m n).preimage measurable_fst)).mpr
          (by filter_upwards [ae_restrict_mem (hBn_m n)] with z hz; exact Eventually.of_forall fun _ => hz)
      refine hC.mono' hm.aestronglyMeasurable ?_
      filter_upwards [hsupp] with p hp
      rw [mul_one, Real.norm_of_nonneg (div_nonneg (mul_nonneg (hνnn _) (sq_nonneg _)) (hMp _).le),
        mul_div_assoc]
      have hang : ang p.1.2 ≤ 1 + (n : ℝ) := by
        have h1 : ang p.1.2 ≤ 1 + ‖p.1.2‖ := by nlinarith [ang_sq p.1.2, ang_pos p.1.2, norm_nonneg p.1.2]
        have h2 : ‖p.1.2‖ ≤ (n : ℝ) := hp
        linarith
      have hνb : nu M p.1.2 ≤ 2 * (1 + (n : ℝ)) * KM7 * J := by
        have h1 := hν_upper p.1.2
        have hnn : 0 ≤ 2 * KM7 * J := by positivity
        nlinarith
      calc nu M p.1.2 * (gT p.2 (shift3D p.2 p.1) ^ 2 / M p.1.2)
          ≤ (2 * (1 + (n : ℝ)) * KM7 * J) * (A ^ 2 * nearWeight p.1.2) :=
            mul_le_mul hνb (hsq_dom p.2 (shift3D p.2 p.1))
              (div_nonneg (sq_nonneg _) (hMp _).le) (by positivity)
        _ = 2 * (1 + (n : ℝ)) * KM7 * J * A ^ 2 * nearWeight p.1.2 := by ring
    have hK_prod_n : Integrable (fun p : NearPhase × ℝ =>
        linOpK M (fun w => gT p.2 ((shift3D p.2 p.1).1, w)) p.1.2 *
          gT p.2 (shift3D p.2 p.1) / M p.1.2) (μn.prod μt) := by
      have hm : Measurable (fun p : NearPhase × ℝ =>
          linOpK M (fun w => gT p.2 ((shift3D p.2 p.1).1, w)) p.1.2 *
            gT p.2 (shift3D p.2 p.1) / M p.1.2) := by
        have h1 : Measurable (fun p : NearPhase × ℝ => gT p.2 (shift3D p.2 p.1)) :=
          hgTm.comp (measurable_snd.prodMk (near_shift3D_meas.comp (measurable_snd.prodMk measurable_fst)))
        have h2 : Measurable (fun p : NearPhase × ℝ =>
            linOpK M (fun w => gT p.2 ((shift3D p.2 p.1).1, w)) p.1.2) := by
          change Measurable ((fun q : ℝ × NearPhase => linOpK M (fun w => gT q.1 (q.2.1, w)) q.2.2) ∘
            (fun p : NearPhase × ℝ => (p.2, ((shift3D p.2 p.1).1, p.1.2))))
          exact hKgTm.comp lin_shift_arg_meas_4
        exact (h2.mul h1).div (hMm.comp measurable_fst.snd)
      refine ((hW_phase.integrableOn.const_mul (Ck * A ^ 2)).mul_prod h1_μt).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards with p
      rw [mul_one, Real.norm_eq_abs]; exact hKg_dom p.2 (shift3D p.2 p.1)
    have hgt_sh_int : Integrable (fun z : NearPhase => g t (shift3D t z) ^ 2 / M z.2) μn :=
      ((hshift_Bn t).integrable_comp_of_integrable hgt_int.integrableOn)
    have hint_eq :
        (∫ z, (g t (shift3D t z) ^ 2 / M z.2 +
          2 * ∫ s in Ioc (0 : ℝ) t, nu M z.2 * gT s (shift3D s z) ^ 2 / M z.2) ∂μn) =
        ∫ z, (g 0 z ^ 2 / M z.2 +
          2 * ∫ s in Ioc (0 : ℝ) t,
            linOpK M (fun w => gT s ((shift3D s z).1, w)) z.2 * gT s (shift3D s z) / M z.2) ∂μn :=
      integral_congr_ae (Eventually.of_forall hpt_sq)
    have hswap_nu := integral_integral_swap
      (f := fun (z : NearPhase) (s : ℝ) => nu M z.2 * gT s (shift3D s z) ^ 2 / M z.2) hnu_prod_n
    have hswap_K := integral_integral_swap
      (f := fun (z : NearPhase) (s : ℝ) =>
        linOpK M (fun w => gT s ((shift3D s z).1, w)) z.2 * gT s (shift3D s z) / M z.2) hK_prod_n
    rw [integral_add hgt_sh_int (hnu_prod_n.integral_prod_left.const_mul 2),
      integral_add hg0_int.integrableOn (hK_prod_n.integral_prod_left.const_mul 2),
      integral_const_mul, integral_const_mul, hswap_nu, hswap_K] at hint_eq
    have hsh_t : (∫ z, g t (shift3D t z) ^ 2 / M z.2 ∂μn) = ∫ z in Bn n, g t z ^ 2 / M z.2 :=
      (hshift_Bn t).integral_comp (near_shift_equiv t).measurableEmbedding (fun z => g t z ^ 2 / M z.2)
    have hsh_nu (s : ℝ) :
        (∫ z, nu M z.2 * gT s (shift3D s z) ^ 2 / M z.2 ∂μn) =
        ∫ z in Bn n, nu M z.2 * gT s z ^ 2 / M z.2 :=
      (hshift_Bn s).integral_comp (near_shift_equiv s).measurableEmbedding
        (fun z => nu M z.2 * gT s z ^ 2 / M z.2)
    have hsh_K (s : ℝ) :
        (∫ z, linOpK M (fun w => gT s ((shift3D s z).1, w)) z.2 * gT s (shift3D s z) / M z.2 ∂μn) =
        ∫ z in Bn n, linOpK M (fun w => gT s (z.1, w)) z.2 * gT s z / M z.2 :=
      (hshift_Bn s).integral_comp (near_shift_equiv s).measurableEmbedding
        (fun z => linOpK M (fun w => gT s (z.1, w)) z.2 * gT s z / M z.2)
    rw [hsh_t] at hint_eq
    simp_rw [hsh_nu, hsh_K] at hint_eq
    exact hint_eq
  -- Monotone convergence on `nu M * gT^2 / M` as `n → ∞`
  let Fnu : ℝ × NearPhase → ℝ := fun p => nu M p.2.2 * gT p.1 p.2 ^ 2 / M p.2.2
  have hFnu_m : Measurable Fnu :=
    ((hνm.comp measurable_snd.snd).mul (hgTm.pow_const 2)).div (hMm.comp measurable_snd.snd)
  have hFnu_nn (p : ℝ × NearPhase) : 0 ≤ Fnu p :=
    div_nonneg (mul_nonneg (hνnn _) (sq_nonneg _)) (hMp _).le
  let Bbound : ℝ := (∫ z : NearPhase, g 0 z ^ 2 / M z.2) +
    2 * ∫ p : ℝ × NearPhase, |linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2 * gT p.1 p.2 / M p.2.2|
      ∂(μt.prod volume)
  have hnu_n_le (n : ℕ) :
      (∫⁻ p : ℝ × NearPhase, (univ ×ˢ Bn n).indicator (fun p => ENNReal.ofReal (Fnu p)) p ∂(μt.prod volume)) ≤
        ENNReal.ofReal (Bbound / 2) := by
    have hFnu_n_int : Integrable ((univ ×ˢ Bn n).indicator Fnu) (μt.prod volume) := by
      rw [integrable_indicator_iff (MeasurableSet.univ.prod (hBn_m n))]
      have hdom : IntegrableOn (fun p : ℝ × NearPhase =>
          (2 * (1 + (n : ℝ)) * KM7 * J * A ^ 2) * nearWeight p.2.2)
          (univ ×ˢ Bn n) (μt.prod volume) :=
        (hW_prod.const_mul _).integrableOn
      refine hdom.mono' hFnu_m.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod (hBn_m n))] with p hp
      rw [Real.norm_of_nonneg (hFnu_nn p)]
      have hang : ang p.2.2 ≤ 1 + (n : ℝ) := by
        have h1 : ang p.2.2 ≤ 1 + ‖p.2.2‖ := by nlinarith [ang_sq p.2.2, ang_pos p.2.2, norm_nonneg p.2.2]
        have h2 : ‖p.2.2‖ ≤ (n : ℝ) := hp.2
        linarith
      have hνb : nu M p.2.2 ≤ 2 * (1 + (n : ℝ)) * KM7 * J := by
        have h1 := hν_upper p.2.2
        have hnn : 0 ≤ 2 * KM7 * J := by positivity
        nlinarith
      unfold Fnu
      rw [mul_div_assoc]
      calc nu M p.2.2 * (gT p.1 p.2 ^ 2 / M p.2.2)
          ≤ (2 * (1 + (n : ℝ)) * KM7 * J) * (A ^ 2 * nearWeight p.2.2) :=
            mul_le_mul hνb (hsq_dom p.1 p.2) (div_nonneg (sq_nonneg _) (hMp _).le) (by positivity)
        _ = 2 * (1 + (n : ℝ)) * KM7 * J * A ^ 2 * nearWeight p.2.2 := by ring
    have hind_eq : (fun p : ℝ × NearPhase => (univ ×ˢ Bn n).indicator (fun p => ENNReal.ofReal (Fnu p)) p) =
        fun p => ENNReal.ofReal ((univ ×ˢ Bn n).indicator Fnu p) := by
      funext p; by_cases hp : p ∈ univ ×ˢ Bn n <;> simp [hp]
    rw [hind_eq, ← ofReal_integral_eq_lintegral_ofReal hFnu_n_int
      (ae_zero_le_indicator hFnu_nn)]
    apply ENNReal.ofReal_le_ofReal
    have hprod_eq : (∫ p : ℝ × NearPhase, (univ ×ˢ Bn n).indicator Fnu p ∂(μt.prod volume)) =
        ∫ s in Ioc (0 : ℝ) t, ∫ z in Bn n, Fnu (s, z) := by
      rw [integral_prod _ hFnu_n_int]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [← integral_indicator (hBn_m n)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Bn n <;> simp [hz]
    rw [hprod_eq]
    have hid := hball_id n
    have hgt_nn : 0 ≤ ∫ z in Bn n, g t z ^ 2 / M z.2 :=
      setIntegral_nonneg (hBn_m n) fun z _ => div_nonneg (sq_nonneg _) (hMp _).le
    have hg0_le : (∫ z in Bn n, g 0 z ^ 2 / M z.2) ≤ ∫ z : NearPhase, g 0 z ^ 2 / M z.2 :=
      setIntegral_le_integral hg0_int (Eventually.of_forall fun z => div_nonneg (sq_nonneg _) (hMp _).le)
    have hK_le : (∫ s in Ioc (0 : ℝ) t, ∫ z in Bn n,
          linOpK M (fun w => gT s (z.1, w)) z.2 * gT s z / M z.2) ≤
        ∫ p : ℝ × NearPhase, |linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2 * gT p.1 p.2 / M p.2.2|
          ∂(μt.prod volume) := by
      have h1 : (∫ s in Ioc (0 : ℝ) t, ∫ z in Bn n,
            linOpK M (fun w => gT s (z.1, w)) z.2 * gT s z / M z.2) =
          ∫ p : ℝ × NearPhase, (univ ×ˢ Bn n).indicator (fun p =>
            linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2 * gT p.1 p.2 / M p.2.2) p ∂(μt.prod volume) := by
        rw [integral_prod _ (hKgT_int.indicator (MeasurableSet.univ.prod (hBn_m n)))]
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        dsimp only
        rw [← integral_indicator (hBn_m n)]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        by_cases hz : z ∈ Bn n <;> simp [hz]
      rw [h1]
      refine integral_mono (hKgT_int.indicator (MeasurableSet.univ.prod (hBn_m n))) hKgT_int.abs fun p => ?_
      by_cases hp : p ∈ univ ×ˢ Bn n
      · rw [Set.indicator_of_mem hp]; exact le_abs_self _
      · rw [Set.indicator_of_notMem hp]; exact abs_nonneg _
    change (∫ s in Ioc (0 : ℝ) t, ∫ z in Bn n, nu M z.2 * gT s z ^ 2 / M z.2) ≤ Bbound / 2
    unfold Bbound
    linarith
  have hFnu_int : Integrable Fnu (μt.prod volume) := by
    refine ⟨hFnu_m.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hnorm : (fun p => ENNReal.ofReal ‖Fnu p‖) = fun p => ENNReal.ofReal (Fnu p) := by
      funext p; rw [Real.norm_of_nonneg (hFnu_nn p)]
    rw [hnorm]
    have hsup : (fun p : ℝ × NearPhase => ENNReal.ofReal (Fnu p)) =
        fun p => ⨆ n : ℕ, (univ ×ˢ Bn n).indicator (fun q => ENNReal.ofReal (Fnu q)) p := by
      funext p
      apply le_antisymm
      · obtain ⟨n, hn⟩ := exists_nat_ge ‖p.2.2‖
        have hmem : p ∈ (univ : Set ℝ) ×ˢ Bn n := ⟨trivial, hn⟩
        exact le_iSup_of_le n (by rw [Set.indicator_of_mem hmem])
      · refine iSup_le fun n => ?_
        by_cases hp : p ∈ (univ : Set ℝ) ×ˢ Bn n
        · rw [Set.indicator_of_mem hp]
        · rw [Set.indicator_of_notMem hp]; exact bot_le
    rw [hsup, lintegral_iSup]
    · exact lt_of_le_of_lt (iSup_le hnu_n_le) ENNReal.ofReal_lt_top
    · intro n
      exact (ENNReal.measurable_ofReal.comp hFnu_m).indicator (MeasurableSet.univ.prod (hBn_m n))
    · intro n m hnm p
      dsimp only
      by_cases hp : p ∈ (univ : Set ℝ) ×ˢ Bn n
      · have hpn : ‖p.2.2‖ ≤ (n : ℝ) := hp.2
        have hm : p ∈ (univ : Set ℝ) ×ˢ Bn m := ⟨trivial, hpn.trans (Nat.cast_le.mpr hnm)⟩
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hm]
      · rw [Set.indicator_of_notMem hp]; exact bot_le
  have hnu_ae : Fnu =ᵐ[μt.prod volume] (fun p : ℝ × NearPhase => nu M p.2.2 * g p.1 p.2 ^ 2 / M p.2.2) := by
    have hs : ∀ᵐ p : ℝ × NearPhase ∂(μt.prod volume), p.1 ∈ Ioc (0 : ℝ) t :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_fst)).mpr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact Eventually.of_forall fun _ => hs)
    filter_upwards [hs] with p hp
    simp only [Fnu, gT, if_pos (show p.1 ∈ Icc (0 : ℝ) t from ⟨hp.1.le, hp.2⟩)]
  have hnu_int : Integrable (fun p : ℝ × NearPhase => nu M p.2.2 * g p.1 p.2 ^ 2 / M p.2.2) (μt.prod volume) :=
    hFnu_int.congr hnu_ae
  -- Pass `hball_id n` to the limit `n → ∞` by dominated convergence
  have htend_phase : ∀ (f : NearPhase → ℝ), Integrable f →
      Tendsto (fun n : ℕ => ∫ z in Bn n, f z) atTop (𝓝 (∫ z : NearPhase, f z)) := by
    intro f hf
    have heq : (fun n : ℕ => ∫ z in Bn n, f z) = fun n => ∫ z : NearPhase, (Bn n).indicator f z :=
      funext fun n => (integral_indicator (hBn_m n)).symm
    rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f z‖)
      (fun n => hf.1.indicator (hBn_m n)) hf.norm
      (fun n => Eventually.of_forall fun z => by
        by_cases hz : z ∈ Bn n <;> simp [hz])
      (Eventually.of_forall fun z => ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge ‖z.2‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Set.indicator_of_mem (hN.trans (Nat.cast_le.mpr hn))]
  have htend_prod : ∀ (F : ℝ × NearPhase → ℝ), Integrable F (μt.prod volume) →
      Tendsto (fun n : ℕ => ∫ s in Ioc (0 : ℝ) t, ∫ z in Bn n, F (s, z))
        atTop (𝓝 (∫ s in Ioc (0 : ℝ) t, ∫ z : NearPhase, F (s, z))) := by
    intro F hF
    have h1 (n : ℕ) : (∫ s in Ioc (0 : ℝ) t, ∫ z in Bn n, F (s, z)) =
        ∫ p : ℝ × NearPhase, (univ ×ˢ Bn n).indicator F p ∂(μt.prod volume) := by
      rw [integral_prod _ (hF.indicator (MeasurableSet.univ.prod (hBn_m n)))]
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      dsimp only
      rw [← integral_indicator (hBn_m n)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      by_cases hz : z ∈ Bn n <;> simp [hz]
    have h2 : (∫ s in Ioc (0 : ℝ) t, ∫ z : NearPhase, F (s, z)) =
        ∫ p : ℝ × NearPhase, F p ∂(μt.prod volume) := (integral_prod _ hF).symm
    simp_rw [h1]; rw [h2]
    refine tendsto_integral_of_dominated_convergence (fun p => ‖F p‖)
      (fun n => hF.1.indicator (MeasurableSet.univ.prod (hBn_m n))) hF.norm
      (fun n => Eventually.of_forall fun p => by
        by_cases hp : p ∈ univ ×ˢ Bn n <;> simp [hp])
      (Eventually.of_forall fun p => ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge ‖p.2.2‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hmem : p ∈ (univ : Set ℝ) ×ˢ Bn n := ⟨trivial, hN.trans (Nat.cast_le.mpr hn)⟩
    rw [Set.indicator_of_mem hmem]
  have hlim_lhs := (htend_phase _ hgt_int).add ((htend_prod _ hFnu_int).const_mul 2)
  have hlim_rhs := (htend_phase _ hg0_int).add ((htend_prod _ hKgT_int).const_mul 2)
  have hlim_eq :
      (∫ z : NearPhase, g t z ^ 2 / M z.2) +
        2 * ∫ s in Ioc (0 : ℝ) t, ∫ z : NearPhase, Fnu (s, z) =
      (∫ z : NearPhase, g 0 z ^ 2 / M z.2) +
        2 * ∫ s in Ioc (0 : ℝ) t, ∫ z : NearPhase,
          linOpK M (fun w => gT s (z.1, w)) z.2 * gT s z / M z.2 :=
    tendsto_nhds_unique (hlim_lhs.congr fun n => hball_id n) hlim_rhs
  have hdiff_int : Integrable (fun p : ℝ × NearPhase =>
      nu M p.2.2 * g p.1 p.2 ^ 2 / M p.2.2 -
        linOpK M (fun w => g p.1 (p.2.1, w)) p.2.2 * g p.1 p.2 / M p.2.2) (μt.prod volume) :=
    hnu_int.sub hKg_int
  have hdiff_eq :
      (∫ s in Ioc (0 : ℝ) t, ∫ z : NearPhase,
          (nu M z.2 * g s z ^ 2 / M z.2 -
            linOpK M (fun w => g s (z.1, w)) z.2 * g s z / M z.2)) =
      (∫ s in Ioc (0 : ℝ) t, ∫ z : NearPhase, Fnu (s, z)) -
      (∫ s in Ioc (0 : ℝ) t, ∫ z : NearPhase,
        linOpK M (fun w => gT s (z.1, w)) z.2 * gT s z / M z.2) := by
    rw [← integral_prod _ hdiff_int, ← integral_prod _ hFnu_int,
      ← integral_prod _ hKgT_int, ← integral_sub hFnu_int hKgT_int]
    refine integral_congr_ae ?_
    filter_upwards [hnu_ae, hKg_ae] with p hp1 hp2
    have h1 : Fnu p = nu M p.2.2 * g p.1 p.2 ^ 2 / M p.2.2 := hp1
    have h2 : linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2 * gT p.1 p.2 / M p.2.2 =
        linOpK M (fun w => g p.1 (p.2.1, w)) p.2.2 * g p.1 p.2 / M p.2.2 := hp2
    change nu M p.2.2 * g p.1 p.2 ^ 2 / M p.2.2 -
        linOpK M (fun w => g p.1 (p.2.1, w)) p.2.2 * g p.1 p.2 / M p.2.2 =
      Fnu p - linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2 * gT p.1 p.2 / M p.2.2
    rw [h1, h2]
  refine ⟨hnu_int, hKg_int, ?_⟩
  rw [hdiff_eq]
  linarith

/-! ### Module 2A: Zero-Moment Preservation, Orthonormal 5-Basis, Schur `L²`, and Torus Shift -/

set_option maxHeartbeats 1600000 in
private lemma lin_zero_moments_preserved
    (hZ5 : ZhuCarlemanZ5) {m0 temp A T : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hA : 0 ≤ A) (hT : 0 ≤ T)
    {g : ℝ → NearPhase → ℝ}
    (hgm : Measurable (Function.uncurry g))
    (hgbd : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g s z| ≤ A)
    (hchar : ∀ z : NearPhase, ∀ s ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun r => linOpL (maxwellian m0 u temp)
        (fun w => g r ((shift3D r z).1, w)) z.2) volume 0 s ∧
      g s (shift3D s z) = g 0 z + ∫ r in (0 : ℝ)..s,
        linOpL (maxwellian m0 u temp) (fun w => g r ((shift3D r z).1, w)) z.2)
    (ψ : Vec3 → ℝ) (hψm : Measurable ψ) (hψb : ∀ v, |ψ v| ≤ ang v ^ 2)
    (hψinv : ∀ v w : Vec3, ∀ σ : Sphere2,
      ψ v + ψ w = ψ (vPost v w σ.1) + ψ (wPost v w σ.1))
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ z : NearPhase, ψ z.2 * g t z) = ∫ z : NearPhase, ψ z.2 * g 0 z := by
  let M := maxwellian m0 u temp
  obtain ⟨Ck, hCk, hrow⟩ := grad_row_estimate m0 temp u hm0 htemp
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMm : Measurable M := by unfold M maxwellian; fun_prop
  have hνm : Measurable (nu M) := by
    unfold nu
    exact (show Measurable (fun p : Vec3 × Vec3 => ‖p.1 - p.2‖ * M p.2) by fun_prop).stronglyMeasurable.integral_prod_right.measurable
  let KM7 := nearEnvelope 7 (m0, u, temp)
  have hKM7 : 0 ≤ KM7 := (mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp) (Real.exp_pos _)).le
  have hM7 : NearVBound 7 KM7 M := by
    refine ⟨hMm, fun v => ?_⟩
    rw [abs_of_pos (hMp v)]
    exact near_envelope_bound (by norm_num) (p := (m0, u, temp)) hm0 htemp v
  let J := ∫ w, nearWeight w
  have hJ : 0 ≤ J := integral_nonneg fun w => by unfold nearWeight; positivity
  let C7 := Real.sqrt (nearEnvelope (2 * 7) (m0, u, temp))
  have hC7 : 0 ≤ C7 := Real.sqrt_nonneg _
  let gT : ℝ → NearPhase → ℝ := fun s z => if s ∈ Icc (0 : ℝ) T then g s z else 0
  have hgTm : Measurable (Function.uncurry gT) :=
    Measurable.ite ((measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) T)).preimage measurable_fst)
      hgm measurable_const
  have hgTbd (s : ℝ) (z : NearPhase) : linXWeight M z.2 * |gT s z| ≤ A := by
    by_cases hs : s ∈ Icc (0 : ℝ) T
    · simp only [gT, if_pos hs]; exact hgbd s hs z
    · simp only [gT, if_neg hs, abs_zero, mul_zero]; exact hA
  have hKgTm : Measurable (fun p : ℝ × NearPhase =>
      linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2) :=
    lin_K_meas_phase hZ5 hm0 htemp hgTm fun s x =>
      ⟨A, hA, hgTm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
        fun v => hgTbd s (x, v)⟩
  have hLgT_dom (s : ℝ) (z : NearPhase) :
      |ψ z.2 * linOpL M (fun w => gT s (z.1, w)) z.2| ≤
        (2 * KM7 * J * C7 * A + C7 * (Ck * A)) * nearWeight z.2 := by
    have hslice : LinXBound M A (fun w => gT s (z.1, w)) :=
      ⟨hgTm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
        fun w => hgTbd s (z.1, w)⟩
    have hKslice : LinXBound M (Ck * A) (linOpK M (fun w => gT s (z.1, w))) :=
      lin_K_xBound hZ5 hm0 htemp hA hrow hslice
    have h7g := lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hA hslice
    have h7K := lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7)
      (mul_nonneg hCk.le hA) hKslice
    have hνle : |nu M z.2| ≤ 2 * ang z.2 * KM7 * J :=
      near_frequency_bound (by norm_num : (6 : ℝ) < 7) hKM7 hM7 z.2
    have h1 : ang z.2 ^ 2 * |nu M z.2 * gT s z| ≤ (2 * KM7 * J * C7 * A) * nearWeight z.2 := by
      rw [abs_mul]
      have hg7 : ang z.2 ^ (7 : ℝ) * |gT s z| ≤ C7 * A := h7g.2 z.2
      have ha := ang_pos z.2
      have hpow : ang z.2 ^ (7 : ℝ) = ang z.2 ^ 3 * (nearWeight z.2)⁻¹ := by
        rw [nearWeight_eq, Real.rpow_neg ha.le, inv_inv,
          ← Real.rpow_natCast (ang z.2) 3, ← Real.rpow_add ha]; norm_num
      have h3 : ang z.2 ^ 3 * |gT s z| ≤ C7 * A * nearWeight z.2 := by
        have hnw : 0 < nearWeight z.2 := by unfold nearWeight; positivity
        rw [hpow] at hg7
        have h4 : (ang z.2 ^ 3 * |gT s z|) * (nearWeight z.2)⁻¹ ≤ C7 * A := by linarith
        rwa [← div_eq_mul_inv, div_le_iff₀ hnw] at h4
      calc ang z.2 ^ 2 * (|nu M z.2| * |gT s z|)
          ≤ ang z.2 ^ 2 * ((2 * ang z.2 * KM7 * J) * |gT s z|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hνle (abs_nonneg _)) (sq_nonneg _)
        _ = (2 * KM7 * J) * (ang z.2 ^ 3 * |gT s z|) := by ring
        _ ≤ (2 * KM7 * J) * (C7 * A * nearWeight z.2) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = (2 * KM7 * J * C7 * A) * nearWeight z.2 := by ring
    have h2 : ang z.2 ^ 2 * |linOpK M (fun w => gT s (z.1, w)) z.2| ≤
        (C7 * (Ck * A)) * nearWeight z.2 := by
      have h2' := near_perturbation_weight (by norm_num : (6 : ℝ) < 7)
        (mul_nonneg hC7 (mul_nonneg hCk.le hA)) z.2 _ (h7K.2 z.2)
      linarith
    rw [abs_mul, linOpL]
    calc |ψ z.2| * |-nu M z.2 * gT s z + linOpK M (fun w => gT s (z.1, w)) z.2|
        ≤ ang z.2 ^ 2 * (|nu M z.2 * gT s z| + |linOpK M (fun w => gT s (z.1, w)) z.2|) := by
          refine mul_le_mul (hψb z.2) ?_ (abs_nonneg _) (sq_nonneg _)
          simpa only [neg_mul, abs_neg] using abs_add_le (-(nu M z.2 * gT s z)) _
      _ = ang z.2 ^ 2 * |nu M z.2 * gT s z| + ang z.2 ^ 2 * |linOpK M (fun w => gT s (z.1, w)) z.2| :=
          mul_add _ _ _
      _ ≤ (2 * KM7 * J * C7 * A) * nearWeight z.2 + (C7 * (Ck * A)) * nearWeight z.2 :=
          add_le_add h1 h2
      _ = (2 * KM7 * J * C7 * A + C7 * (Ck * A)) * nearWeight z.2 := by ring
  obtain ⟨hW_phase, _⟩ := near_lift_integral nearWeight
    (by unfold nearWeight; fun_prop) nearWeight_integrable
  let μt : Measure ℝ := volume.restrict (Ioc (0 : ℝ) t)
  have h1_μt : Integrable (fun _ : ℝ => (1 : ℝ)) μt := integrableOn_const (by simp)
  have hF_meas : Measurable (fun p : NearPhase × ℝ =>
      ψ p.1.2 * linOpL M (fun w => gT p.2 ((shift3D p.2 p.1).1, w)) p.1.2) := by
    have h1 : Measurable (fun p : NearPhase × ℝ => gT p.2 (shift3D p.2 p.1)) :=
      hgTm.comp (measurable_snd.prodMk (near_shift3D_meas.comp (measurable_snd.prodMk measurable_fst)))
    have h2 : Measurable (fun p : NearPhase × ℝ =>
        linOpK M (fun w => gT p.2 ((shift3D p.2 p.1).1, w)) p.1.2) := by
      change Measurable ((fun q : ℝ × NearPhase => linOpK M (fun w => gT q.1 (q.2.1, w)) q.2.2) ∘
        (fun p : NearPhase × ℝ => (p.2, ((shift3D p.2 p.1).1, p.1.2))))
      exact hKgTm.comp lin_shift_arg_meas_4
    have hL : Measurable (fun p : NearPhase × ℝ =>
        linOpL M (fun w => gT p.2 ((shift3D p.2 p.1).1, w)) p.1.2) := by
      have heq : (fun p : NearPhase × ℝ => linOpL M (fun w => gT p.2 ((shift3D p.2 p.1).1, w)) p.1.2) =
          fun p => -nu M p.1.2 * gT p.2 (shift3D p.2 p.1) +
            linOpK M (fun w => gT p.2 ((shift3D p.2 p.1).1, w)) p.1.2 := by
        funext p; rfl
      rw [heq]
      exact (((hνm.comp measurable_fst.snd).neg).mul h1).add h2
    exact (hψm.comp measurable_fst.snd).mul hL
  have hF_int : Integrable (fun p : NearPhase × ℝ =>
      ψ p.1.2 * linOpL M (fun w => gT p.2 ((shift3D p.2 p.1).1, w)) p.1.2)
      ((volume : Measure NearPhase).prod μt) := by
    refine ((hW_phase.const_mul (2 * KM7 * J * C7 * A + C7 * (Ck * A))).mul_prod h1_μt).mono'
      hF_meas.aestronglyMeasurable ?_
    filter_upwards with p
    rw [mul_one, Real.norm_eq_abs]
    exact hLgT_dom p.2 (shift3D p.2 p.1)
  have hswap := integral_integral_swap
    (f := fun (z : NearPhase) (s : ℝ) =>
      ψ z.2 * linOpL M (fun w => gT s ((shift3D s z).1, w)) z.2) hF_int
  have hslice_zero (s : ℝ) (hs : s ∈ Ioc (0 : ℝ) t) :
      (∫ z : NearPhase, ψ z.2 * linOpL M (fun w => gT s ((shift3D s z).1, w)) z.2) = 0 := by
    have hsh : (∫ z : NearPhase, ψ z.2 * linOpL M (fun w => gT s ((shift3D s z).1, w)) z.2) =
        ∫ z : NearPhase, ψ z.2 * linOpL M (fun w => gT s (z.1, w)) z.2 :=
      (near_shift_mp s).integral_comp (near_shift_equiv s).measurableEmbedding
        (fun z : NearPhase => ψ z.2 * linOpL M (fun w => gT s (z.1, w)) z.2)
    rw [hsh]
    have hFs_int : Integrable (fun z : NearPhase => ψ z.2 * linOpL M (fun w => gT s (z.1, w)) z.2) := by
      have hm1 : Measurable (fun z : NearPhase => gT s z) :=
        hgTm.comp (measurable_const.prodMk measurable_id)
      have hm2 : Measurable (fun z : NearPhase => linOpK M (fun w => gT s (z.1, w)) z.2) := by
        change Measurable ((fun p : ℝ × NearPhase => linOpK M (fun w => gT p.1 (p.2.1, w)) p.2.2) ∘
          (fun z : NearPhase => (s, z)))
        exact hKgTm.comp (measurable_const.prodMk measurable_id)
      have hmL : Measurable (fun z : NearPhase => linOpL M (fun w => gT s (z.1, w)) z.2) := by
        change Measurable (fun z : NearPhase => -nu M z.2 * gT s z + linOpK M (fun w => gT s (z.1, w)) z.2)
        exact (((hνm.comp measurable_snd).neg).mul hm1).add hm2
      refine (hW_phase.const_mul (2 * KM7 * J * C7 * A + C7 * (Ck * A))).mono'
        ((hψm.comp measurable_snd).mul hmL).aestronglyMeasurable ?_
      filter_upwards with z; rw [Real.norm_eq_abs]; exact hLgT_dom s z
    rw [Measure.volume_eq_prod, integral_prod _ hFs_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    have hslice : LinXBound M A (fun w => gT s (x, w)) :=
      ⟨hgTm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
        fun w => hgTbd s (x, w)⟩
    have h7 := lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hA hslice
    exact (lin_integral_mul_L_eq_zero (by norm_num : (6 : ℝ) < 7) hm0 htemp
      (mul_nonneg hC7 hA) h7 ψ hψm hψb hψinv).2
  have hRHS_zero : (∫ z : NearPhase, ∫ s in Ioc (0 : ℝ) t,
      ψ z.2 * linOpL M (fun w => gT s ((shift3D s z).1, w)) z.2) = 0 := by
    rw [hswap]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs => hslice_zero s hs
  have hg0_int : Integrable (fun z : NearPhase => ψ z.2 * g 0 z) := by
    refine (hW_phase.const_mul (C7 * A)).mono'
      ((hψm.comp measurable_snd).mul (hgm.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul, mul_comm]
    have hslice : LinXBound M A (fun w => g 0 (z.1, w)) :=
      ⟨hgm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)),
        fun w => hgbd 0 ⟨le_rfl, hT⟩ (z.1, w)⟩
    have h7 := lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hA hslice
    exact (mul_le_mul_of_nonneg_left (hψb z.2) (abs_nonneg _)).trans
      (near_perturbation_weight (by norm_num : (6 : ℝ) < 7) (mul_nonneg hC7 hA) z.2 (g 0 z) (h7.2 z.2))
  have hsh_t : (∫ z : NearPhase, ψ z.2 * g t z) = ∫ z : NearPhase, ψ z.2 * g t (shift3D t z) :=
    ((near_shift_mp t).integral_comp (near_shift_equiv t).measurableEmbedding
      (fun z : NearPhase => ψ z.2 * g t z)).symm
  rw [hsh_t]
  have hpt (z : NearPhase) :
      ψ z.2 * g t (shift3D t z) = ψ z.2 * g 0 z +
        ∫ s in Ioc (0 : ℝ) t, ψ z.2 * linOpL M (fun w => gT s ((shift3D s z).1, w)) z.2 := by
    have hc := (hchar z t ht).2
    rw [hc, mul_add, intervalIntegral.integral_of_le ht.1, ← integral_const_mul]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have hs' : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have heq : (fun w => gT s ((shift3D s z).1, w)) = fun w => g s ((shift3D s z).1, w) := by
      funext w; simp only [gT, if_pos hs']
    rw [heq]
  simp_rw [hpt]
  rw [integral_add hg0_int hF_int.integral_prod_left, hRHS_zero, add_zero]

private lemma lin_zero_moments_all
    (hZ5 : ZhuCarlemanZ5) {m0 temp A T : ℝ} {u : Vec3}
    (hm0 : 0 < m0) (htemp : 0 < temp) (hA : 0 ≤ A) (hT : 0 ≤ T)
    {g : ℝ → NearPhase → ℝ}
    (hgm : Measurable (Function.uncurry g))
    (hgbd : ∀ s ∈ Icc (0 : ℝ) T, ∀ z, linXWeight (maxwellian m0 u temp) z.2 * |g s z| ≤ A)
    (hchar : ∀ z : NearPhase, ∀ s ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun r => linOpL (maxwellian m0 u temp)
        (fun w => g r ((shift3D r z).1, w)) z.2) volume 0 s ∧
      g s (shift3D s z) = g 0 z + ∫ r in (0 : ℝ)..s,
        linOpL (maxwellian m0 u temp) (fun w => g r ((shift3D r z).1, w)) z.2)
    (h0 : NearZeroMoments (g 0)) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    NearZeroMoments (g t) := by
  have hm := lin_zero_moments_preserved hZ5 hm0 htemp hA hT hgm hgbd hchar
    (fun _ => (1 : ℝ)) measurable_const
    (fun v => by rw [abs_one, ang_sq]; linarith [sq_nonneg ‖v‖])
    (fun _ _ _ => rfl) t ht
  have he := lin_zero_moments_preserved hZ5 hm0 htemp hA hT hgm hgbd hchar
    (fun v => ‖v‖ ^ 2) (by fun_prop)
    (fun v => by rw [abs_of_nonneg (sq_nonneg _), ang_sq]; linarith)
    (fun v w σ => (norm_sq_vPost_add_wPost v w σ).symm) t ht
  refine ⟨?_, ?_, ?_⟩
  · simpa only [mass3D, one_mul] using hm.trans (by simpa only [mass3D, one_mul] using h0.1)
  · ext j
    have hcomp : ∀ (f : NearPhase → ℝ), Measurable f →
        (∀ z, linXWeight (maxwellian m0 u temp) z.2 * |f z| ≤ A) →
        (∫ z : NearPhase, f z • z.2) j = ∫ z : NearPhase, z.2 j * f z := by
      intro f hfm hfb
      let L : Vec3 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) j
      have hfi : Integrable (fun z : NearPhase => f z • z.2) := by
        let C7 := Real.sqrt (nearEnvelope (2 * 7) (m0, u, temp))
        obtain ⟨hW_phase, _⟩ := near_lift_integral nearWeight
          (by unfold nearWeight; fun_prop) nearWeight_integrable
        refine (hW_phase.const_mul (C7 * A)).mono' (hfm.smul measurable_snd).aestronglyMeasurable ?_
        filter_upwards with z
        rw [norm_smul, Real.norm_eq_abs]
        have hnv : ‖z.2‖ ≤ ang z.2 ^ 2 := by rw [ang_sq]; nlinarith [sq_nonneg (‖z.2‖ - 1)]
        have h7 := lin_xBound_to_nearVBound hm0 htemp (by norm_num : (0 : ℝ) ≤ 7) hA
          ⟨hfm.comp (measurable_const.prodMk measurable_id), fun w => hfb (z.1, w)⟩
        exact (mul_le_mul_of_nonneg_left hnv (abs_nonneg _)).trans
          (near_perturbation_weight (by norm_num : (6 : ℝ) < 7)
            (mul_nonneg (Real.sqrt_nonneg _) hA) z.2 (f z) (h7.2 z.2))
      have hL := L.integral_comp_comm hfi
      simpa only [L, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul, mul_comm] using hL.symm
    change (∫ z : NearPhase, g t z • z.2) j = (0 : Vec3) j
    rw [PiLp.zero_apply,
      hcomp (g t) (hgm.comp (measurable_const.prodMk measurable_id)) (hgbd t ht)]
    have hpj := lin_zero_moments_preserved hZ5 hm0 htemp hA hT hgm hgbd hchar
      (fun v => v j) (by fun_prop)
      (fun v => by
        have h1 : |v j| ≤ ‖v‖ := by
          simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j
        have h2 : ‖v‖ ≤ ang v ^ 2 := by rw [ang_sq]; nlinarith [sq_nonneg (‖v‖ - 1)]
        exact h1.trans h2)
      (fun v w σ => by
        have hv' : vPost v w σ.1 + wPost v w σ.1 = v + w := by
          unfold vPost wPost; module
        have h1 := congrArg (fun x : Vec3 => x j) hv'
        simpa only [PiLp.add_apply] using h1.symm) t ht
    rw [hpj, ← hcomp (g 0) (hgm.comp (measurable_const.prodMk measurable_id)) (hgbd 0 ⟨le_rfl, hT⟩)]
    change (momentum3D (g 0)) j = 0
    rw [h0.2.1, PiLp.zero_apply]
  · exact he.trans h0.2.2

/-- Raw orthogonal 5-basis of hydrodynamic invariants centered at `(u, temp)`. -/
private noncomputable def linRawBasis (u : Vec3) (temp : ℝ) : Fin 5 → Vec3 → ℝ
  | ⟨0, _⟩ => fun _ => 1
  | ⟨1, _⟩ => fun v => v 0 - u 0
  | ⟨2, _⟩ => fun v => v 1 - u 1
  | ⟨3, _⟩ => fun v => v 2 - u 2
  | ⟨4, _⟩ => fun v => ‖v - u‖ ^ 2 - 3 * temp

private lemma linRawBasis_cont (u : Vec3) (temp : ℝ) (i : Fin 5) :
    Continuous (linRawBasis u temp i) := by
  fin_cases i <;> unfold linRawBasis <;> fun_prop

private lemma linRawBasis_bound (u : Vec3) (temp : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ i : Fin 5, ∀ v : Vec3, |linRawBasis u temp i v| ≤ C * ang v ^ 2 := by
  let C : ℝ := 2 + 2 * ‖u‖ + 2 * ‖u‖ ^ 2 + 3 * |temp|
  refine ⟨C, by unfold C; positivity, fun i v => ?_⟩
  have h1 : 1 ≤ ang v ^ 2 := one_le_pow₀ (one_le_ang v)
  have hnv : ‖v‖ ≤ ang v ^ 2 := by rw [ang_sq]; nlinarith [sq_nonneg (‖v‖ - 1)]
  have hnv2 : ‖v‖ ^ 2 ≤ ang v ^ 2 := by rw [ang_sq]; linarith
  have hC1 : 1 ≤ C := by unfold C; nlinarith [norm_nonneg u, abs_nonneg temp]
  fin_cases i <;> dsimp only [linRawBasis]
  · rw [abs_one]; nlinarith
  · have hj : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have huj : |u 0| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
    have htri := abs_sub (v 0) (u 0)
    unfold C; nlinarith [norm_nonneg u, abs_nonneg temp]
  · have hj : |v 1| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 1
    have huj : |u 1| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
    have htri := abs_sub (v 1) (u 1)
    unfold C; nlinarith [norm_nonneg u, abs_nonneg temp]
  · have hj : |v 2| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 2
    have huj : |u 2| ≤ ‖u‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u 2
    have htri := abs_sub (v 2) (u 2)
    unfold C; nlinarith [norm_nonneg u, abs_nonneg temp]
  · have hvu : ‖v - u‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * ‖u‖ ^ 2 := by
      have htri := norm_sub_le v u
      nlinarith [sq_nonneg (‖v‖ - ‖u‖), norm_nonneg (v - u)]
    have htri := abs_sub (‖v - u‖ ^ 2) (3 * temp)
    rw [abs_of_nonneg (sq_nonneg ‖v - u‖), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at htri
    unfold C; nlinarith [norm_nonneg u, abs_nonneg temp]

set_option maxHeartbeats 1600000 in
private lemma linRawBasis_ortho_and_pos
    {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) :
    let M := maxwellian m0 u temp
    (∀ i j : Fin 5, Integrable (fun v : Vec3 => linRawBasis u temp i v * linRawBasis u temp j v * M v)) ∧
    (∀ i j : Fin 5, i ≠ j →
      (∫ v : Vec3, linRawBasis u temp i v * linRawBasis u temp j v * M v) = 0) ∧
    (∀ i : Fin 5, 0 < ∫ v : Vec3, linRawBasis u temp i v ^ 2 * M v) := by
  intro M
  have hMp (v : Vec3) : 0 < M v := maxwellian_pos hm0 htemp u v
  have hMc : Continuous M := by unfold M maxwellian; fun_prop
  obtain ⟨Cb, hCb, hbd⟩ := linRawBasis_bound u temp
  let K8 := nearEnvelope 8 (m0, u, temp)
  have hK8 : 0 ≤ K8 := (mul_pos (nearPref_pos (p := (m0, u, temp)) hm0 htemp) (Real.exp_pos _)).le
  have hint (i j : Fin 5) :
      Integrable (fun v : Vec3 => linRawBasis u temp i v * linRawBasis u temp j v * M v) := by
    refine (nearWeight_integrable.const_mul (Cb ^ 2 * K8)).mono'
      (((linRawBasis_cont u temp i).mul (linRawBasis_cont u temp j)).mul hMc).measurable.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hMp v)]
    have hM8 : ang v ^ (8 : ℝ) * M v ≤ K8 :=
      near_envelope_bound (by norm_num) (p := (m0, u, temp)) hm0 htemp v
    have hpow : ang v ^ 2 * ang v ^ 2 * M v ≤ K8 * nearWeight v := by
      have ha := ang_pos v
      have hnw : 0 < nearWeight v := by unfold nearWeight; positivity
      have heq : (ang v ^ 2 * ang v ^ 2 * M v) * (nearWeight v)⁻¹ = ang v ^ (8 : ℝ) * M v := by
        rw [nearWeight_eq, Real.rpow_neg ha.le, inv_inv]
        have h1 : ang v ^ 2 * ang v ^ 2 * ang v ^ (4 : ℝ) = ang v ^ (8 : ℝ) := by
          rw [← Real.rpow_natCast (ang v) 2, ← Real.rpow_add ha, ← Real.rpow_add ha]; norm_num
        rw [mul_right_comm, ← h1]
      rwa [← div_le_iff₀ hnw, div_eq_mul_inv, heq]
    calc |linRawBasis u temp i v| * |linRawBasis u temp j v| * M v
        ≤ (Cb * ang v ^ 2) * (Cb * ang v ^ 2) * M v :=
          mul_le_mul_of_nonneg_right (mul_le_mul (hbd i v) (hbd j v) (abs_nonneg _) (by positivity))
            (hMp v).le
      _ = Cb ^ 2 * (ang v ^ 2 * ang v ^ 2 * M v) := by ring
      _ ≤ Cb ^ 2 * (K8 * nearWeight v) := mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = Cb ^ 2 * K8 * nearWeight v := by ring
  -- Helper: oddness under coordinate reflection around `u`
  have hodd : ∀ (j : Fin 3) (F : Vec3 → ℝ),
      (∀ w : Vec3, F (WithLp.toLp 2 (Function.update (WithLp.ofLp w) j (-w j))) = -F w) →
      (∫ v : Vec3, F (v - u) * M v) = 0 := by
    intro j F hF
    let M0 := maxwellian m0 0 temp
    have hshift : (∫ v : Vec3, F (v - u) * M v) = ∫ w : Vec3, F w * M0 w := by
      have h1 := integral_add_right_eq_self (μ := volume) (fun w : Vec3 => F w * M0 w) (-u)
      have heq : (fun w : Vec3 => F (w + -u) * M0 (w + -u)) = fun v => F (v - u) * M v := by
        funext v
        have hsub : v + -u = v - u := sub_eq_add_neg v u |>.symm
        rw [hsub]
        unfold M0 M maxwellian
        simp only [sub_zero]
      rw [heq] at h1
      exact h1
    rw [hshift]
    -- Coordinate reflection linear isometry `R_j`
    let Rlin : Vec3 →ₗ[ℝ] Vec3 :=
      { toFun := fun w => WithLp.toLp 2 (Function.update (WithLp.ofLp w) j (-w j))
        map_add' := fun x y => by
          ext k; by_cases hk : k = j <;> simp [hk, Function.update] <;> ring
        map_smul' := fun c x => by
          ext k; by_cases hk : k = j <;> simp [hk, Function.update] }
    let Riso : Vec3 ≃ₗᵢ[ℝ] Vec3 :=
      { Rlin with
        invFun := Rlin
        left_inv := fun w => by
          ext k; by_cases hk : k = j <;> simp [Rlin, hk, Function.update]
        right_inv := fun w => by
          ext k; by_cases hk : k = j <;> simp [Rlin, hk, Function.update]
        norm_map' := fun w => by
          have hnorm : ‖Rlin w‖ ^ 2 = ‖w‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k = j <;> simp [Rlin, hk, Function.update]
          have h1 := congrArg Real.sqrt hnorm
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h1 }
    have hcomp := (Riso.measurePreserving).integral_comp
      Riso.toHomeomorph.measurableEmbedding (fun w => F w * M0 w)
    have hneg : (fun w => F (Riso w) * M0 (Riso w)) = fun w => -(F w * M0 w) := by
      funext w
      have hFn : F (Riso w) = -F w := hF w
      have hMn : M0 (Riso w) = M0 w := by
        unfold M0 maxwellian
        simp only [sub_zero, Riso.norm_map]
      rw [hFn, hMn]; ring
    rw [hneg, integral_neg] at hcomp
    linarith
  have h04 : (∫ v : Vec3, (1 : ℝ) * (‖v - u‖ ^ 2 - 3 * temp) * M v) = 0 := by
    let M0 := maxwellian m0 0 temp
    have hshift : (∫ v : Vec3, (1 : ℝ) * (‖v - u‖ ^ 2 - 3 * temp) * M v) =
        ∫ w : Vec3, (‖w‖ ^ 2 - 3 * temp) * M0 w := by
      have h1 := integral_add_right_eq_self (μ := volume) (fun w : Vec3 => (‖w‖ ^ 2 - 3 * temp) * M0 w) (-u)
      have heq : (fun w : Vec3 => (‖w + -u‖ ^ 2 - 3 * temp) * M0 (w + -u)) =
          fun v => (1 : ℝ) * (‖v - u‖ ^ 2 - 3 * temp) * M v := by
        funext v
        have hsub : v + -u = v - u := (sub_eq_add_neg v u).symm
        rw [hsub, one_mul]; unfold M0 M maxwellian; simp only [sub_zero]
      rw [heq] at h1; exact h1
    rw [hshift]
    obtain ⟨hi0, _, hi2, hE⟩ := near_maxwellian_moments hm0 htemp (0 : Vec3)
    have hM0 : (∫ w, M0 w) = m0 := integral_maxwellian htemp 0
    have heq : (fun w : Vec3 => (‖w‖ ^ 2 - 3 * temp) * M0 w) =
        fun w => ‖w‖ ^ 2 * M0 w - (3 * temp) * M0 w := by funext w; ring
    rw [heq, integral_sub hi2 (hi0.const_mul _), integral_const_mul, hE, hM0]
    simp; ring
  refine ⟨hint, ?_, ?_⟩
  · intro i j hij
    -- Exploit symmetry `i * j = j * i` and handle all pairs
    have hpair : ∀ (a b : Fin 5), a < b →
        (∫ v : Vec3, linRawBasis u temp a v * linRawBasis u temp b v * M v) = 0 := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp at hab
      · exact hodd 0 (fun w => 1 * w 0) (fun w => by simp [Function.update])
      · exact hodd 1 (fun w => 1 * w 1) (fun w => by simp [Function.update])
      · exact hodd 2 (fun w => 1 * w 2) (fun w => by simp [Function.update])
      · exact h04
      · exact hodd 0 (fun w => w 0 * w 1) (fun w => by simp [Function.update])
      · exact hodd 0 (fun w => w 0 * w 2) (fun w => by simp [Function.update])
      · refine hodd 0 (fun w => w 0 * (‖w‖ ^ 2 - 3 * temp)) (fun w => ?_)
        have hn : ‖(WithLp.toLp 2 (Function.update (WithLp.ofLp w) 0 (-w 0)) : Vec3)‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ => by by_cases hk : k = 0 <;> simp [hk, Function.update]
        simp only [hn, Function.update_self]; ring
      · exact hodd 1 (fun w => w 1 * w 2) (fun w => by simp [Function.update])
      · refine hodd 1 (fun w => w 1 * (‖w‖ ^ 2 - 3 * temp)) (fun w => ?_)
        have hn : ‖(WithLp.toLp 2 (Function.update (WithLp.ofLp w) 1 (-w 1)) : Vec3)‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ => by by_cases hk : k = 1 <;> simp [hk, Function.update]
        simp only [hn, Function.update_self]; ring
      · refine hodd 2 (fun w => w 2 * (‖w‖ ^ 2 - 3 * temp)) (fun w => ?_)
        have hn : ‖(WithLp.toLp 2 (Function.update (WithLp.ofLp w) 2 (-w 2)) : Vec3)‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Finset.sum_congr rfl fun k _ => by by_cases hk : k = 2 <;> simp [hk, Function.update]
        simp only [hn, Function.update_self]; ring
    rcases lt_or_gt_of_ne hij with h | h
    · exact hpair i j h
    · have hcomm : (fun v => linRawBasis u temp i v * linRawBasis u temp j v * M v) =
          fun v => linRawBasis u temp j v * linRawBasis u temp i v * M v := by funext v; ring
      rw [hcomm]; exact hpair j i h
  · intro i
    have hcont : Continuous (fun v : Vec3 => linRawBasis u temp i v ^ 2 * M v) :=
      ((linRawBasis_cont u temp i).pow 2).mul hMc
    have hnn : ∀ v : Vec3, 0 ≤ linRawBasis u temp i v ^ 2 * M v := fun v =>
      mul_nonneg (sq_nonneg _) (hMp v).le
    have hi_int : Integrable (fun v : Vec3 => linRawBasis u temp i v ^ 2 * M v) := by
      simpa only [sq] using hint i i
    have hpos_pt : ∃ v0 : Vec3, 0 < linRawBasis u temp i v0 ^ 2 * M v0 := by
      fin_cases i
      · exact ⟨u, by simp [linRawBasis, hMp u]⟩
      · refine ⟨u + stdBasis 0, mul_pos (sq_pos_of_ne_zero ?_) (hMp _)⟩
        simp [linRawBasis, stdBasis]
      · refine ⟨u + stdBasis 1, mul_pos (sq_pos_of_ne_zero ?_) (hMp _)⟩
        simp [linRawBasis, stdBasis]
      · refine ⟨u + stdBasis 2, mul_pos (sq_pos_of_ne_zero ?_) (hMp _)⟩
        simp [linRawBasis, stdBasis]
      · refine ⟨u, mul_pos (sq_pos_of_ne_zero ?_) (hMp _)⟩
        simp [linRawBasis]; linarith
    obtain ⟨v0, hv0⟩ := hpos_pt
    have hne : (∫ v : Vec3, linRawBasis u temp i v ^ 2 * M v) ≠ 0 := by
      intro hzero
      have hae := (integral_eq_zero_iff_of_nonneg hnn hi_int).mp hzero
      have hconst := hcont.ae_eq_iff_eq volume continuous_const |>.mp hae
      have h0 : linRawBasis u temp i v0 ^ 2 * M v0 = 0 := congrFun hconst v0
      linarith
    exact lt_of_le_of_ne (integral_nonneg hnn) (Ne.symm hne)

/-- Normalized orthonormal 5-basis in `L²(M)`. -/
private noncomputable def linBasis (m0 temp : ℝ) (u : Vec3) (i : Fin 5) (v : Vec3) : ℝ :=
  (Real.sqrt (∫ w : Vec3, linRawBasis u temp i w ^ 2 * maxwellian m0 u temp w))⁻¹ *
    linRawBasis u temp i v

private lemma linBasis_orthonormal
    {m0 temp : ℝ} {u : Vec3} (hm0 : 0 < m0) (htemp : 0 < temp) (i j : Fin 5) :
    (∫ v : Vec3, linBasis m0 temp u i v * linBasis m0 temp u j v * maxwellian m0 u temp v) =
      if i = j then 1 else 0 := by
  obtain ⟨hint, hortho, hpos⟩ := linRawBasis_ortho_and_pos hm0 htemp (u := u)
  let M := maxwellian m0 u temp
  let ci := (Real.sqrt (∫ w, linRawBasis u temp i w ^ 2 * M w))⁻¹
  let cj := (Real.sqrt (∫ w, linRawBasis u temp j w ^ 2 * M w))⁻¹
  have heq : (fun v => linBasis m0 temp u i v * linBasis m0 temp u j v * M v) =
      fun v => (ci * cj) * (linRawBasis u temp i v * linRawBasis u temp j v * M v) := by
    funext v; unfold linBasis ci cj M; ring
  rw [heq, integral_const_mul]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    have hpi := hpos i
    have hsq : ∫ v, linRawBasis u temp i v * linRawBasis u temp i v * M v =
        ∫ v, linRawBasis u temp i v ^ 2 * M v := by
      refine integral_congr_ae (Eventually.of_forall fun v => by ring)
    rw [hsq]
    unfold ci
    rw [← mul_inv, Real.mul_self_sqrt hpi.le, inv_mul_cancel₀ hpi.ne']
  · rw [if_neg hij, hortho i j hij, mul_zero]

end BoltzmannRelaxation
