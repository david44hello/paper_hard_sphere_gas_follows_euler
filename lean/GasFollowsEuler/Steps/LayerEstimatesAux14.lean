-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux13

@[expose] public section

/-! # Tools for the initial layer, 14: Gaussian tails of a solution near local equilibrium -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- Comparison with a barrier for a linear differential inequality. -/
lemma barrier1 {a t : ℝ} (hat : a ≤ t) {y q N Ψ Ψ' : ℝ → ℝ} (hq : IntervalIntegrable q volume a t)
    (hy : ∀ s ∈ Icc a t, y s = y a + ∫ r in a..s, q r) (hN : IntervalIntegrable N volume a t) (hN0 : ∀ s ∈ Icc a t, 0 ≤ N s)
    (hΨ : ∀ s ∈ Icc a t, HasDerivAt Ψ (Ψ' s) s) (hΨ' : Continuous Ψ') (h0 : y a ≤ Ψ a)
    (hle : ∀ᵐ s ∂(volume.restrict (Icc a t)), q s + N s * y s ≤ Ψ' s + N s * Ψ s) : y t ≤ Ψ t := by
  set T := t - a with hT
  have hT0 : 0 ≤ T := sub_nonneg.mpr hat
  have hmem : ∀ r ∈ Icc 0 T, a + r ∈ Icc a t := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩
  set z : ℝ → ℝ := fun r => y (a + r) - Ψ (a + r) with hz
  set w : ℝ → ℝ := fun r => q (a + r) - Ψ' (a + r) with hw
  have hshift : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume a t → IntervalIntegrable (fun r => g (a + r)) volume 0 T := by
    intro g hg
    have := hg.comp_add_left a
    rwa [sub_self] at this
  have hw_int : IntervalIntegrable w volume 0 T := (hshift hq).sub (hshift (hΨ'.intervalIntegrable a t))
  have hN' := hshift hN
  have hz_eq : ∀ s ∈ Icc 0 T, z s = z 0 + ∫ r in (0 : ℝ)..s, w r := by
    intro s hs
    have h1 := hy (a + s) (hmem s hs)
    have h2 : ∫ r in a..(a + s), Ψ' r = Ψ (a + s) - Ψ a := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hΨ r ?_) (hΨ'.intervalIntegrable _ _)
      rw [uIcc_of_le (by linarith [hs.1])] at hr
      exact ⟨hr.1, hr.2.trans (hmem s hs).2⟩
    have hqs : IntervalIntegrable q volume a (a + s) := hq.mono_set (by
      rw [uIcc_of_le (by linarith [hs.1]), uIcc_of_le hat]; exact Icc_subset_Icc_right (hmem s hs).2)
    have h3 : ∫ r in (0 : ℝ)..s, w r = ∫ r in a..(a + s), (q r - Ψ' r) := by
      have := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := s) (fun r => q r - Ψ' r) a
      rw [add_zero] at this; exact this
    rw [h3, intervalIntegral.integral_sub hqs (hΨ'.intervalIntegrable _ _), h2]
    simp only [hz, add_zero]
    rw [h1]; ring
  have hz_cont : ContinuousOn z (uIcc 0 T) := by
    have h1 : ContinuousOn (fun s => z 0 + ∫ r in (0 : ℝ)..s, w r) (uIcc 0 T) := by
      refine continuousOn_const.add (intervalIntegral.continuousOn_primitive_interval ?_)
      rw [uIcc_of_le hT0]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT0).mp hw_int
    refine h1.congr fun s hs => ?_
    rw [uIcc_of_le hT0] at hs; exact hz_eq s hs
  have hNz : IntervalIntegrable (fun r => N (a + r) * z r) volume 0 T := hN'.mul_continuousOn hz_cont
  have hP : IntervalIntegrable (fun r => w r + N (a + r) * z r) volume 0 T := hw_int.add hNz
  have hd := duhamel_eq_ac hT0 (y := z) (P := fun r => w r + N (a + r) * z r) (N := fun r => N (a + r))
    (fun r hr => hN0 _ (hmem r hr)) hN' hP hNz (fun s hs => by
      rw [hz_eq s hs]; congr 1; refine intervalIntegral.integral_congr fun r _ => ?_
      ring)
  have hneg : ∀ᵐ r ∂(volume.restrict (Icc 0 T)), w r + N (a + r) * z r ≤ 0 := by
    have hmp : MeasurePreserving (fun r : ℝ => a + r) (volume.restrict (Icc 0 T)) (volume.restrict (Icc a t)) := by
      have h1 := (measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage (s := Icc a t) measurableSet_Icc
      have h2 : (fun r : ℝ => a + r) ⁻¹' Icc a t = Icc 0 T := by
        ext r; simp only [mem_preimage, mem_Icc]
        constructor
        · rintro ⟨h3, h4⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨h3, h4⟩; exact ⟨by linarith, by linarith⟩
      rwa [h2] at h1
    filter_upwards [hmp.quasiMeasurePreserving.ae hle] with r hr
    simp only [hw, hz]; linarith
  have hint : ∫ s in Icc 0 T, Real.exp (-(∫ τ in Icc s T, N (a + τ))) * (w s + N (a + s) * z s) ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [hneg] with r hr
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hr
  have hz0 : z 0 ≤ 0 := by simp only [hz, add_zero]; linarith
  have hfin : z T ≤ 0 := by
    rw [hd]
    have := mul_nonpos_of_nonpos_of_nonneg hz0 (Real.exp_pos (-(∫ τ in Icc (0 : ℝ) T, N (a + τ)))).le
    linarith
  have : a + T = t := by rw [hT]; ring
  simp only [hz, this] at hfin
  linarith

lemma barrier2 {a t : ℝ} (hat : a ≤ t) {y q N Ψ Ψ' : ℝ → ℝ} (hq : IntervalIntegrable q volume a t)
    (hy : ∀ s ∈ Icc a t, y s = y a + ∫ r in a..s, q r) (hN : IntervalIntegrable N volume a t) (hN0 : ∀ s ∈ Icc a t, 0 ≤ N s)
    (hΨ : ∀ s ∈ Icc a t, HasDerivAt Ψ (Ψ' s) s) (hΨ' : Continuous Ψ') (h0 : |y a| ≤ Ψ a)
    (hle : ∀ᵐ s ∂(volume.restrict (Icc a t)), |q s + N s * y s| ≤ Ψ' s + N s * Ψ s) : |y t| ≤ Ψ t := by
  rw [abs_le]
  constructor
  · have h1 := barrier1 hat (y := fun s => -y s) (q := fun s => -q s) hq.neg (fun s hs => by
        rw [hy s hs, intervalIntegral.integral_neg]; ring) hN hN0 hΨ hΨ' ((neg_le_abs _).trans h0) (by
      filter_upwards [hle] with s hs
      have := (abs_le.mp hs).1; linarith)
    linarith
  · exact barrier1 hat hq hy hN hN0 hΨ hΨ' ((le_abs_self _).trans h0) (by
      filter_upwards [hle] with s hs
      exact (le_abs_self _).trans hs)

/-- The barrier along one path, with real numbers only. -/
lemma gt_path {a t γ ν η ε ρ bb L c α P G : ℝ} (hat : a ≤ t) {y d D q N : ℝ → ℝ} (hγ : γ = ν * η) (hν : 0 < ν) (hη : 0 < η) (hη1 : η ≤ 1)
    (hε : 0 ≤ ε) (hρ : 0 ≤ ρ) (hbb : 0 ≤ bb) (hL : 0 ≤ L) (hLb : L / ν ≤ bb / 2) (hc : 0 ≤ c) (hcα : c ≤ α) (hα : 1 ≤ α)
    (hP : 0 < P) (hG : 0 < G) (hq : IntervalIntegrable q volume a t) (hy : ∀ s ∈ Icc a t, y s = y a + ∫ r in a..s, q r)
    (hN : IntervalIntegrable N volume a t) (hNg : ∀ s, ν * α ≤ N s) (hyd : ∀ s ∈ Icc a t, y s = d s + D s)
    (hD : ∀ s ∈ Icc a t, |D s| ≤ L * (t - s) * c * G) (hda : |d a| ≤ ε * P)
    (hsrc : ∀ᵐ s ∂(volume.restrict (Icc a t)), |q s + N s * d s| ≤ N s * ((1 - η) * (ε * Real.exp (-γ * (s - a)) + ρ) * P + 1 / 2 * bb * G)) :
    |y t| ≤ (ε * Real.exp (-γ * (t - a)) + (1 - η) * ρ) * P + bb * G := by
  have h1η : 0 ≤ 1 - η := by linarith
  have hN0 : ∀ s, 0 ≤ N s := fun s => le_trans (by positivity) (hNg s)
  have hres := barrier2 hat (y := y) (q := q) (N := N)
    (Ψ := fun s => (ε * Real.exp (-γ * (s - a)) + (1 - η) * ρ) * P + (1 / 2 * bb + L * (t - s) * c + L / ν) * G)
    (Ψ' := fun s => ε * (Real.exp (-γ * (s - a)) * -γ) * P + (L * -1 * c) * G)
    hq hy hN (fun s _ => hN0 s) (fun s _ => by
      have k1 : HasDerivAt (fun s : ℝ => Real.exp (-γ * (s - a))) (Real.exp (-γ * (s - a)) * -γ) s := by
        have := (((hasDerivAt_id s).sub_const a).const_mul (-γ)).exp
        simpa using this
      have k2 : HasDerivAt (fun s : ℝ => 1 / 2 * bb + L * (t - s) * c + L / ν) (L * -1 * c) s := by
        have := ((((hasDerivAt_id s).const_sub t).const_mul L).mul_const c).const_add (1 / 2 * bb) |>.add_const (L / ν)
        simpa using this
      exact (((k1.const_mul ε).add_const _).mul_const _).add (k2.mul_const _)) (by fun_prop) ?_ ?_
  · refine hres.trans ?_
    have k1 : (1 / 2 * bb + L * (t - t) * c + L / ν) * G ≤ bb * G := mul_le_mul_of_nonneg_right (by rw [sub_self]; linarith) hG.le
    linarith
  · have k2 := hD a ⟨le_rfl, hat⟩
    rw [hyd a ⟨le_rfl, hat⟩, sub_self, mul_zero, Real.exp_zero]
    refine (abs_add_le _ _).trans ((add_le_add hda k2).trans ?_)
    have k4 : 0 ≤ (1 - η) * ρ * P := by positivity
    have k5 : 0 ≤ (1 / 2 * bb + L / ν) * G := by positivity
    linarith
  · filter_upwards [hsrc, ae_restrict_mem measurableSet_Icc] with s hs hsI
    have k1 := hD s hsI
    have e : q s + N s * y s = (q s + N s * d s) + N s * D s := by rw [hyd s hsI]; ring
    rw [e]
    have k2 : |N s * D s| ≤ N s * (L * (t - s) * c * G) := by
      rw [abs_mul, abs_of_nonneg (hN0 s)]; exact mul_le_mul_of_nonneg_left k1 (hN0 s)
    refine (abs_add_le _ _).trans ((add_le_add hs k2).trans ?_)
    have he0 := Real.exp_pos (-γ * (s - a))
    have k3 : γ ≤ N s * η := by
      have l2 : ν * 1 ≤ ν * α := mul_le_mul_of_nonneg_left hα hν.le
      rw [hγ]; exact mul_le_mul_of_nonneg_right (by linarith [hNg s]) hη.le
    have k4 : L * c ≤ N s * (L / ν) := by
      have l1 := mul_le_mul_of_nonneg_right (hNg s) (by positivity : 0 ≤ L / ν)
      have l2 : ν * α * (L / ν) = L * α := by field_simp
      rw [l2] at l1
      exact (mul_le_mul_of_nonneg_left hcα hL).trans l1
    have k5 : γ * (ε * Real.exp (-γ * (s - a)) * P) ≤ N s * η * (ε * Real.exp (-γ * (s - a)) * P) :=
      mul_le_mul_of_nonneg_right k3 (by positivity)
    have k6 : L * c * G ≤ N s * (L / ν) * G := mul_le_mul_of_nonneg_right k4 hG.le
    linarith

lemma nu_meas1 {M : Phase → ℝ} (hM : Measurable M) : Measurable (fun z : Phase => nu (fun w => M (z.1, w)) z.2) := by
  unfold nu
  have hm : Measurable (fun q : Phase × Vec3 => ‖q.1.2 - q.2‖ * M (q.1.1, q.2)) :=
    ((measurable_snd.comp measurable_fst).sub measurable_snd).norm.mul
      (hM.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right.measurable

lemma nu_meas2 {M : Phase → ℝ} (hM : Measurable M) : Measurable (fun q : ℝ × Phase => nu (fun w => M (q.2.1, w)) q.2.2) :=
  (nu_meas1 hM).comp measurable_snd

/-- The set where the estimate for the source holds. -/
lemma gt_meas {f : ℝ → Phase → ℝ} {M : Phase → ℝ} (hf : Measurable (Function.uncurry f)) (hM : Measurable M) {A : ℝ → ℝ}
    (hA : Measurable A) (R p bb β : ℝ) :
    MeasurableSet {q : ℝ × Phase | R ≤ ‖q.2.2‖ →
      |QQ (f q.1) (f q.1) q.2 + nu (fun w => M (q.2.1, w)) q.2.2 * (f q.1 q.2 - M q.2)| ≤
        nu (fun w => M (q.2.1, w)) q.2.2 * (A q.1 * ang q.2.2 ^ (-p) + 1 / 2 * bb * Gw β q.2.2)} := by
  have h1 : Measurable (fun q : ℝ × Phase => QQ (f q.1) (f q.1) q.2) := QQ_meas hf hf
  have h2 : Measurable (fun q : ℝ × Phase => nu (fun w => M (q.2.1, w)) q.2.2) := nu_meas2 hM
  have h3 : Measurable (fun q : ℝ × Phase => f q.1 q.2) := hf
  have h4 : Measurable (fun q : ℝ × Phase => M q.2) := hM.comp measurable_snd
  have h5 : Measurable (fun q : ℝ × Phase => q.2.2) := measurable_snd.comp measurable_snd
  have h6 : Measurable (fun q : ℝ × Phase => ang q.2.2 ^ (-p)) := (tp_meas p).comp h5
  have h7 : Measurable (fun q : ℝ × Phase => Gw β q.2.2) := (Gw_meas β).comp h5
  have h8 : Measurable (fun q : ℝ × Phase => A q.1) := hA.comp measurable_fst
  have e : {q : ℝ × Phase | R ≤ ‖q.2.2‖ →
      |QQ (f q.1) (f q.1) q.2 + nu (fun w => M (q.2.1, w)) q.2.2 * (f q.1 q.2 - M q.2)| ≤
        nu (fun w => M (q.2.1, w)) q.2.2 * (A q.1 * ang q.2.2 ^ (-p) + 1 / 2 * bb * Gw β q.2.2)} =
      {q : ℝ × Phase | R ≤ ‖q.2.2‖}ᶜ ∪ {q : ℝ × Phase |
        |QQ (f q.1) (f q.1) q.2 + nu (fun w => M (q.2.1, w)) q.2.2 * (f q.1 q.2 - M q.2)| ≤
          nu (fun w => M (q.2.1, w)) q.2.2 * (A q.1 * ang q.2.2 ^ (-p) + 1 / 2 * bb * Gw β q.2.2)} := by
    ext q; simp only [mem_setOf_eq, mem_union, mem_compl_iff]; tauto
  rw [e]
  have h9 : Measurable (fun q : ℝ × Phase => |QQ (f q.1) (f q.1) q.2 + nu (fun w => M (q.2.1, w)) q.2.2 * (f q.1 q.2 - M q.2)|) :=
    mabs (h1.add (h2.mul (h3.sub h4)))
  have h10 : Measurable (fun q : ℝ × Phase => nu (fun w => M (q.2.1, w)) q.2.2 * (A q.1 * ang q.2.2 ^ (-p) + 1 / 2 * bb * Gw β q.2.2)) :=
    h2.mul ((h8.mul h6).add (h7.const_mul _))
  exact (measurableSet_le measurable_const h5.norm).compl.union (measurableSet_le h9 h10)

set_option maxHeartbeats 2000000 in
/-- **Gaussian tails**: a solution that is near the Maxwellians `M̄(x)` is, up to a part that decays exponentially in time, also
near them in a Gaussian norm. -/
lemma gauss_tail (H : CitedInputs) {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ γ > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∃ ε₂ > (0 : ℝ), ∀ (a b : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (S : ℝ → State) (L ε : ℝ),
      IsSolution 1 p a (Icc a b) f f₀ → (∀ x, (S x).InBox m B) → Measurable (fun z : Phase => (S z.1).gas z.2) →
      (∀ x y v, |(S x).gas v - (S y).gas v| ≤ L * |x - y| * Gw (bet B) v) → 0 ≤ L → L ≤ ε → ε ≤ ε₂ →
      (∀ t ∈ Icc a b, PB p ε (fun z => f t z - (S z.1).gas z.2)) →
        ∀ t ∈ Icc a b, ∀ᵐ z : Phase, |f t z - (S z.1).gas z.2| ≤
          K * ε * (Real.exp (-γ * (t - a)) * ang z.2 ^ (-p) + Gw (bet B) z.2) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨η, hη, hη4, R, hR, ε₃, hε₃, hres⟩ := res_bound H hp hm hB
  obtain ⟨ν, hν, hνb⟩ := box_nu hp hm hB
  obtain ⟨KM, hKM, hKMb⟩ := box_eb (p := p) hp0 hm hB
  have hβ := bet_pos (by linarith : 0 < B)
  set β := bet B with hβd
  set γ : ℝ := ν * η with hγ
  have hγ0 : 0 < γ := by positivity
  set K : ℝ := 1 + Real.exp (β * R ^ 2) + 2 / ν with hK
  have hKe : 0 < Real.exp (β * R ^ 2) := Real.exp_pos _
  have hKν : 0 < 2 / ν := by positivity
  have hK1 : 1 ≤ K := by linarith
  refine ⟨γ, hγ0, K, hK1, ε₃ / (2 + K), by positivity, ?_⟩
  intro a b f f₀ S L ε hf hS hSm hSL hL hLε hε hbd
  have hε0 : 0 ≤ ε := hL.trans hLε
  have hfm := hf.meas
  set M : Phase → ℝ := fun z => (S z.1).gas z.2 with hM
  set bb : ℝ := K * ε with hbb
  have hbb0 : 0 ≤ bb := by positivity
  have hsmall : 2 * ε + bb ≤ ε₃ := by rw [le_div_iff₀ (by positivity)] at hε; rw [hbb]; linarith
  have hLb : L / ν ≤ bb / 2 := by
    have h1 : L / ν ≤ ε / ν := div_le_div_of_nonneg_right hLε hν.le
    have h2 : ε / ν = (2 / ν) * ε / 2 := by ring
    have h3 : (2 / ν) * ε ≤ bb := mul_le_mul_of_nonneg_right (by linarith) hε0
    linarith
  -- the bound for the velocities in the ball
  have hball : ∀ v : Vec3, ‖v‖ < R → ε * ang v ^ (-p) ≤ bb * Gw β v := by
    intro v hv
    have h1 : ang v ^ (-p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_le_ang v) (by linarith)
    have h2 : 1 ≤ Real.exp (β * R ^ 2) * Gw β v := by
      unfold Gw
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have : ‖v‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv.le 2
      nlinarith
    have h3 := Gw_pos β v
    calc ε * ang v ^ (-p) ≤ ε * 1 := mul_le_mul_of_nonneg_left h1 hε0
      _ ≤ ε * (Real.exp (β * R ^ 2) * Gw β v) := mul_le_mul_of_nonneg_left h2 hε0
      _ = Real.exp (β * R ^ 2) * ε * Gw β v := by ring
      _ ≤ bb * Gw β v := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hε0) h3.le
  -- the frequency
  have hNm : Measurable (fun z : Phase => nu (fun w => M (z.1, w)) z.2) := nu_meas1 hSm
  have hMe : ∀ x, EB p KM (fun w => M (x, w)) := fun x => hKMb _ (hS x)
  have hNle : ∀ z : Phase, |nu (fun w => M (z.1, w)) z.2| ≤ 2 * Jp p * KM * ang z.2 := fun z => nu_le hp (hMe z.1).vb z.2
  have hNge : ∀ z : Phase, ν * ang z.2 ≤ nu (fun w => M (z.1, w)) z.2 := fun z => hνb _ (hS z.1) z.2
  -- the induction
  have key : ∀ n : ℕ, ∀ t ∈ Icc a b, ∀ᵐ z : Phase, |f t z - M z| ≤
      (ε * Real.exp (-γ * (t - a)) + (1 - η) ^ n * ε) * ang z.2 ^ (-p) + bb * Gw β z.2 := by
    intro n
    induction n with
    | zero =>
      intro t ht
      filter_upwards [hbd t ht] with z hz
      have h1 := tp_pos p z.2
      have h2 := Gw_pos β z.2
      have h3 : 0 ≤ ε * Real.exp (-γ * (t - a)) * ang z.2 ^ (-p) := by positivity
      have h4 : 0 ≤ bb * Gw β z.2 := by positivity
      rw [pow_zero, one_mul, add_mul]
      linarith
    | succ n ih =>
      set ρ : ℝ := (1 - η) ^ n * ε with hρ
      have hη1 : 0 ≤ 1 - η := by linarith
      have hρ0 : 0 ≤ ρ := by positivity
      have hρε : ρ ≤ ε := mul_le_of_le_one_left hε0 (pow_le_one₀ hη1 (by linarith))
      have hρ' : (1 - η) ^ (n + 1) * ε = (1 - η) * ρ := by rw [hρ, pow_succ]; ring
      rw [hρ']
      -- the estimate for the source at each time
      have hsrc : ∀ s ∈ Icc a b, ∀ᵐ z : Phase, R ≤ ‖z.2‖ →
          |QQ (f s) (f s) z + nu (fun w => M (z.1, w)) z.2 * (f s z - M z)| ≤ nu (fun w => M (z.1, w)) z.2 *
            ((1 - η) * (ε * Real.exp (-γ * (s - a)) + ρ) * ang z.2 ^ (-p) + 1 / 2 * bb * Gw β z.2) := by
        intro s hs
        have he1 : Real.exp (-γ * (s - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        have he0 := Real.exp_pos (-γ * (s - a))
        have hset : MeasurableSet {z : Phase | R ≤ ‖z.2‖ →
          |QQ (f s) (f s) z + nu (fun w => M (z.1, w)) z.2 * (f s z - M z)| ≤ nu (fun w => M (z.1, w)) z.2 *
            ((1 - η) * (ε * Real.exp (-γ * (s - a)) + ρ) * ang z.2 ^ (-p) + 1 / 2 * bb * Gw β z.2)} := by
          have hpre := (gt_meas (M := M) hfm hSm (A := fun s => (1 - η) * (ε * Real.exp (-γ * (s - a)) + ρ)) (by fun_prop) R p bb β).preimage
            (measurable_const.prodMk measurable_id : Measurable fun z : Phase => (s, z))
          simpa only [preimage_setOf_eq] using hpre
        refine ae_of_slice hset ?_
        filter_upwards [ae_slice (ih s hs)] with x hx
        have h1 := hres (S x) (hS x) (fun w => f s (x, w)) (ε * Real.exp (-γ * (s - a)) + ρ) bb (slc (cur hfm s) x) (by positivity)
          hbb0 (by nlinarith) hx
        filter_upwards [h1] with v hv hvR
        have h2 := hv hvR
        rw [Q_eq_bilin] at h2
        exact h2
      intro t ht
      -- along the paths
      have hpath := ae_path (a := a) (b := b) (fun q => R ≤ ‖q.2.2‖ →
          |QQ (f q.1) (f q.1) q.2 + nu (fun w => M (q.2.1, w)) q.2.2 * (f q.1 q.2 - M q.2)| ≤ nu (fun w => M (q.2.1, w)) q.2.2 *
            ((1 - η) * (ε * Real.exp (-γ * (q.1 - a)) + ρ) * ang q.2.2 ^ (-p) + 1 / 2 * bb * Gw β q.2.2))
          (gt_meas (M := M) hfm hSm (A := fun s => (1 - η) * (ε * Real.exp (-γ * (s - a)) + ρ)) (by fun_prop) R p bb β) hsrc
      have hb0 : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
      have hgoal : ∀ᵐ z : Phase, |f t (z.1 + (t - a) * z.2 0, z.2) - M (z.1 + (t - a) * z.2 0, z.2)| ≤
          (ε * Real.exp (-γ * (t - a)) + (1 - η) * ρ) * ang z.2 ^ (-p) + bb * Gw β z.2 := by
        filter_upwards [hpath, sol_mildD hf, hbd a hb0, ae_shift (hbd t ht) (t - a)] with z h1 h2 h3 h4
        set v := z.2 with hv
        have hT0 := tp_pos p v
        have hG0 := Gw_pos β v
        have hav := one_le_ang v
        by_cases hvR : R ≤ ‖v‖
        swap
        · -- small velocities
          have h5 := hball v (not_le.mp hvR)
          have h6 : 0 ≤ (ε * Real.exp (-γ * (t - a)) + (1 - η) * ρ) * ang v ^ (-p) := by positivity
          have h7 : |f t (z.1 + (t - a) * v 0, v) - M (z.1 + (t - a) * v 0, v)| ≤ ε * ang v ^ (-p) := h4
          linarith
        · set X : ℝ → ℝ := fun s => z.1 + (s - a) * v 0 with hX
          set c := |v 0| with hc
          have hc0 : 0 ≤ c := abs_nonneg _
          have hcv : c ≤ ang v := by
            have := PiLp.norm_apply_le v 0
            rw [Real.norm_eq_abs] at this; exact this.trans (norm_le_ang v)
          have hsub : ∀ s ∈ Icc a t, s ∈ Icc a b := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
          obtain ⟨hqi, _⟩ := h2 t ht
          have hXd : ∀ s ∈ Icc a t, |M (X s, v) - M (X t, v)| ≤ L * (t - s) * c * Gw β v := by
            intro s hs
            refine (hSL (X s) (X t) v).trans (le_of_eq ?_)
            have e : X s - X t = -((t - s) * v 0) := by rw [hX]; ring
            rw [e, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]; ring
          set N : ℝ → ℝ := fun s => nu (fun w => M (X s, w)) v with hN
          have hNm1 : Measurable N := by
            have h5 : Measurable (fun s : ℝ => ((X s, v) : Phase)) := by rw [hX]; fun_prop
            exact hNm.comp h5
          have hNi : IntervalIntegrable N volume a t := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.1]
            refine (integrableOn_const (C := 2 * Jp p * KM * ang v) (hs := measure_Icc_lt_top.ne)).mono'
              hNm1.aestronglyMeasurable (Eventually.of_forall fun s => ?_)
            rw [Real.norm_eq_abs]; exact hNle (X s, v)
          have hNg : ∀ s, ν * ang v ≤ N s := fun s => hNge (X s, v)
          have h7 : X a = z.1 := by rw [hX]; ring
          have h5 : ∀ᵐ s ∂(volume.restrict (Icc a t)), |QQ (f s) (f s) (X s, v) + N s * (f s (X s, v) - M (X s, v))| ≤ N s *
              ((1 - η) * (ε * Real.exp (-γ * (s - a)) + ρ) * ang v ^ (-p) + 1 / 2 * bb * Gw β v) := by
            have h6 := ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) h1
            filter_upwards [h6] with s hs
            exact hs hvR
          have hres := gt_path (y := fun s => f s (X s, v) - M (X t, v)) (d := fun s => f s (X s, v) - M (X s, v))
            (D := fun s => M (X s, v) - M (X t, v)) (q := fun s => QQ (f s) (f s) (X s, v)) (N := N) (ε := ε) (ρ := ρ)
            ht.1 hγ hν hη (by linarith) hε0 hρ0 hbb0 hL hLb hc0 hcv hav hT0 hG0 hqi (fun s hs => by
              have h5 := (h2 s (hsub s hs)).2
              have h6 : f s (X s, v) = f a z + ∫ r in a..s, QQ (f r) (f r) (X r, v) := h5
              rw [h6, h7]; ring) hNi hNg (fun s _ => by ring) hXd (by rw [h7]; exact h3) h5
          exact hres
      -- back to the end points of the paths
      have h1 := ae_shift hgoal (-(t - a))
      filter_upwards [h1] with z hz
      have e : z.1 + -(t - a) * z.2 0 + (t - a) * z.2 0 = z.1 := by ring
      rw [e] at hz
      exact hz
  -- the limit
  intro t ht
  have h1 : ∀ᵐ z : Phase, ∀ n : ℕ, |f t z - M z| ≤
      (ε * Real.exp (-γ * (t - a)) + (1 - η) ^ n * ε) * ang z.2 ^ (-p) + bb * Gw β z.2 := ae_all_iff.mpr fun n => key n t ht
  filter_upwards [h1] with z hz
  have h2 : Tendsto (fun n : ℕ => (ε * Real.exp (-γ * (t - a)) + (1 - η) ^ n * ε) * ang z.2 ^ (-p) + bb * Gw β z.2) atTop
      (𝓝 ((ε * Real.exp (-γ * (t - a)) + 0 * ε) * ang z.2 ^ (-p) + bb * Gw β z.2)) := by
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith : 0 ≤ 1 - η) (by linarith : 1 - η < 1)
    exact (((this.mul_const ε).const_add _).mul_const _).add_const _
  have h3 := ge_of_tendsto' h2 hz
  have hT0 := tp_pos p z.2
  have he0 := Real.exp_pos (-γ * (t - a))
  refine h3.trans ?_
  have h4 : ε * Real.exp (-γ * (t - a)) * ang z.2 ^ (-p) ≤ K * (ε * Real.exp (-γ * (t - a)) * ang z.2 ^ (-p)) :=
    le_mul_of_one_le_left (by positivity) hK1
  rw [zero_mul, add_zero, hbb]
  linarith

end GasFollowsEuler.LayerAux
