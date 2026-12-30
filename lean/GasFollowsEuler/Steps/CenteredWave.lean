-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.WaveRef

import Mathlib.MeasureTheory.Integral.DivergenceTheorem

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The integral `Ξ(η) = u^R(0) + ∫₀^η τ^R` of the centered wave in the mass coordinate. -/
noncomputable def fanMap (L R : State) (η : ℝ) : ℝ := (massWave L R 0).u + ∫ η' in (0 : ℝ)..η, ((massWave L R η').ρ)⁻¹

/-! ### The fourth root between two bounds -/

/-- The fourth root of `η / k`, cut off at `a` and `b`. -/
private noncomputable def cr (a b k η : ℝ) : ℝ := max a (min b ((max 0 η / k) ^ (1 / 4 : ℝ)))

private lemma cr_ge (a b k η : ℝ) : a ≤ cr a b k η := le_max_left _ _

private lemma cr_le {a b : ℝ} (hab : a ≤ b) (k η : ℝ) : cr a b k η ≤ b := max_le hab (min_le_left _ _)

private lemma root_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num

private lemma cr_pow {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (η : ℝ) :
    cr a b k η ^ 4 = max (a ^ 4) (min (b ^ 4) (max 0 η / k)) := by
  have hx : 0 ≤ max 0 η / k := by positivity
  have hr := root_pow hx
  unfold cr
  set r := (max 0 η / k) ^ (1 / 4 : ℝ) with hrdef
  have hr0 : 0 ≤ r := by positivity
  rw [← hr]
  have hb : 0 < b := by linarith
  have e1 : min b r ^ 4 = min (b ^ 4) (r ^ 4) := by
    rcases le_total b r with h | h
    · rw [min_eq_left h, min_eq_left (by gcongr)]
    · rw [min_eq_right h, min_eq_right (by gcongr)]
  rw [← e1]
  have h0 : 0 ≤ min b r := le_min hb.le hr0
  rcases le_total a (min b r) with h | h
  · rw [max_eq_right h, max_eq_right (by gcongr)]
  · rw [max_eq_left h, max_eq_left (by gcongr)]

private lemma eq_of_pow4 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 4 = y ^ 4) : x = y :=
  (pow_left_inj₀ hx hy (by norm_num)).mp h

private lemma cr_low {a b k η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (h : η ≤ k * a ^ 4) : cr a b k η = a := by
  have h1 := cr_pow ha hab hk η
  have h2 : max 0 η / k ≤ a ^ 4 := by
    rw [div_le_iff₀ hk]; exact max_le (by positivity) (by linarith)
  rw [max_eq_left ((min_le_right _ _).trans h2)] at h1
  exact eq_of_pow4 (ha.le.trans (cr_ge _ _ _ _)) ha.le h1

private lemma cr_high {a b k η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (h : k * b ^ 4 ≤ η) : cr a b k η = b := by
  have h1 := cr_pow ha hab hk η
  have hb : 0 < b := by linarith
  have h2 : b ^ 4 ≤ max 0 η / k := by
    rw [le_div_iff₀ hk]; exact le_max_of_le_right (by linarith)
  rw [min_eq_left h2, max_eq_right (by gcongr)] at h1
  exact eq_of_pow4 (ha.le.trans (cr_ge _ _ _ _)) hb.le h1

private lemma cr_mid {a b k η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (h : k * a ^ 4 ≤ η) (h' : η ≤ k * b ^ 4) :
    k * cr a b k η ^ 4 = η := by
  have hη : 0 ≤ η := le_trans (by positivity) h
  rw [cr_pow ha hab hk η, max_eq_right hη, min_eq_right (by rw [div_le_iff₀ hk]; linarith),
    max_eq_right (by rw [le_div_iff₀ hk]; linarith)]
  field_simp

private lemma clamp_lip (a b x y : ℝ) : |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  have h1 := (abs_max_sub_max_le_max a (min b x) a (min b y)).trans (by simp : _ ≤ |min b x - min b y|)
  have h2 := (abs_min_sub_min_le_max b x b y).trans (by simp : _ ≤ |x - y|)
  exact h1.trans h2

private lemma cr_lip {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (η η' : ℝ) :
    |cr a b k η - cr a b k η'| ≤ |η - η'| / (k * a ^ 3) := by
  have h1 : |cr a b k η ^ 4 - cr a b k η' ^ 4| ≤ |η - η'| / k := by
    rw [cr_pow ha hab hk, cr_pow ha hab hk]
    refine (clamp_lip _ _ _ _).trans ?_
    rw [← sub_div, abs_div, abs_of_pos hk]
    exact div_le_div_of_nonneg_right ((abs_max_sub_max_le_max 0 η 0 η').trans (by simp)) hk.le
  have hg := cr_ge a b k η
  have hg' := cr_ge a b k η'
  set g := cr a b k η
  set g' := cr a b k η'
  have h2 : a ^ 3 * |g - g'| ≤ |g ^ 4 - g' ^ 4| := by
    have e : g ^ 4 - g' ^ 4 = (g - g') * (g ^ 3 + g ^ 2 * g' + g * g' ^ 2 + g' ^ 3) := by ring
    have hp : 0 ≤ g := by linarith
    have hp' : 0 ≤ g' := by linarith
    have h3 : a ^ 3 ≤ g ^ 3 + g ^ 2 * g' + g * g' ^ 2 + g' ^ 3 := by
      have : a ^ 3 ≤ g ^ 3 := by gcongr
      have : 0 ≤ g ^ 2 * g' + g * g' ^ 2 + g' ^ 3 := by positivity
      linarith
    rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ g ^ 3 + g ^ 2 * g' + g * g' ^ 2 + g' ^ 3), mul_comm]
    gcongr
  rw [le_div_iff₀ (by positivity)]
  have h4 := h2.trans h1
  rw [le_div_iff₀ hk] at h4
  linarith

private lemma cr_continuous {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) : Continuous (cr a b k) := by
  unfold cr
  refine continuous_const.max (continuous_const.min ?_)
  exact ((continuous_const.max continuous_id).div_const k).rpow_const (fun _ => Or.inr (by norm_num))

private lemma cr_deriv {a b k η : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (h1 : η ≠ k * a ^ 4) (h2 : η ≠ k * b ^ 4) :
    HasDerivAt (fun s => 3 * cr a b k s + s / (k * cr a b k s ^ 3)) ((k * cr a b k η ^ 3)⁻¹) η := by
  have hb : 0 < b := by linarith
  have hle : k * a ^ 4 ≤ k * b ^ 4 := by gcongr
  have hconst : ∀ c : ℝ, 0 < c → (∀ᶠ s in 𝓝 η, cr a b k s = c) →
      HasDerivAt (fun s => 3 * cr a b k s + s / (k * cr a b k s ^ 3)) ((k * cr a b k η ^ 3)⁻¹) η := by
    intro c hc hev
    rw [hev.self_of_nhds]
    have hd : HasDerivAt (fun s : ℝ => 3 * c + s / (k * c ^ 3)) ((k * c ^ 3)⁻¹) η := by
      have := ((hasDerivAt_id η).div_const (k * c ^ 3)).const_add (3 * c)
      simpa [one_div] using this
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hev] with s hs
    rw [hs]
  rcases lt_or_gt_of_ne h1 with h | h
  · refine hconst a ha ?_
    filter_upwards [Iio_mem_nhds h] with s hs
    exact cr_low ha hab hk (le_of_lt hs)
  rcases lt_or_gt_of_ne h2 with h' | h'
  · have hη : 0 < η := lt_trans (by positivity) h
    have hη' : 0 < η / k := by positivity
    have hroot : ∀ s, k * a ^ 4 < s → s < k * b ^ 4 → cr a b k s = (s / k) ^ (1 / 4 : ℝ) := by
      intro s hs hs'
      have h0 : 0 < s := lt_trans (by positivity) hs
      have h3 := cr_mid ha hab hk hs.le hs'.le
      refine eq_of_pow4 (ha.le.trans (cr_ge _ _ _ _)) (by positivity) ?_
      rw [root_pow (by positivity)]
      field_simp
      linarith
    have hd : HasDerivAt (fun s : ℝ => 4 * (s / k) ^ (1 / 4 : ℝ)) ((k * cr a b k η ^ 3)⁻¹) η := by
      have h3 := (((hasDerivAt_id η).div_const k).rpow_const (p := (1 / 4 : ℝ)) (Or.inl hη'.ne')).const_mul 4
      refine h3.congr_deriv ?_
      have h4 := cr_mid ha hab hk h.le h'.le
      have h5 : 0 < cr a b k η := ha.trans_le (cr_ge _ _ _ _)
      simp only [id]
      rw [Real.rpow_sub_one hη'.ne', ← hroot η h h']
      set g := cr a b k η
      rw [← h4]
      field_simp
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h h'] with s hs
    have h4 := cr_mid ha hab hk hs.1.le hs.2.le
    have h5 : 0 < cr a b k s := ha.trans_le (cr_ge _ _ _ _)
    rw [← hroot s hs.1 hs.2]
    set g := cr a b k s
    rw [← h4]
    field_simp
    ring
  · refine hconst b hb ?_
    filter_upwards [Ioi_mem_nhds h'] with s hs
    exact cr_high ha hab hk (le_of_lt hs)

private lemma cr_integral {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (η : ℝ) :
    ∫ s in (0 : ℝ)..η, (k * cr a b k s ^ 3)⁻¹ = 3 * cr a b k η + η / (k * cr a b k η ^ 3) - 3 * a := by
  have hc := cr_continuous ha hab hk
  have hpos : ∀ s, k * cr a b k s ^ 3 ≠ 0 := fun s => by
    have := ha.trans_le (cr_ge a b k s); positivity
  have hcont : Continuous (fun s => (k * cr a b k s ^ 3)⁻¹) := (continuous_const.mul (hc.pow 3)).inv₀ hpos
  have h := integral_eq_of_hasDerivAt_off_countable
    (fun s => 3 * cr a b k s + s / (k * cr a b k s ^ 3)) (fun s => (k * cr a b k s ^ 3)⁻¹) (a := 0) (b := η)
    (s := {k * a ^ 4, k * b ^ 4}) (Set.toFinite _).countable
    (((hc.const_mul 3).add (continuous_id.div (continuous_const.mul (hc.pow 3)) hpos)).continuousOn)
    (fun x hx => cr_deriv ha hab hk (fun h => hx.2 (by simp [h])) (fun h => hx.2 (by simp [h])))
    (hcont.intervalIntegrable _ _)
  rw [h, cr_low (η := 0) ha hab hk (by positivity)]
  simp

private lemma cr_clamp {a b k : ℝ} (ha : 0 < a) (hab : a ≤ b) (hk : 0 < k) (η : ℝ) :
    max a (min b ((3 * cr a b k η + η / (k * cr a b k η ^ 3)) / 4)) = cr a b k η := by
  have hb : 0 < b := by linarith
  rcases le_total η (k * a ^ 4) with h | h
  · rw [cr_low ha hab hk h]
    have : η / (k * a ^ 3) ≤ a := by rw [div_le_iff₀ (by positivity)]; linarith
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  rcases le_total η (k * b ^ 4) with h' | h'
  · have h4 := cr_mid ha hab hk h h'
    have h5 : 0 < cr a b k η := ha.trans_le (cr_ge _ _ _ _)
    have h6 := cr_ge a b k η
    have h7 := cr_le hab k η
    set g := cr a b k η
    have : (3 * g + η / (k * g ^ 3)) / 4 = g := by rw [← h4]; field_simp; ring
    rw [this, min_eq_right h7, max_eq_right h6]
  · rw [cr_high ha hab hk h']
    have : b ≤ η / (k * b ^ 3) := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [min_eq_left (by linarith), max_eq_right hab]

/-! ### The states of the wave -/

/-- The state of the wave with the two speeds of sound. -/
private noncomputable def ws (L R : State) (c₁ c₃ : ℝ) : State :=
  isentropic L (c₁ + c₃ - midSound L R) (L.u + 3 * (L.sound - c₁) + 3 * (c₃ - midSound L R))

private lemma massWave_eq (L R : State) (η : ℝ) :
    massWave L R η = ws L R (cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η))
      (cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) η) := rfl

private lemma centeredWave_eq (L R : State) (ξ : ℝ) :
    centeredWave L R ξ = ws L R (fanSound₁ L R ξ) (fanSound₃ L R ξ) := rfl

private lemma sound_sq {S : State} (h : 0 ≤ S.θ) : S.sound ^ 2 = 5 / 3 * S.θ := Real.sq_sqrt (by positivity)

private lemma sound_pos {S : State} (h : 0 < S.θ) : 0 < S.sound := Real.sqrt_pos.mpr (by positivity)

private lemma ws_left {L R : State} (h : RarefactionConnected L R) : ws L R L.sound (midSound L R) = L := by
  have hc := sound_pos h.θL
  have hs := sound_sq h.θL.le
  unfold ws isentropic
  ext
  · simp [hc.ne']
  · simp
  · simp only [add_sub_cancel_right]; rw [hs]; ring

private lemma ws_right {L R : State} (h : RarefactionConnected L R) : ws L R (midSound L R) R.sound = R := by
  have hc := sound_pos h.θL
  have hc' := sound_pos h.θR
  have hs := sound_sq h.θL.le
  have hs' := sound_sq h.θR.le
  have hρ := h.ρL
  have hρ' := h.ρR
  have hθ := h.θL
  have hθ' := h.θR
  unfold ws isentropic
  ext
  · simp only [add_sub_cancel_left]
    apply Real.log_injOn_pos (by simp only [mem_Ioi]; positivity) (by simpa using hρ')
    have h1 := congrArg Real.log h.entropy
    rw [Real.log_mul hθ.ne' (by positivity), Real.log_mul hθ'.ne' (by positivity), Real.log_rpow hρ, Real.log_rpow hρ'] at h1
    have h2 := congrArg Real.log hs
    have h3 := congrArg Real.log hs'
    rw [Real.log_pow, Real.log_mul (by norm_num) hθ.ne'] at h2
    rw [Real.log_pow, Real.log_mul (by norm_num) hθ'.ne'] at h3
    rw [Real.log_mul hρ.ne' (by positivity), Real.log_pow, Real.log_div hc'.ne' hc.ne']
    push_cast at h2 h3 ⊢
    linarith
  · simp only [midSound]; ring
  · simp only [add_sub_cancel_left]; rw [hs']; ring

private lemma fanMap_nonneg {L R : State} (h : RarefactionConnected L R) {η : ℝ} (hη : 0 ≤ η) :
    fanMap L R η = L.u + 3 * (L.sound - midSound L R) + (3 * cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) η +
      η / (L.ρ / L.sound ^ 3 * cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) η ^ 3) - 3 * midSound L R) := by
  have hc := sound_pos h.θL
  have hk : 0 < L.ρ / L.sound ^ 3 := by have := h.ρL; positivity
  have hm := h.noVacuum
  unfold fanMap
  rw [← cr_integral hm h.third hk η, massWave_eq]
  have h0 : cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-0) = midSound L R := cr_low hm h.first hk (by simp; positivity)
  have h0' : cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) 0 = midSound L R := cr_low hm h.third hk (by positivity)
  congr 1
  · rw [h0, h0']; simp [ws, isentropic]
  · refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hη] at hs
    have h1 : cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-s) = midSound L R :=
      cr_low hm h.first hk (le_trans (by linarith [hs.1]) (by positivity : (0 : ℝ) ≤ _))
    simp only [massWave_eq, h1, ws, isentropic, add_sub_cancel_left]
    congr 1
    field_simp

private lemma fanMap_nonpos {L R : State} (h : RarefactionConnected L R) {η : ℝ} (hη : η ≤ 0) :
    fanMap L R η = L.u + 3 * (L.sound - midSound L R) - (3 * cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η) +
      (-η) / (L.ρ / L.sound ^ 3 * cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η) ^ 3) - 3 * midSound L R) := by
  have hc := sound_pos h.θL
  have hk : 0 < L.ρ / L.sound ^ 3 := by have := h.ρL; positivity
  have hm := h.noVacuum
  unfold fanMap
  rw [← cr_integral hm h.first hk (-η), massWave_eq, sub_eq_add_neg]
  have h0 : cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-0) = midSound L R := cr_low hm h.first hk (by simp; positivity)
  have h0' : cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) 0 = midSound L R := cr_low hm h.third hk (by positivity)
  congr 1
  · rw [h0, h0']; simp [ws, isentropic]
  · have e := intervalIntegral.integral_comp_neg (a := 0) (b := η)
      (fun s => (L.ρ / L.sound ^ 3 * cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) s ^ 3)⁻¹)
    rw [neg_zero] at e
    rw [← intervalIntegral.integral_symm, ← e]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_ge hη] at hs
    have h1 : cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) s = midSound L R :=
      cr_low hm h.third hk (le_trans hs.2 (by positivity : (0 : ℝ) ≤ _))
    simp only [massWave_eq, h1, ws, isentropic, add_sub_cancel_right]
    congr 1
    field_simp

private lemma centered_fanMap {L R : State} (h : RarefactionConnected L R) (η : ℝ) :
    centeredWave L R (fanMap L R η) = massWave L R η := by
  have hc := sound_pos h.θL
  have hk : 0 < L.ρ / L.sound ^ 3 := by have := h.ρL; positivity
  have hm := h.noVacuum
  have hRu : R.u = L.u + 3 * (L.sound + R.sound) - 6 * midSound L R := by unfold midSound; ring
  rw [centeredWave_eq, massWave_eq]
  rcases le_total 0 η with hη | hη
  · have h1 : cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η) = midSound L R :=
      cr_low hm h.first hk (le_trans (by linarith) (by positivity : (0 : ℝ) ≤ _))
    have h2 := cr_clamp hm h.third hk η
    have h3 := cr_ge (midSound L R) R.sound (L.ρ / L.sound ^ 3) η
    have h4 := fanMap_nonneg h hη
    rw [h1]
    set g := cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) η
    have hX : 0 ≤ η / (L.ρ / L.sound ^ 3 * g ^ 3) := by have : 0 < g := hm.trans_le h3; positivity
    congr 1
    · unfold fanSound₁
      rw [h4]
      exact max_eq_left ((min_le_right _ _).trans (by linarith))
    · unfold fanSound₃
      refine Eq.trans ?_ h2
      congr 3
      rw [h4, hRu]; ring
  · have h1 : cr (midSound L R) R.sound (L.ρ / L.sound ^ 3) η = midSound L R :=
      cr_low hm h.third hk (le_trans hη (by positivity : (0 : ℝ) ≤ _))
    have h2 := cr_clamp hm h.first hk (-η)
    have h3 := cr_ge (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η)
    have h4 := fanMap_nonpos h hη
    rw [h1]
    set g := cr (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η)
    have hX : 0 ≤ -η / (L.ρ / L.sound ^ 3 * g ^ 3) := by
      have : 0 < g := hm.trans_le h3
      have : 0 ≤ -η := by linarith
      positivity
    congr 1
    · unfold fanSound₁
      refine Eq.trans ?_ h2
      congr 3
      rw [h4]; ring
    · unfold fanSound₃
      rw [h4]
      exact max_eq_left ((min_le_right _ _).trans (by rw [hRu]; linarith))

private lemma ws_lip {L R : State} {k H : ℝ} (hc : 0 < L.sound) (hk0 : 0 ≤ L.ρ / L.sound ^ 3) (hk : L.ρ / L.sound ^ 3 ≤ k)
    {c₁ c₃ c₁' c₃' : ℝ} (h0 : 0 ≤ c₁ + c₃ - midSound L R) (h1 : c₁ + c₃ - midSound L R ≤ H)
    (h0' : 0 ≤ c₁' + c₃' - midSound L R) (h1' : c₁' + c₃' - midSound L R ≤ H) :
    stateDist (ws L R c₁ c₃) (ws L R c₁' c₃') ≤ (3 * k * H ^ 2 + 3 + 2 * H) * (|c₁ - c₁'| + |c₃ - c₃'|) := by
  set c := c₁ + c₃ - midSound L R with hcdef
  set c' := c₁' + c₃' - midSound L R with hcdef'
  set E := |c₁ - c₁'| + |c₃ - c₃'| with hE
  have hE0 : 0 ≤ E := by positivity
  have hH : 0 ≤ H := h0.trans h1
  have hcc : |c - c'| ≤ E := by
    have : c - c' = (c₁ - c₁') + (c₃ - c₃') := by rw [hcdef, hcdef']; ring
    rw [this]; exact abs_add_le _ _
  have a1 : |L.ρ * (c / L.sound) ^ 3 - L.ρ * (c' / L.sound) ^ 3| ≤ 3 * k * H ^ 2 * E := by
    have e : L.ρ * (c / L.sound) ^ 3 - L.ρ * (c' / L.sound) ^ 3 =
        L.ρ / L.sound ^ 3 * ((c ^ 2 + c * c' + c' ^ 2) * (c - c')) := by field_simp; ring
    rw [e, abs_mul, abs_mul, abs_of_nonneg hk0, abs_of_nonneg (by positivity : 0 ≤ c ^ 2 + c * c' + c' ^ 2)]
    have h5 : c ^ 2 + c * c' + c' ^ 2 ≤ 3 * H ^ 2 := by nlinarith
    calc _ ≤ k * ((3 * H ^ 2) * E) := by
          have : 0 ≤ k := hk0.trans hk
          gcongr
      _ = _ := by ring
  have a2 : |L.u + 3 * (L.sound - c₁) + 3 * (c₃ - midSound L R) - (L.u + 3 * (L.sound - c₁') + 3 * (c₃' - midSound L R))|
      ≤ 3 * E := by
    have e : L.u + 3 * (L.sound - c₁) + 3 * (c₃ - midSound L R) - (L.u + 3 * (L.sound - c₁') + 3 * (c₃' - midSound L R))
      = 3 * (c₃ - c₃') - 3 * (c₁ - c₁') := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), hE]
    linarith
  have a3 : |3 / 5 * c ^ 2 - 3 / 5 * c' ^ 2| ≤ 2 * H * E := by
    have e : 3 / 5 * c ^ 2 - 3 / 5 * c' ^ 2 = 3 / 5 * ((c + c') * (c - c')) := by ring
    rw [e, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5), abs_of_nonneg (by positivity : 0 ≤ c + c')]
    calc 3 / 5 * ((c + c') * |c - c'|) ≤ 1 * ((H + H) * E) := by gcongr; norm_num
      _ = _ := by ring
  unfold stateDist
  calc _ ≤ 3 * k * H ^ 2 * E + 3 * E + 2 * H * E := add_le_add (add_le_add a1 a2) a3
    _ = _ := by ring

/-- The bounds for the speeds of sound in a box. -/
private structure Bds (m B s₁ s₂ k₂ : ℝ) (L R : State) : Prop where
  conn : RarefactionConnected L R
  lo : s₁ ≤ midSound L R
  hiL : L.sound ≤ s₂
  hiR : R.sound ≤ s₂
  kle : L.ρ / L.sound ^ 3 ≤ k₂
  kge : m / s₂ ^ 3 ≤ L.ρ / L.sound ^ 3
  uL : |L.u| ≤ B
  uR : |R.u| ≤ B
  midρ : m ≤ L.ρ * (midSound L R / L.sound) ^ 3
  midθ : m ≤ 3 / 5 * midSound L R ^ 2

private lemma exists_bds {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ s₁ > (0 : ℝ), ∃ s₂ > (0 : ℝ), ∃ k₂ > (0 : ℝ), s₂ ^ 2 = 5 / 3 * B ∧ ∀ L R : State, RarefactionConnected L R →
      L.InBox m B → R.InBox m B → (midState L R).InBox m B → Bds m B s₁ s₂ k₂ L R := by
  have hB0 : 0 < B := by linarith
  have hs₁p : 0 < Real.sqrt (5 / 3 * m) := Real.sqrt_pos.mpr (by positivity)
  have hs₁q : Real.sqrt (5 / 3 * m) ^ 2 = 5 / 3 * m := Real.sq_sqrt (by positivity)
  have hs₂p : 0 < Real.sqrt (5 / 3 * B) := Real.sqrt_pos.mpr (by positivity)
  have hs₂q : Real.sqrt (5 / 3 * B) ^ 2 = 5 / 3 * B := Real.sq_sqrt (by positivity)
  refine ⟨_, hs₁p, _, hs₂p, B / Real.sqrt (5 / 3 * m) ^ 3, by positivity, hs₂q, ?_⟩
  intro L R h hL hR hM
  obtain ⟨l1, l2, l3, l4, l5⟩ := hL
  obtain ⟨r1, r2, r3, r4, r5⟩ := hR
  have hm0 := h.noVacuum
  have hsL := sound_pos h.θL
  have hsR := sound_pos h.θR
  have hsLq := sound_sq h.θL.le
  have hsRq := sound_sq h.θR.le
  have hρ := h.ρL
  have hmθ : m ≤ 3 / 5 * midSound L R ^ 2 := hM.2.2.2.1
  have hm1 : Real.sqrt (5 / 3 * m) ≤ midSound L R := (sq_le_sq₀ hs₁p.le hm0.le).mp (by rw [hs₁q]; linarith)
  have hL1 := hm1.trans h.first
  have hL2 : L.sound ≤ Real.sqrt (5 / 3 * B) := (sq_le_sq₀ hsL.le hs₂p.le).mp (by rw [hsLq, hs₂q]; linarith)
  have hR2 : R.sound ≤ Real.sqrt (5 / 3 * B) := (sq_le_sq₀ hsR.le hs₂p.le).mp (by rw [hsRq, hs₂q]; linarith)
  exact ⟨h, hm1, hL2, hR2, by gcongr, by gcongr, l3, r3, hM.1, hmθ⟩

private lemma ws_box {m B s₁ s₂ k₂ K : ℝ} {L R : State} (hm : 0 < m) (hB : 1 ≤ B) (hs₂ : 0 < s₂) (hsq : s₂ ^ 2 = 5 / 3 * B)
    (hk₂ : 0 < k₂) (hK1 : 4 ≤ K) (hK2 : k₂ * (2 * s₂) ^ 3 / B ≤ K) (hK3 : 1 + 6 * s₂ ≤ K) (b : Bds m B s₁ s₂ k₂ L R)
    {c₁ c₃ : ℝ} (a1 : midSound L R ≤ c₁) (a2 : c₁ ≤ L.sound) (a3 : midSound L R ≤ c₃) (a4 : c₃ ≤ R.sound) :
    (ws L R c₁ c₃).InBox (m / K) (K * B) := by
  have hB0 : 0 < B := by linarith
  have hm0 := b.conn.noVacuum
  have hsL := sound_pos b.conn.θL
  have hρ := b.conn.ρL
  have h1 := b.hiL
  have h2 := b.hiR
  have h3 := b.kle
  have h4 := b.midρ
  have h5 := b.midθ
  have hk0 : 0 ≤ L.ρ / L.sound ^ 3 := by positivity
  have hmK : m / K ≤ m := div_le_self hm.le (by linarith)
  have a5 : midSound L R ≤ c₁ + c₃ - midSound L R := by linarith
  have a6 : c₁ + c₃ - midSound L R ≤ 2 * s₂ := by linarith
  have a7 : 0 ≤ c₁ + c₃ - midSound L R := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc m / K ≤ m := hmK
      _ ≤ L.ρ * (midSound L R / L.sound) ^ 3 := h4
      _ ≤ L.ρ * ((c₁ + c₃ - midSound L R) / L.sound) ^ 3 := by gcongr
  · calc L.ρ * ((c₁ + c₃ - midSound L R) / L.sound) ^ 3 = L.ρ / L.sound ^ 3 * (c₁ + c₃ - midSound L R) ^ 3 := by
          field_simp
      _ ≤ k₂ * (2 * s₂) ^ 3 := by gcongr
      _ = (k₂ * (2 * s₂) ^ 3) / B * B := by field_simp
      _ ≤ K * B := mul_le_mul_of_nonneg_right hK2 hB0.le
  · change |L.u + 3 * (L.sound - c₁) + 3 * (c₃ - midSound L R)| ≤ K * B
    have h6 := b.uL
    have h7 : (1 + 6 * s₂) * B ≤ K * B := mul_le_mul_of_nonneg_right hK3 hB0.le
    have h8 : 6 * s₂ * 1 ≤ 6 * s₂ * B := by gcongr
    rw [abs_le] at h6 ⊢
    constructor <;> linarith [h6.1, h6.2]
  · change m / K ≤ 3 / 5 * (c₁ + c₃ - midSound L R) ^ 2
    have : midSound L R ^ 2 ≤ (c₁ + c₃ - midSound L R) ^ 2 := by gcongr
    linarith
  · change 3 / 5 * (c₁ + c₃ - midSound L R) ^ 2 ≤ K * B
    have h6 : (c₁ + c₃ - midSound L R) ^ 2 ≤ (2 * s₂) ^ 2 := by gcongr
    have h7 : 4 * B ≤ K * B := mul_le_mul_of_nonneg_right hK1 hB0.le
    have h8 : (2 * s₂) ^ 2 = 4 * (5 / 3 * B) := by rw [← hsq]; ring
    linarith

private lemma mass_lip {m B s₁ s₂ k₂ : ℝ} {L R : State} (hm : 0 < m) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂)
    (b : Bds m B s₁ s₂ k₂ L R) (η η' : ℝ) :
    stateDist (massWave L R η) (massWave L R η') ≤
      2 * (3 * k₂ * (2 * s₂) ^ 2 + 3 + 2 * (2 * s₂)) * (s₂ ^ 3 / (m * s₁ ^ 3)) * |η - η'| := by
  have h := b.conn
  have hm0 := h.noVacuum
  have hsL := sound_pos h.θL
  have hk0 : 0 < L.ρ / L.sound ^ 3 := by have := h.ρL; positivity
  have hk₂ : 0 < k₂ := hk0.trans_le b.kle
  have h1 := b.hiL
  have h2 := b.hiR
  have b1 := cr_lip hm0 h.first hk0 (-η) (-η')
  have b2 := cr_lip hm0 h.third hk0 η η'
  have g1 := cr_ge (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η)
  have g2 := cr_ge (midSound L R) L.sound (L.ρ / L.sound ^ 3) (-η')
  have g3 := cr_ge (midSound L R) R.sound (L.ρ / L.sound ^ 3) η
  have g4 := cr_ge (midSound L R) R.sound (L.ρ / L.sound ^ 3) η'
  have g5 := cr_le h.first (L.ρ / L.sound ^ 3) (-η)
  have g6 := cr_le h.first (L.ρ / L.sound ^ 3) (-η')
  have g7 := cr_le h.third (L.ρ / L.sound ^ 3) η
  have g8 := cr_le h.third (L.ρ / L.sound ^ 3) η'
  rw [massWave_eq, massWave_eq]
  refine (ws_lip (H := 2 * s₂) hsL hk0.le b.kle (by linarith) (by linarith) (by linarith) (by linarith)).trans ?_
  have hinv : |η - η'| / (L.ρ / L.sound ^ 3 * midSound L R ^ 3) ≤ s₂ ^ 3 / (m * s₁ ^ 3) * |η - η'| := by
    have e : s₂ ^ 3 / (m * s₁ ^ 3) * |η - η'| = |η - η'| / (m / s₂ ^ 3 * s₁ ^ 3) := by field_simp
    rw [e]
    have := b.kge
    have := b.lo
    gcongr
  have e : |-η - -η'| = |η - η'| := by rw [← abs_neg]; congr 1; ring
  rw [e] at b1
  calc _ ≤ (3 * k₂ * (2 * s₂) ^ 2 + 3 + 2 * (2 * s₂)) *
        (s₂ ^ 3 / (m * s₁ ^ 3) * |η - η'| + s₂ ^ 3 / (m * s₁ ^ 3) * |η - η'|) :=
        mul_le_mul_of_nonneg_left (add_le_add (b1.trans hinv) (b2.trans hinv)) (by positivity)
    _ = _ := by ring

private lemma fan_bds {L R : State} (h : RarefactionConnected L R) (ξ : ℝ) :
    (midSound L R ≤ fanSound₁ L R ξ ∧ fanSound₁ L R ξ ≤ L.sound) ∧
      (midSound L R ≤ fanSound₃ L R ξ ∧ fanSound₃ L R ξ ≤ R.sound) :=
  ⟨⟨le_max_left _ _, max_le h.first (min_le_left _ _)⟩, ⟨le_max_left _ _, max_le h.third (min_le_left _ _)⟩⟩

private lemma centered_lip {m B s₁ s₂ k₂ : ℝ} {L R : State} (hs₂ : 0 < s₂) (b : Bds m B s₁ s₂ k₂ L R) (ξ ξ' : ℝ) :
    stateDist (centeredWave L R ξ) (centeredWave L R ξ') ≤
      (3 * k₂ * (2 * s₂) ^ 2 + 3 + 2 * (2 * s₂)) * |ξ - ξ'| := by
  have h := b.conn
  have hm0 := h.noVacuum
  have hsL := sound_pos h.θL
  have hk0 : 0 < L.ρ / L.sound ^ 3 := by have := h.ρL; positivity
  have hk₂ : 0 < k₂ := hk0.trans_le b.kle
  have h1 := b.hiL
  have h2 := b.hiR
  obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩⟩ := fan_bds h ξ
  obtain ⟨⟨g5, g6⟩, ⟨g7, g8⟩⟩ := fan_bds h ξ'
  rw [centeredWave_eq, centeredWave_eq]
  refine (ws_lip (H := 2 * s₂) hsL hk0.le b.kle (by linarith) (by linarith) (by linarith) (by linarith)).trans ?_
  have b1 : |fanSound₁ L R ξ - fanSound₁ L R ξ'| ≤ |ξ - ξ'| / 4 := by
    refine (clamp_lip _ _ _ _).trans (le_of_eq ?_)
    rw [show (L.u + 3 * L.sound - ξ) / 4 - (L.u + 3 * L.sound - ξ') / 4 = -((ξ - ξ') / 4) by ring, abs_neg, abs_div]
    norm_num
  have b2 : |fanSound₃ L R ξ - fanSound₃ L R ξ'| ≤ |ξ - ξ'| / 4 := by
    refine (clamp_lip _ _ _ _).trans (le_of_eq ?_)
    rw [show (ξ - R.u + 3 * R.sound) / 4 - (ξ' - R.u + 3 * R.sound) / 4 = (ξ - ξ') / 4 by ring, abs_div]
    norm_num
  exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (ξ - ξ')]) (by positivity)

private lemma mass_ends {m B s₁ s₂ k₂ K : ℝ} {L R : State} (hs₂ : 0 < s₂) (b : Bds m B s₁ s₂ k₂ L R)
    (hK : k₂ * s₂ ^ 4 ≤ K) : (∀ η ≤ -K, massWave L R η = L) ∧ (∀ η ≥ K, massWave L R η = R) := by
  have h := b.conn
  have hm0 := h.noVacuum
  have hsL := sound_pos h.θL
  have hsR := sound_pos h.θR
  have hk0 : 0 < L.ρ / L.sound ^ 3 := by have := h.ρL; positivity
  have hk₂ : 0 < k₂ := hk0.trans_le b.kle
  have hKk : ∀ c, 0 < c → c ≤ s₂ → L.ρ / L.sound ^ 3 * c ^ 4 ≤ K := by
    intro c hc0 hc
    refine le_trans ?_ hK
    have := b.kle
    gcongr
  have hK0 : 0 < K := lt_of_lt_of_le (by positivity) hK
  constructor
  · intro η hη
    have := hKk _ hsL b.hiL
    rw [massWave_eq, cr_high hm0 h.first hk0 (by linarith),
      cr_low hm0 h.third hk0 (le_trans (by linarith : η ≤ 0) (by positivity))]
    exact ws_left h
  · intro η hη
    have := hKk _ hsR b.hiR
    rw [massWave_eq, cr_high hm0 h.third hk0 (by linarith),
      cr_low hm0 h.first hk0 (le_trans (by linarith : -η ≤ 0) (by positivity))]
    exact ws_right h

private lemma centered_ends {m B s₁ s₂ k₂ K : ℝ} {L R : State} (b : Bds m B s₁ s₂ k₂ L R)
    (hK : B + 3 * s₂ ≤ K) (hs₂ : 0 < s₂) :
    (∀ ξ ≤ -K, centeredWave L R ξ = L) ∧ (∀ ξ ≥ K, centeredWave L R ξ = R) := by
  have h := b.conn
  have hm0 := h.noVacuum
  have h1 := b.hiL
  have h2 := b.hiR
  have h3 := abs_le.mp b.uL
  have h4 := abs_le.mp b.uR
  constructor
  · intro ξ hξ
    have e1 : fanSound₁ L R ξ = L.sound := by
      unfold fanSound₁
      rw [min_eq_left (by linarith [h3.1]), max_eq_right h.first]
    have e3 : fanSound₃ L R ξ = midSound L R := by
      unfold fanSound₃
      exact max_eq_left ((min_le_right _ _).trans (by linarith [h4.1]))
    rw [centeredWave_eq, e1, e3]
    exact ws_left h
  · intro ξ hξ
    have e1 : fanSound₁ L R ξ = midSound L R := by
      unfold fanSound₁
      exact max_eq_left ((min_le_right _ _).trans (by linarith [h3.2]))
    have e3 : fanSound₃ L R ξ = R.sound := by
      unfold fanSound₃
      rw [min_eq_left (by linarith [h4.2]), max_eq_right h.third]
    rw [centeredWave_eq, e1, e3]
    exact ws_right h

/-- `M^R(Ξ(η), ·)` is the Maxwellian with the parameters `(τ^R, u^R, θ^R)(η)`, and the centered wave is Lipschitz
continuous and constant outside of a bounded interval, with constants that depend only on the box. -/
theorem centered_wave_props {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ K ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      (∀ η, centeredWave L R (fanMap L R η) = massWave L R η) ∧
      (∀ η, (massWave L R η).InBox (m / K) (K * B)) ∧ (∀ ξ, (centeredWave L R ξ).InBox (m / K) (K * B)) ∧
      (∀ η η', stateDist (massWave L R η) (massWave L R η') ≤ K * |η - η'|) ∧
      (∀ ξ ξ', stateDist (centeredWave L R ξ) (centeredWave L R ξ') ≤ K * |ξ - ξ'|) ∧
      (∀ η ≤ -K, massWave L R η = L) ∧ (∀ η ≥ K, massWave L R η = R) ∧
      (∀ ξ ≤ -K, centeredWave L R ξ = L) ∧ (∀ ξ ≥ K, centeredWave L R ξ = R) := by
  have hB0 : 0 < B := by linarith
  obtain ⟨s₁, hs₁, s₂, hs₂, k₂, hk₂, hsq, hall⟩ := exists_bds hm hB
  have t1 : 0 < k₂ * (2 * s₂) ^ 3 / B := by positivity
  have t2 : 0 < 2 * (3 * k₂ * (2 * s₂) ^ 2 + 3 + 2 * (2 * s₂)) * (s₂ ^ 3 / (m * s₁ ^ 3)) := by positivity
  have t3 : 0 < 3 * k₂ * (2 * s₂) ^ 2 + 3 + 2 * (2 * s₂) := by positivity
  have t4 : 0 < k₂ * s₂ ^ 4 := by positivity
  refine ⟨4 + k₂ * (2 * s₂) ^ 3 / B + 6 * s₂ + 2 * (3 * k₂ * (2 * s₂) ^ 2 + 3 + 2 * (2 * s₂)) * (s₂ ^ 3 / (m * s₁ ^ 3))
    + (3 * k₂ * (2 * s₂) ^ 2 + 3 + 2 * (2 * s₂)) + k₂ * s₂ ^ 4 + B, by linarith, ?_⟩
  intro L R h hL hR hM
  have b := hall L R h hL hR hM
  have e1 := mass_ends (K := 4 + k₂ * (2 * s₂) ^ 3 / B + 6 * s₂ + 2 * (3 * k₂ * (2 * s₂) ^ 2 + 3 + 2 * (2 * s₂)) * (s₂ ^ 3 / (m * s₁ ^ 3))
    + (3 * k₂ * (2 * s₂) ^ 2 + 3 + 2 * (2 * s₂)) + k₂ * s₂ ^ 4 + B) hs₂ b (by linarith)
  have e2 := centered_ends (K := 4 + k₂ * (2 * s₂) ^ 3 / B + 6 * s₂ + 2 * (3 * k₂ * (2 * s₂) ^ 2 + 3 + 2 * (2 * s₂)) * (s₂ ^ 3 / (m * s₁ ^ 3))
    + (3 * k₂ * (2 * s₂) ^ 2 + 3 + 2 * (2 * s₂)) + k₂ * s₂ ^ 4 + B) b (by linarith) hs₂
  refine ⟨centered_fanMap h, ?_, ?_, ?_, ?_, e1.1, e1.2, e2.1, e2.2⟩
  · intro η
    rw [massWave_eq]
    exact ws_box hm hB hs₂ hsq hk₂ (by linarith) (by linarith) (by linarith) b
      (cr_ge _ _ _ _) (cr_le h.first _ _) (cr_ge _ _ _ _) (cr_le h.third _ _)
  · intro ξ
    rw [centeredWave_eq]
    obtain ⟨⟨g1, g2⟩, ⟨g3, g4⟩⟩ := fan_bds h ξ
    exact ws_box hm hB hs₂ hsq hk₂ (by linarith) (by linarith) (by linarith) b g1 g2 g3 g4
  · intro η η'
    exact (mass_lip hm hs₁ hs₂ b η η').trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · intro ξ ξ'
    exact (centered_lip hs₂ b ξ ξ').trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))

end GasFollowsEuler
