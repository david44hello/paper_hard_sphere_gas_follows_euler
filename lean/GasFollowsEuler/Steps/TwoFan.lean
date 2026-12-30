-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoWaveRef

import GasFollowsEuler.Steps.CenteredWave

import Mathlib.Tactic

@[expose] public section

/-!
# The distance of the smooth wave from the centered wave (Lemma 9.2)
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The centered wave of the age `t` in the mass coordinate: `(τ^R, u^R, θ^R)(y / t)` for `t ≠ 0`, and for `t = 0` the constant states
at `-∞` for `y < 0` and at `+∞` for `y ≥ 0`. -/
noncomputable def agedMass (L R : State) (t y : ℝ) : State :=
  if t = 0 then (if y < 0 then L else R) else massWave L R (y / t)

/-- The solution of `∂_t w + w ∂_y w = 0` for the jump from `w₋` to `w₊` at `y = 0`. -/
noncomputable def agedFan (wm wp t y : ℝ) : ℝ := if t = 0 then (if y < 0 then wm else wp) else WaveAux.clamp wm wp (y / t)

/-! ### One wave -/

private lemma tail_sq {β e z K v : ℝ} (hv0 : 0 ≤ v) (hvβ : v ≤ β) (hez : 0 ≤ e * |z|)
    (h : ∀ Y > 0, Y ≤ e * |z| - |K| → v ≤ β * (1 / Y)) :
    v ^ 2 * (1 + (e * z) ^ 2) ≤ (5 + 4 * K ^ 2) * β ^ 2 := by
  have hβ : 0 ≤ β := hv0.trans hvβ
  have e0 : (e * z) ^ 2 = (e * |z|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  rw [e0]
  set x := e * |z| with hx
  have hK := abs_nonneg K
  have hv2 : v ^ 2 ≤ β ^ 2 := pow_le_pow_left₀ hv0 hvβ 2
  have hβ2 : 0 ≤ β ^ 2 := sq_nonneg β
  have hK2 : |K| ^ 2 = K ^ 2 := sq_abs K
  rcases le_or_gt x (2 * |K|) with h1 | h1
  · have h2 : x ^ 2 ≤ 4 * K ^ 2 := by rw [← hK2]; nlinarith
    calc v ^ 2 * (1 + x ^ 2) ≤ β ^ 2 * (1 + 4 * K ^ 2) := by gcongr
      _ ≤ _ := by nlinarith
  · have hx0 : 0 < x := by linarith
    have h2 := h (x / 2) (by positivity) (by linarith)
    have h3 : v * x ≤ 2 * β := by
      have h4 := mul_le_mul_of_nonneg_right h2 hx0.le
      have h5 : β * (1 / (x / 2)) * x = 2 * β := by field_simp
      linarith
    have h6 : (v * x) ^ 2 ≤ (2 * β) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
    have h7 : 0 ≤ K ^ 2 * β ^ 2 := by positivity
    nlinarith

private lemma arctan_far' {ξ Y : ℝ} (hY : 0 < Y) (h : Y ≤ ξ) : Real.pi / 2 - Real.arctan ξ ≤ 1 / Y := by
  have hξ : 0 < ξ := hY.trans_le h
  rw [← Real.arctan_inv_of_pos hξ, ← one_div]
  exact (Real.arctan_le_self (by positivity)).trans (one_div_le_one_div_of_le hY h)

/-- The distance of the datum from its limit on the side of `z`, as a function of `z`. -/
private lemma datum_tail {wm wp ε K : ℝ} (hw : wm < wp) (hε : 0 < ε) (z : ℝ) :
    (0 ≤ z → (wp - waveDatum wm wp ε K z) ^ 2 * (1 + (ε * (wp - wm) * z) ^ 2) ≤ (5 + 4 * K ^ 2) * (wp - wm) ^ 2) ∧
      (z ≤ 0 → (waveDatum wm wp ε K z - wm) ^ 2 * (1 + (ε * (wp - wm) * z) ^ 2) ≤ (5 + 4 * K ^ 2) * (wp - wm) ^ 2) := by
  have hβ : 0 < wp - wm := sub_pos.2 hw
  have h := (waveDatum_data hw hε K).bounds z
  have hpi := Real.pi_pos
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hdiv : (wp - wm) / Real.pi ≤ wp - wm := div_le_self hβ.le hpi1
  set e := ε * (wp - wm) with he
  have he0 : 0 < e := by positivity
  constructor
  · intro hz
    refine tail_sq (by linarith) (by linarith) (by positivity) fun Y hY hYz => ?_
    rw [abs_of_nonneg hz] at hYz
    have e1 : wp - waveDatum wm wp ε K z = (wp - wm) / Real.pi * (Real.pi / 2 - Real.arctan (e * z + K)) := by
      change wp - ((wm + wp) / 2 + (wp - wm) / Real.pi * Real.arctan (e * z + K)) = _
      generalize Real.arctan (e * z + K) = X
      field_simp; ring
    rw [e1]
    refine mul_le_mul hdiv (arctan_far' hY (by linarith [neg_abs_le K])) ?_ hβ.le
    linarith [Real.arctan_lt_pi_div_two (e * z + K)]
  · intro hz
    refine tail_sq (by linarith) (by linarith) (by positivity) fun Y hY hYz => ?_
    rw [abs_of_nonpos hz] at hYz
    have e1 : waveDatum wm wp ε K z - wm = (wp - wm) / Real.pi * (Real.pi / 2 - Real.arctan (-(e * z + K))) := by
      rw [Real.arctan_neg]
      change (wm + wp) / 2 + (wp - wm) / Real.pi * Real.arctan (e * z + K) - wm = _
      generalize Real.arctan (e * z + K) = X
      field_simp; ring
    rw [e1]
    refine mul_le_mul hdiv (arctan_far' hY (by linarith [le_abs_self K])) ?_ hβ.le
    linarith [Real.arctan_lt_pi_div_two (-(e * z + K))]

/-- On the characteristic that starts at `z` the difference of the two solutions is at most the distance of the datum from its limit,
and at most `|z| / t`. -/
private lemma fan_char {wm wp b z t : ℝ} (hb : wm ≤ b ∧ b ≤ wp) (ht : 0 ≤ t) :
    ((0 ≤ z → |b - agedFan wm wp t (z + t * b)| ≤ wp - b) ∧ (z < 0 → |b - agedFan wm wp t (z + t * b)| ≤ b - wm)) ∧
      |b - agedFan wm wp t (z + t * b)| * t ≤ |z| := by
  rcases ht.eq_or_lt with rfl | ht
  · have e : agedFan wm wp 0 (z + 0 * b) = if z < 0 then wm else wp := by unfold agedFan; simp
    rw [e]
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, by simp⟩
    · rw [ite_eq_right (not_lt.2 h), abs_sub_comm, abs_of_nonneg (by linarith)]
    · rw [ite_eq_left h, abs_of_nonneg (by linarith)]
  · have e1 : (z + t * b) / t = b + z / t := by field_simp; ring
    have e : agedFan wm wp t (z + t * b) = WaveAux.clamp wm wp (b + z / t) := by
      unfold agedFan; rw [ite_eq_right ht.ne', e1]
    rw [e]
    have hw : wm ≤ wp := hb.1.trans hb.2
    have hc := WaveAux.clamp_self hb.1 hb.2
    have hm := WaveAux.clamp_mem hw (b + z / t)
    rcases le_total 0 z with hz | hz
    · have h0 : 0 ≤ z / t := by positivity
      have h1 := WaveAux.clamp_mono (wm := wm) (wp := wp) (show b ≤ b + z / t by linarith)
      have h2 := WaveAux.clamp_lip (wm := wm) (wp := wp) (show b ≤ b + z / t by linarith)
      rw [hc] at h1 h2
      have h3 : |b - WaveAux.clamp wm wp (b + z / t)| = WaveAux.clamp wm wp (b + z / t) - b := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [h3]
      refine ⟨⟨fun _ => by linarith [hm.2], fun h => absurd hz (not_le.2 h)⟩, ?_⟩
      calc _ ≤ z / t * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
        _ = |z| := by rw [abs_of_nonneg hz]; field_simp
    · have h0 : z / t ≤ 0 := div_nonpos_of_nonpos_of_nonneg hz ht.le
      have h1 := WaveAux.clamp_mono (wm := wm) (wp := wp) (show b + z / t ≤ b by linarith)
      have h2 := WaveAux.clamp_lip (wm := wm) (wp := wp) (show b + z / t ≤ b by linarith)
      rw [hc] at h1 h2
      rw [abs_of_nonneg (by linarith)]
      refine ⟨⟨fun h => ?_, fun _ => by linarith [hm.1]⟩, ?_⟩
      · have : z = 0 := le_antisymm hz h
        rw [this, zero_div, add_zero, hc]; linarith [hb.2]
      · calc _ ≤ -(z / t) * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
          _ = |z| := by rw [abs_of_nonpos hz]; field_simp

/-- The algebra: `(1 + t d') E² (1 + x²) ≤ const β²`. -/
private lemma fan_alg {β e t z K E κ g : ℝ} (hβ : 0 ≤ β) (he : 0 ≤ e) (ht : 0 ≤ t) (hE : 0 ≤ E) (hκ : 1 ≤ κ)
    (h1 : E ^ 2 * (1 + (e * z) ^ 2) ≤ κ * β ^ 2) (h2 : E * t ≤ |z|) (hg : 0 ≤ g)
    (hg2 : g * (1 + (e * z) ^ 2) ≤ β * e * (2 + 2 * K ^ 2)) :
    (1 + t * g) * E ^ 2 * (1 + (e * z) ^ 2) ≤ κ * (3 + 2 * K ^ 2) * β ^ 2 := by
  set x := e * z with hx
  have h3 : t * e * E ^ 2 ≤ κ * β := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have h4 : (E * t) ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ (by positivity) h2 2
    calc (t * e * E ^ 2) ^ 2 = e ^ 2 * (E * t) ^ 2 * E ^ 2 := by ring
      _ ≤ e ^ 2 * z ^ 2 * E ^ 2 := by gcongr
      _ = E ^ 2 * x ^ 2 := by rw [hx]; ring
      _ ≤ E ^ 2 * (1 + x ^ 2) := by gcongr; linarith
      _ ≤ κ * β ^ 2 := h1
      _ ≤ κ ^ 2 * β ^ 2 := by gcongr; exact le_self_pow₀ hκ (by norm_num)
      _ = _ := by ring
  have h5 : t * g * E ^ 2 * (1 + x ^ 2) ≤ κ * (2 + 2 * K ^ 2) * β ^ 2 := by
    calc t * g * E ^ 2 * (1 + x ^ 2) = t * E ^ 2 * (g * (1 + x ^ 2)) := by ring
      _ ≤ t * E ^ 2 * (β * e * (2 + 2 * K ^ 2)) := by gcongr
      _ = (t * e * E ^ 2) * (β * (2 + 2 * K ^ 2)) := by ring
      _ ≤ (κ * β) * (β * (2 + 2 * K ^ 2)) := by gcongr
      _ = _ := by ring
  calc _ = E ^ 2 * (1 + x ^ 2) + t * g * E ^ 2 * (1 + x ^ 2) := by ring
    _ ≤ κ * β ^ 2 + κ * (2 + 2 * K ^ 2) * β ^ 2 := add_le_add h1 h5
    _ = _ := by ring

/-- Lemma 9.2 for one wave. The constant depends only on `K` and on an upper bound of the strength. -/
theorem fan_one {B₀ : ℝ} (hB₀ : 0 < B₀) (K : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ wm wp ε : ℝ, wm ≤ wp → wp - wm ≤ B₀ → ε ∈ Ioc (0 : ℝ) 1 → ∀ t ≥ 0,
      (∫⁻ y, ENNReal.ofReal ((burgersFlow (waveDatum wm wp ε K) t y - agedFan wm wp t y) ^ 2)) ≤
        ENNReal.ofReal (C / ε) := by
  set κ := 5 + 4 * K ^ 2 with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ]; nlinarith [sq_nonneg K]
  set M := κ * (3 + 2 * K ^ 2) with hM
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le hκ1 (by nlinarith [sq_nonneg K])
  refine ⟨M * (B₀ * Real.pi) + 1, by have := Real.pi_pos; nlinarith [mul_pos (mul_pos (by linarith : 0 < M) hB₀) Real.pi_pos], ?_⟩
  intro wm wp ε hw hB hε t ht
  have hε0 := hε.1
  have hpi := Real.pi_pos
  have hC0 : 0 ≤ M * (B₀ * Real.pi) := by positivity
  rcases hw.eq_or_lt with rfl | hlt
  · have h0 : ∀ y, (burgersFlow (waveDatum wm wm ε K) t y - agedFan wm wm t y) ^ 2 = 0 := by
      intro y
      have e1 : burgersFlow (waveDatum wm wm ε K) t y = wm := by rw [waveDatum_const]; rfl
      have e2 : agedFan wm wm t y = wm := by unfold agedFan WaveAux.clamp; simp
      rw [e1, e2]; simp
    simp [h0]
  have h := waveDatum_data hlt hε0 K
  set d := waveDatum wm wp ε K with hd
  set β := wp - wm with hβ
  have hβ0 : 0 < β := sub_pos.2 hlt
  set e := ε * β with he
  have he0 : 0 < e := by positivity
  set a := β / Real.pi * e with ha
  have hpos := Slow.burgers_time_pos h.ha ht
  -- the change of the variable
  have hchar : (∫⁻ y, ENNReal.ofReal ((burgersFlow d t y - agedFan wm wp t y) ^ 2)) =
      ∫⁻ z, ENNReal.ofReal (1 + t * (a / (1 + (e * z + K) ^ 2))) * ENNReal.ofReal ((d z - agedFan wm wp t (z + t * d z)) ^ 2) := by
    have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := fun z => z + t * d z)
      (f' := fun z => 1 + t * (a / (1 + (e * z + K) ^ 2))) MeasurableSet.univ
      (fun z _ => (Slow.burgers_shift_deriv h t z).hasDerivWithinAt) (Slow.burgers_shift_strict h hpos).injective.injOn
      (fun y => ENNReal.ofReal ((burgersFlow d t y - agedFan wm wp t y) ^ 2))
    have h2 : (fun z => z + t * d z) '' univ = univ := by
      rw [image_univ]; exact (Slow.burgers_shift_surj h t).range_eq
    rw [h2, Measure.restrict_univ] at h1
    rw [h1]
    refine lintegral_congr fun z => ?_
    have h3 : burgersFlow d t (z + t * d z) = d z := congrArg d (Slow.burgers_foot_shift h hpos z)
    rw [abs_of_nonneg (Slow.burgers_jac_pos hpos _).le, h3]
  rw [hchar]
  have key : ∀ z, ENNReal.ofReal (1 + t * (a / (1 + (e * z + K) ^ 2))) * ENNReal.ofReal ((d z - agedFan wm wp t (z + t * d z)) ^ 2) ≤
      ENNReal.ofReal (M * β ^ 2 * (1 + (z / (1 / e)) ^ 2)⁻¹) := by
    intro z
    have hbd := h.bounds z
    obtain ⟨⟨c1, c2⟩, c3⟩ := fan_char (z := z) hbd ht
    obtain ⟨t1, t2⟩ := datum_tail (K := K) hlt hε0 z
    set E := |d z - agedFan wm wp t (z + t * d z)| with hE
    have hE0 : 0 ≤ E := abs_nonneg _
    have hS : 0 < 1 + (e * z) ^ 2 := by positivity
    have g1 : E ^ 2 * (1 + (e * z) ^ 2) ≤ κ * β ^ 2 := by
      rcases lt_or_ge z 0 with hz | hz
      · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE0 (c2 hz) 2) hS.le).trans (t2 hz.le)
      · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hE0 (c1 hz) 2) hS.le).trans (t1 hz)
    have hg0 : 0 ≤ a / (1 + (e * z + K) ^ 2) := div_nonneg h.ha (by positivity)
    have g2 : a / (1 + (e * z + K) ^ 2) * (1 + (e * z) ^ 2) ≤ β * e * (2 + 2 * K ^ 2) := by
      have hD : 0 < 1 + (e * z + K) ^ 2 := by positivity
      rw [div_mul_eq_mul_div, div_le_iff₀ hD]
      have e1 : 1 + (e * z) ^ 2 ≤ (2 + 2 * K ^ 2) * (1 + (e * z + K) ^ 2) := by
        nlinarith [sq_nonneg (e * z + 2 * K), sq_nonneg (K * (e * z + K)), sq_nonneg (e * z + K)]
      have e2 : a ≤ β * e := by
        rw [ha]
        exact mul_le_mul_of_nonneg_right (div_le_self hβ0.le (by linarith [Real.pi_gt_three])) he0.le
      calc a * (1 + (e * z) ^ 2) ≤ β * e * ((2 + 2 * K ^ 2) * (1 + (e * z + K) ^ 2)) :=
            mul_le_mul e2 e1 hS.le (by positivity)
        _ = _ := by ring
    have g3 := fan_alg (K := K) hβ0.le he0.le ht hE0 hκ1 g1 c3 hg0 g2
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e3 : z / (1 / e) = e * z := by field_simp
    rw [e3, ← div_eq_mul_inv, le_div_iff₀ hS, ← sq_abs (d z - agedFan wm wp t (z + t * d z))]
    exact g3
  refine (lintegral_mono key).trans ?_
  rw [WaveAux.lintegral_lorentz (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc M * β ^ 2 * (1 / e * Real.pi) = M * (β * Real.pi) / ε := by rw [he]; field_simp
    _ ≤ (M * (B₀ * Real.pi) + 1) / ε := by
        refine div_le_div_of_nonneg_right ?_ hε0.le
        have : M * (β * Real.pi) ≤ M * (B₀ * Real.pi) := by gcongr
        linarith

/-- The distance of the states is at most a constant times the sum of the distances of the two waves. -/
theorem fan_state {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ Ks ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B →
      (midState L R).InBox m B → ∀ K₂ ≥ Ks, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 0, ∀ y,
        stateDist ((smoothWave L R K₂ ε).state t y) (agedMass L R t y) ≤
          C * (|firstW L R K₂ ε t y - agedFan (-(massK L * L.sound ^ 4)) (-(massK L * midSound L R ^ 4)) t y| +
            |thirdW L R K₂ ε t y - agedFan (massK L * midSound L R ^ 4) (massK L * R.sound ^ 4) t y|) := by
  obtain ⟨C, Ca, a, b, a', b', N, Ks, hKs, hN, hb, hC, hCa, H⟩ := exists_slowPair hm hB
  obtain ⟨K₀, hK₀, hwave⟩ := centered_wave_props hm hB
  have hN0 : 0 < N := by linarith
  by_cases ha' : 0 < a'
  swap
  · refine ⟨Ks, hKs, 1, le_rfl, fun L R h1 h2 h3 h4 K₂ hK₂ ε hε => ?_⟩
    obtain ⟨-, -, -, -, -, hp⟩ := H L R h1 h2 h3 h4 K₂ (hKs.trans hK₂) ε hε
    obtain ⟨δ, p₁, q₁, p₃, q₃, P⟩ := hp hK₂
    exact absurd P.ha' ha'
  have hKK : 0 < WaveAux.KK a' N := by unfold WaveAux.KK; positivity
  refine ⟨Ks, hKs, WaveAux.KK a' N + 1, by linarith, ?_⟩
  intro L R hLR hL hR hMid K₂ hK₂ ε hε t ht y
  obtain ⟨-, -, -, -, -, hp⟩ := H L R hLR hL hR hMid K₂ (hKs.trans hK₂) ε hε
  obtain ⟨δ, p₁, q₁, p₃, q₃, P⟩ := hp hK₂
  obtain ⟨-, -, -, -, -, w6, w7, -, -⟩ := hwave L R hLR hL hR hMid
  set k := massK L with hk
  set xm := k * midSound L R ^ 4 with hxm
  set xL := k * L.sound ^ 4 with hxL
  set xR := k * R.sound ^ 4 with hxR
  set u0 := L.u + 3 * L.sound - 3 * midSound L R with hu0
  have xm0 : 0 < xm := lt_of_lt_of_le P.ha P.hm
  -- the point of the centered wave
  have hη : ∃ η : ℝ, agedMass L R t y = massWave L R η ∧ agedFan (-xL) (-xm) t y = WaveAux.clamp (-xL) (-xm) η ∧
      agedFan xm xR t y = WaveAux.clamp xm xR η := by
    rcases eq_or_ne t 0 with rfl | ht0
    · have hbig : xL ≤ K₀ + b ∧ xR ≤ K₀ + b := ⟨by linarith [P.hL], by linarith [P.hR]⟩
      have mL := P.mL
      have mR := P.mR
      by_cases hy : y < 0
      · refine ⟨-(K₀ + b), ?_, ?_, ?_⟩
        · unfold agedMass; rw [ite_eq_left rfl, ite_eq_left hy]; exact (w6 _ (by linarith)).symm
        · unfold agedFan; rw [ite_eq_left rfl, ite_eq_left hy]
          exact (WaveAux.clamp_left (by linarith)).symm
        · unfold agedFan; rw [ite_eq_left rfl, ite_eq_left hy]
          exact (WaveAux.clamp_left (by linarith)).symm
      · refine ⟨K₀ + b, ?_, ?_, ?_⟩
        · unfold agedMass; rw [ite_eq_left rfl, ite_eq_right hy]; exact (w7 _ (by linarith)).symm
        · unfold agedFan WaveAux.clamp; rw [ite_eq_left rfl, ite_eq_right hy, min_eq_left (by linarith), max_eq_right (by linarith)]
        · unfold agedFan WaveAux.clamp; rw [ite_eq_left rfl, ite_eq_right hy, min_eq_left (by linarith), max_eq_right (by linarith)]
    · exact ⟨y / t, by unfold agedMass; rw [ite_eq_right ht0], by unfold agedFan; rw [ite_eq_right ht0],
        by unfold agedFan; rw [ite_eq_right ht0]⟩
  obtain ⟨η, h1, h2, h3⟩ := hη
  rw [h1, h2, h3]
  obtain ⟨hmw, X, hX, hT⟩ := WaveAux.massWave_eq hLR (k := k) (xm := xm) (xL := xL) (xR := xR) rfl rfl rfl rfl η
  have hmw' : massWave L R η = _ := hmw
  have htn := P.tn ht
  have q1 := WaveAux.clamp_mem (wm := -xL) (wp := -xm) (by linarith [P.mL]) η
  have q3 := WaveAux.clamp_mem P.mR η
  set x₁ := -WaveAux.clamp (-xL) (-xm) η with hx₁
  set x₃ := WaveAux.clamp xm xR η with hx₃
  have c1 : x₁ ∈ Icc a b := ⟨by linarith [q1.2, P.hm], by linarith [q1.1, P.hL]⟩
  have c3 : x₃ ∈ Icc a b := ⟨by linarith [q3.1, P.hm], by linarith [q3.2, P.hR]⟩
  have hXm : X ∈ Icc a b := by rcases hX with h | h <;> rw [h] <;> assumption
  set τR := WaveAux.fT k x₁ + WaveAux.fT k x₃ - WaveAux.fT k xm with hτR
  have hτ : τR ∈ Icc a' b' := by
    rw [hT]; exact ⟨by linarith [P.fb.T_lo _ hXm], by linarith [P.fb.T_hi _ hXm, P.hb']⟩
  set w₁ := firstW L R K₂ ε with hw₁
  set w₃ := thirdW L R K₂ ε with hw₃
  have e1 : |w₁ t y - WaveAux.clamp (-xL) (-xm) η| = |-w₁ t y - x₁| := by
    rw [hx₁, ← abs_neg]; congr 1; ring
  have g1 := WaveAux.lip_of_deriv P.T_deriv P.fb.T1_hi (P.m1 htn y) c1
  have g3 := WaveAux.lip_of_deriv P.T_deriv P.fb.T1_hi (P.m3 htn y) c3
  have hS : ∀ x ∈ Icc a b, HasDerivAt (WaveAux.fS k) (WaveAux.fS1 k x) x := fun x hx =>
    WaveAux.fS_deriv k (lt_of_lt_of_le P.ha hx.1)
  have s1 := WaveAux.lip_of_deriv hS P.fb.S1_hi (P.m1 htn y) c1
  have s3 := WaveAux.lip_of_deriv hS P.fb.S1_hi (P.m3 htn y) c3
  have hbx := P.box t htn y
  set D := |-w₁ t y - x₁| + |w₃ t y - x₃| with hD
  have hD0 : 0 ≤ D := by positivity
  have gT : |WaveAux.tb k xm w₁ w₃ t y - τR| ≤ N * D := by
    have e : WaveAux.tb k xm w₁ w₃ t y - τR =
        (WaveAux.fT k (-w₁ t y) - WaveAux.fT k x₁) + (WaveAux.fT k (w₃ t y) - WaveAux.fT k x₃) := by
      rw [hτR]; unfold WaveAux.tb; ring
    rw [e, hD, mul_add]
    exact (abs_add_le _ _).trans (add_le_add g1 g3)
  have gu : |WaveAux.ub k u0 w₁ w₃ t y - (-3 * WaveAux.fS k x₁ + 3 * WaveAux.fS k x₃ + u0)| ≤ 3 * N * D := by
    have e : WaveAux.ub k u0 w₁ w₃ t y - (-3 * WaveAux.fS k x₁ + 3 * WaveAux.fS k x₃ + u0) =
        -3 * (WaveAux.fS k (-w₁ t y) - WaveAux.fS k x₁) + 3 * (WaveAux.fS k (w₃ t y) - WaveAux.fS k x₃) := by
      unfold WaveAux.ub; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, show |(-3 : ℝ)| = 3 by norm_num, show |(3 : ℝ)| = 3 by norm_num, hD]
    linarith
  have hH : ∀ x ∈ Icc a' b', HasDerivAt (WaveAux.fH k) (WaveAux.fH1 k x) x := fun x hx =>
    WaveAux.fH_deriv k (lt_of_lt_of_le ha' hx.1)
  have gH := WaveAux.lip_of_deriv hH P.fb.H1_hi hbx hτ
  have gI := WaveAux.inv_lip ha' hbx.1 hτ.1
  rw [e1, hmw']
  change |(WaveAux.tb k xm w₁ w₃ t y)⁻¹ - τR⁻¹| + |WaveAux.ub k u0 w₁ w₃ t y - (-3 * WaveAux.fS k x₁ + 3 * WaveAux.fS k x₃ + u0)| +
    |WaveAux.fH k (WaveAux.tb k xm w₁ w₃ t y) - WaveAux.fH k τR| ≤ (WaveAux.KK a' N + 1) * D
  have gI' : |WaveAux.tb k xm w₁ w₃ t y - τR| / a' ^ 2 ≤ N * D / a' ^ 2 := by gcongr
  have gH' : N * |WaveAux.tb k xm w₁ w₃ t y - τR| ≤ N * (N * D) := by gcongr
  have e2 : (WaveAux.KK a' N + 1) * D = N * D / a' ^ 2 + 3 * N * D + N * (N * D) + D := by unfold WaveAux.KK; ring
  rw [e2]
  linarith

/-- **Lemma 9.2.** `∫ 𝗅(t, y)² dy ≤ C(K₂) / ε` for all `t ≥ 0`, where `𝗅` is the distance between the states of the smooth wave and of
the centered wave. The number `K_*` depends only on the box, and `C` also on `K₂`. -/
theorem fan_distance {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ Ks ≥ (1 : ℝ), ∀ K₂ ≥ Ks, ∃ C ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B →
      (midState L R).InBox m B → ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 0,
        (∫⁻ y, ENNReal.ofReal (stateDist ((smoothWave L R K₂ ε).state t y) (agedMass L R t y) ^ 2)) ≤
          ENNReal.ofReal (C / ε) := by
  obtain ⟨C, Ca, a, b, a', b', N, Ks, hKs, hN, hb, hC, hCa, H⟩ := exists_slowPair hm hB
  obtain ⟨Ks', hKs', C', hC', hst⟩ := fan_state hm hB
  refine ⟨max Ks Ks', le_max_of_le_left hKs, fun K₂ hK₂ => ?_⟩
  obtain ⟨M₁, hM₁, h₁⟩ := fan_one (B₀ := b) (by linarith) K₂
  obtain ⟨M₃, hM₃, h₃⟩ := fan_one (B₀ := b) (by linarith) (-K₂)
  have hC'0 : 0 < C' := by linarith
  refine ⟨2 * C' ^ 2 * (M₁ + M₃), ?_, ?_⟩
  · have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC' (n := 2)) (show 1 ≤ M₁ + M₃ by linarith)
    linarith
  intro L R hLR hL hR hMid ε hε t ht
  have hε0 := hε.1
  have hK1 : Ks ≤ K₂ := (le_max_left _ _).trans hK₂
  obtain ⟨-, -, -, -, -, hp⟩ := H L R hLR hL hR hMid K₂ (hKs.trans hK1) ε hε
  obtain ⟨δ, p₁, q₁, p₃, q₃, P⟩ := hp hK1
  set xm := massK L * midSound L R ^ 4 with hxm
  set xL := massK L * L.sound ^ 4 with hxL
  set xR := massK L * R.sound ^ 4 with hxR
  have i1 : (∫⁻ y, ENNReal.ofReal ((firstW L R K₂ ε t y - agedFan (-xL) (-xm) t y) ^ 2)) ≤ ENNReal.ofReal (M₁ / ε) :=
    h₁ (-xL) (-xm) ε (by linarith [P.mL]) (by linarith [P.hL, P.hm, P.ha]) hε t ht
  have i3 : (∫⁻ y, ENNReal.ofReal ((thirdW L R K₂ ε t y - agedFan xm xR t y) ^ 2)) ≤ ENNReal.ofReal (M₃ / ε) :=
    h₃ xm xR ε P.mR (by linarith [P.hR, P.hm, P.ha]) hε t ht
  have hc1 : Measurable (firstW L R K₂ ε t) :=
    (continuous_iff_continuousAt.2 fun y => (P.W1.d2.hy t (P.tn ht) y).continuousAt).measurable
  have hcf : Measurable (agedFan (-xL) (-xm) t) := by
    unfold agedFan WaveAux.clamp
    split_ifs
    · exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    · fun_prop
  have hmeas : Measurable fun y => ENNReal.ofReal ((firstW L R K₂ ε t y - agedFan (-xL) (-xm) t y) ^ 2) :=
    ((hc1.sub hcf).pow_const 2).ennreal_ofReal
  calc _ ≤ ∫⁻ y, ENNReal.ofReal (2 * C' ^ 2) * (ENNReal.ofReal ((firstW L R K₂ ε t y - agedFan (-xL) (-xm) t y) ^ 2) +
          ENNReal.ofReal ((thirdW L R K₂ ε t y - agedFan xm xR t y) ^ 2)) := by
        refine lintegral_mono fun y => ?_
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h5 := hst L R hLR hL hR hMid K₂ ((le_max_right _ _).trans hK₂) ε hε t ht y
        have h6 : 0 ≤ stateDist ((smoothWave L R K₂ ε).state t y) (agedMass L R t y) := by unfold stateDist; positivity
        have h7 := pow_le_pow_left₀ h6 h5 2
        refine h7.trans ?_
        rw [mul_pow, ← sq_abs (firstW L R K₂ ε t y - _), ← sq_abs (thirdW L R K₂ ε t y - _)]
        set u := |firstW L R K₂ ε t y - agedFan (-xL) (-xm) t y|
        set v := |thirdW L R K₂ ε t y - agedFan xm xR t y|
        have h8 : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
        calc C' ^ 2 * (u + v) ^ 2 ≤ C' ^ 2 * (2 * (u ^ 2 + v ^ 2)) := by gcongr
          _ = _ := by ring
    _ ≤ ENNReal.ofReal (2 * C' ^ 2) * (ENNReal.ofReal (M₁ / ε) + ENNReal.ofReal (M₃ / ε)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmeas]
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

end GasFollowsEuler
