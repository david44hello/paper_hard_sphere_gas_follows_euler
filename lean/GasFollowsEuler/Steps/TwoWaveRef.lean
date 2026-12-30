-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoRef

public import GasFollowsEuler.Steps.WaveRef

public import GasFollowsEuler.Steps.TwoWaveAux

import Mathlib.Tactic

@[expose] public section

/-!
# A smooth wave with a small slope (Section 9.1, Lemma 9.1)

One smooth solution of `∂_t w + w ∂_y w = 0` for each family, with a small number `ε` that does not depend on the initial time.
The two waves have some distance already at the time zero, and a weak wave is wide.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Definitions -/

/-- (9.1): `w(0, y) = (w₋ + w₊) / 2 + (β / π) arctan(ε β y + K)` with `β = w₊ - w₋`. For the first family `K = K₂`, for the third one
`K = -K₂`. For `β = 0` it is constant. -/
noncomputable def waveDatum (wm wp ε K y : ℝ) : ℝ :=
  (wm + wp) / 2 + (wp - wm) / Real.pi * Real.arctan (ε * (wp - wm) * y + K)

/-- The solution of `∂_t w + w ∂_y w = 0` with the datum `d`: it is constant along `y = z + t d(z)`. -/
noncomputable def burgersFlow (d : ℝ → ℝ) (t y : ℝ) : ℝ := d (Function.invFun (fun z => z + t * d z) y)

/-- The factor `k` in `ρ = k c³` on the isentrope of `L`. In the mass coordinate the speed of sound is `ρ c = k c⁴`. -/
noncomputable def massK (L : State) : ℝ := L.ρ / L.sound ^ 3

/-- `w` for the wave of the first family. Its values are between `-k c_L⁴` and `-k c_m⁴`. -/
noncomputable def firstW (L R : State) (K₂ ε : ℝ) : ℝ → ℝ → ℝ :=
  burgersFlow (waveDatum (-(massK L * L.sound ^ 4)) (-(massK L * midSound L R ^ 4)) ε K₂)

/-- `w` for the wave of the third family. Its values are between `k c_m⁴` and `k c_R⁴`. -/
noncomputable def thirdW (L R : State) (K₂ ε : ℝ) : ℝ → ℝ → ℝ :=
  burgersFlow (waveDatum (massK L * midSound L R ^ 4) (massK L * R.sound ^ 4) ε (-K₂))

/-- **The smooth wave of Section 9.1**, the sum (6.2) of the two waves. The functions `fT`, `fS`, `fH` give the specific volume and the
speed of sound as functions of the speed of sound in the mass coordinate, and the temperature as a function of the specific
volume. -/
noncomputable def smoothWave (L R : State) (K₂ ε : ℝ) : Ref where
  τ := WaveAux.tb (massK L) (massK L * midSound L R ^ 4) (firstW L R K₂ ε) (thirdW L R K₂ ε)
  u := WaveAux.ub (massK L) (L.u + 3 * L.sound - 3 * midSound L R) (firstW L R K₂ ε) (thirdW L R K₂ ε)
  θ := WaveAux.hbar (massK L) (massK L * midSound L R ^ 4) (firstW L R K₂ ε) (thirdW L R K₂ ε)

/-! ### One wave -/

/-- All that is used of one smooth wave `w` with the strength `β = w₊ - w₋ ≤ B₀`, with the slopes `p = ∂_y w` and `q = ∂_y² w`, for the
times `t > -δ`. The constant `C` depends only on `B₀`. -/
structure SlowWave (C ε δ wm wp : ℝ) (w p q : ℝ → ℝ → ℝ) : Prop where
  smooth : ∀ t > -δ, ∀ y, ContDiffAt ℝ 2 (Function.uncurry w) (t, y)
  d2 : WaveAux.D2 (-δ) w (fun t y => -(w t y * p t y)) p (fun t y => 2 * w t y * p t y ^ 2 + w t y ^ 2 * q t y)
    (fun t y => -(p t y ^ 2 + w t y * q t y)) q
  lo : ∀ t > -δ, ∀ y, wm ≤ w t y
  hi : ∀ t > -δ, ∀ y, w t y ≤ wp
  p0 : ∀ t ≥ 0, ∀ y, 0 ≤ p t y
  p1 : ∀ t ≥ 0, ∀ y, p t y ≤ C * slopeA ε t
  qp : ∀ t ≥ 0, ∀ y, |q t y| ≤ C * ε * p t y
  qp' : ∀ t ≥ 0, ∀ y, |q t y| ≤ C * slopeA ε t ^ (3 / 2 : ℝ)
  ip : ∀ t ≥ 0, (∫⁻ y, ENNReal.ofReal (p t y)) ≤ ENNReal.ofReal C
  iq : ∀ t ≥ 0, (∫⁻ y, ENNReal.ofReal |q t y|) ≤ ENNReal.ofReal (C * slopeA ε t)

theorem waveDatum_const (w ε K : ℝ) : waveDatum w w ε K = fun _ => w := by
  funext y; unfold waveDatum; simp

private lemma flow_const (w t y : ℝ) : burgersFlow (fun _ => w) t y = w := rfl

theorem waveDatum_data {wm wp ε : ℝ} (h : wm < wp) (hε : 0 < ε) (K : ℝ) :
    Slow.SlowData (waveDatum wm wp ε K) wm wp (ε * (wp - wm)) ((wp - wm) / Real.pi * (ε * (wp - wm))) K := by
  have hβ : 0 < wp - wm := sub_pos.2 h
  have hb : 0 ≤ (wp - wm) / Real.pi := div_nonneg hβ.le Real.pi_pos.le
  have hs : ∀ x, HasDerivAt (waveDatum wm wp ε K)
      ((wp - wm) / Real.pi * (ε * (wp - wm)) / (1 + (ε * (wp - wm) * x + K) ^ 2)) x := by
    intro x
    have hx : HasDerivAt (fun y : ℝ => ε * (wp - wm) * y + K) (ε * (wp - wm)) x := by
      simpa using ((hasDerivAt_id' x).const_mul (ε * (wp - wm))).add_const K
    have hd := (((Real.hasDerivAt_arctan (ε * (wp - wm) * x + K)).comp x hx).const_mul
      ((wp - wm) / Real.pi)).const_add ((wm + wp) / 2)
    unfold waveDatum
    convert hd using 1 <;> first | rfl | ring
  refine ⟨mul_nonneg hb (by positivity), by positivity, ?_, ?_, hs⟩
  · refine Slow.burgers_contDiff_three.mpr ⟨fun x => (hs x).differentiableAt, ?_⟩
    rw [show deriv (waveDatum wm wp ε K) = _ from funext fun x => (hs x).deriv]
    have hc : ContDiff ℝ 2 (fun x : ℝ => 1 + (ε * (wp - wm) * x + K) ^ 2) := by fun_prop
    exact contDiff_const.div hc (fun x => by positivity)
  · intro x
    have hp : (wp - wm) / Real.pi * (Real.pi / 2) = (wp - wm) / 2 := by field_simp [Real.pi_ne_zero]
    have hl := mul_le_mul_of_nonneg_left (Real.neg_pi_div_two_lt_arctan (ε * (wp - wm) * x + K)).le hb
    have hu := mul_le_mul_of_nonneg_left (Real.arctan_lt_pi_div_two (ε * (wp - wm) * x + K)).le hb
    unfold waveDatum
    constructor <;> linarith

private lemma flow_eq (d : ℝ → ℝ) : burgersFlow d = Slow.burgersSol d := rfl

/-- The derivatives of a solution of Burgers' equation, also at the time zero. -/
private lemma flow_D2 {w : ℝ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hw : ∀ t > -δ, ∀ y, ContDiffAt ℝ 3 (Function.uncurry w) (t, y))
    (heq : ∀ t > -δ, ∀ y, deriv (fun s => w s y) t + w t y * deriv (w t) y = 0) :
    WaveAux.D2 (-(δ / 2)) w (fun t y => -(w t y * deriv (w t) y)) (fun t y => deriv (w t) y)
      (fun t y => 2 * w t y * deriv (w t) y ^ 2 + w t y ^ 2 * deriv (deriv (w t)) y)
      (fun t y => -(deriv (w t) y ^ 2 + w t y * deriv (deriv (w t)) y)) (fun t y => deriv (deriv (w t)) y) := by
  have h2 : 0 < δ / 2 := by linarith
  have H := (WaveAux.burgers_D2 (w := fun t => w (t - δ / 2)) h2 (by
    rintro ⟨t, y⟩ ⟨ht, -⟩
    have ht' : t - δ / 2 > -δ := by have : t > -(δ / 2) := ht; linarith
    exact (ContDiffAt.comp (g := Function.uncurry w) (f := fun q : ℝ × ℝ => ((q.1 - δ / 2, q.2) : ℝ × ℝ)) (t, y)
      (hw _ ht' y) (by fun_prop)).contDiffWithinAt) (by
    intro t ht y
    have ht' : t - δ / 2 > -δ := by linarith
    have := heq _ ht' y
    rwa [show deriv (fun s => w (s - δ / 2) y) t = deriv (fun s => w s y) (t - δ / 2) from
      deriv_comp_sub_const (fun s => w s y) (δ / 2) t])).1
  have key : ∀ {k k' : ℝ → ℝ → ℝ}, (∀ t > 0, ∀ y, HasDerivAt (fun s => k (s - δ / 2) y) (k' (t - δ / 2) y) t) →
      ∀ t > -(δ / 2), ∀ y, HasDerivAt (fun s => k s y) (k' t y) t := by
    intro k k' h t ht y
    have h3 := h (t + δ / 2) (by linarith) y
    rw [add_sub_cancel_right] at h3
    have h4 := h3.comp_add_const t (δ / 2)
    simpa using h4
  have key' : ∀ {k k' : ℝ → ℝ → ℝ}, (∀ t > 0, ∀ y, HasDerivAt (k (t - δ / 2)) (k' (t - δ / 2) y) y) →
      ∀ t > -(δ / 2), ∀ y, HasDerivAt (k t) (k' t y) y := by
    intro k k' h t ht y
    have h3 := h (t + δ / 2) (by linarith) y
    rwa [add_sub_cancel_right] at h3
  exact ⟨key (k := w) (k' := fun t y => -(w t y * deriv (w t) y)) H.ht,
    key' (k := w) (k' := fun t y => deriv (w t) y) H.hy,
    key (k := fun t y => -(w t y * deriv (w t) y))
      (k' := fun t y => 2 * w t y * deriv (w t) y ^ 2 + w t y ^ 2 * deriv (deriv (w t)) y) H.htt,
    key (k := fun t y => deriv (w t) y) (k' := fun t y => -(deriv (w t) y ^ 2 + w t y * deriv (deriv (w t)) y)) H.hty,
    key' (k := fun t y => deriv (w t) y) (k' := fun t y => deriv (deriv (w t)) y) H.hyy⟩

/-- `a / (1 + t a) ≤ M A(t)` for `a ≤ M ε`. -/
private lemma decay_le {a M ε t : ℝ} (ha : 0 ≤ a) (hM : 1 ≤ M) (hε : 0 < ε) (haM : a ≤ M * ε) (ht : 0 ≤ t) :
    a / (1 + t * a) ≤ M * slopeA ε t := by
  have h1 : 0 < 1 + t * a := by positivity
  have h2 : (0 : ℝ) < max 1 (ε * t) := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold slopeA
  rw [← mul_div_assoc, div_le_div_iff₀ h1 h2, mul_max_of_nonneg _ _ ha]
  have h3 : 0 ≤ M * ε * (t * a) := by positivity
  refine max_le (by nlinarith) ?_
  have h4 : ε * (t * a) ≤ M * (ε * (t * a)) := le_mul_of_one_le_left (by positivity) hM
  have h5 : 0 ≤ M * ε := by positivity
  nlinarith

private lemma curvature_sq {e a u D ε : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hD : 0 < D) (hu : 1 + u ^ 2 ≤ D)
    (he : e ^ 2 = Real.pi * ε * a) :
    (-(2 * e * u * a * (1 + u ^ 2)) / D ^ 3) ^ 2 ≤ 16 * ε * (a / D) ^ 3 := by
  have h1 : u ^ 2 ≤ D := by linarith
  have h2 : 0 ≤ 1 + u ^ 2 := by positivity
  have e1 : (-(2 * e * u * a * (1 + u ^ 2)) / D ^ 3) ^ 2 = 4 * (e ^ 2 * a ^ 2) * (u ^ 2 * (1 + u ^ 2) ^ 2) / D ^ 6 := by
    field_simp; ring
  have e2 : 16 * ε * (a / D) ^ 3 = 16 * ε * a ^ 3 * D ^ 3 / D ^ 6 := by field_simp
  rw [e1, e2, he]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h3 : u ^ 2 * (1 + u ^ 2) ^ 2 ≤ D * D ^ 2 := by gcongr
  have h4 := Real.pi_le_four
  have h5 : 0 ≤ ε * a ^ 3 := by positivity
  calc 4 * (Real.pi * ε * a * a ^ 2) * (u ^ 2 * (1 + u ^ 2) ^ 2) ≤ 4 * (Real.pi * ε * a * a ^ 2) * (D * D ^ 2) := by
        have := Real.pi_pos
        gcongr
    _ = 4 * Real.pi * (ε * a ^ 3) * D ^ 3 := by ring
    _ ≤ 4 * 4 * (ε * a ^ 3) * D ^ 3 := by gcongr
    _ = _ := by ring

/-- The bounds (9.5) for one wave, with a constant that depends only on an upper bound of its strength, but not on `K`. -/
theorem slow_wave {B₀ : ℝ} (hB₀ : 0 < B₀) :
    ∃ C ≥ (1 : ℝ), ∀ wm wp ε K : ℝ, wm ≤ wp → wp - wm ≤ B₀ → ε ∈ Ioc (0 : ℝ) 1 → ∃ δ > (0 : ℝ), ∃ p q : ℝ → ℝ → ℝ,
      SlowWave C ε δ wm wp (burgersFlow (waveDatum wm wp ε K)) p q := by
  set M := (1 + B₀) ^ 2 with hM
  have hB1 : 1 ≤ 1 + B₀ := by linarith
  have hM1 : 1 ≤ M := one_le_pow₀ hB1
  have hBM : 1 + B₀ ≤ M := le_self_pow₀ hB1 (by norm_num)
  have hM2 : M ≤ 4 * M ^ 2 := by nlinarith
  refine ⟨4 * M ^ 2, by nlinarith, ?_⟩
  intro wm wp ε K hw hB hε
  have hε0 := hε.1
  rcases hw.eq_or_lt with rfl | hlt
  · refine ⟨1, one_pos, fun _ _ => 0, fun _ _ => 0, ?_⟩
    rw [waveDatum_const]
    have hA := fun t => (slopeA_pos hε0 t).le
    exact
      { smooth := fun t _ y => contDiffAt_const (c := wm)
        d2 := ⟨fun t _ y => by simpa [flow_const] using hasDerivAt_const t wm,
          fun t _ y => hasDerivAt_const y wm, fun t _ y => by simpa using hasDerivAt_const t (0 : ℝ),
          fun t _ y => by simpa using hasDerivAt_const t (0 : ℝ), fun t _ y => by simpa using hasDerivAt_const y (0 : ℝ)⟩
        lo := fun t _ y => le_rfl
        hi := fun t _ y => le_rfl
        p0 := fun t _ y => le_rfl
        p1 := fun t _ y => by have := hA t; positivity
        qp := fun t _ y => by simp
        qp' := fun t _ y => by have := hA t; rw [abs_zero]; positivity
        ip := fun t _ => by simp
        iq := fun t _ => by simp }
  · have h := waveDatum_data hlt hε0 K
    set d := waveDatum wm wp ε K with hd
    set e := ε * (wp - wm) with he
    set a := (wp - wm) / Real.pi * e with ha
    obtain ⟨δ, hδ, htime⟩ := Slow.burgers_extension h.ha
    have hβ0 : 0 < wp - wm := sub_pos.2 hlt
    have hβ : wp - wm ≤ 1 + B₀ := by linarith
    have hpi := Real.pi_pos
    have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
    have he2 : e ^ 2 = Real.pi * ε * a := by rw [ha, he]; field_simp
    have haM : a ≤ M * ε := by
      rw [ha, he, hM]
      have h1 : (wp - wm) / Real.pi ≤ wp - wm := div_le_self hβ0.le hpi1
      calc (wp - wm) / Real.pi * (ε * (wp - wm)) ≤ (1 + B₀) * (ε * (1 + B₀)) := by
            gcongr; exact h1.trans hβ
        _ = _ := by ring
    have hpos : ∀ t ≥ 0, 0 < 1 + t * a := fun t ht => Slow.burgers_time_pos h.ha ht
    have hp1 : ∀ t ≥ 0, ∀ y, deriv (Slow.burgersSol d t) y ≤ M * slopeA ε t := fun t ht y =>
      (Slow.burgers_slope_bounds h ht y).2.trans (decay_le h.ha hM1 hε0 haM ht)
    refine ⟨δ / 2, by linarith, fun t y => deriv (Slow.burgersSol d t) y, fun t y => deriv (deriv (Slow.burgersSol d t)) y, ?_⟩
    rw [flow_eq]
    have hlt' : ∀ t > -(δ / 2), t > -δ := fun t ht => by linarith
    exact
      { smooth := fun t ht y => (Slow.burgers_sol_smooth h (htime t (hlt' t ht)) y).of_le (by norm_num)
        d2 := flow_D2 hδ (fun t ht y => Slow.burgers_sol_smooth h (htime t ht) y) fun t ht y => Slow.burgers_pde h (htime t ht) y
        lo := fun t _ y => (h.bounds _).1
        hi := fun t _ y => (h.bounds _).2
        p0 := fun t ht y => (Slow.burgers_slope_bounds h ht y).1
        p1 := fun t ht y => (hp1 t ht y).trans (mul_le_mul_of_nonneg_right hM2 (slopeA_pos hε0 t).le)
        qp := fun t ht y => by
          refine (Slow.burgers_curvature_bounds h ht y).1.trans ?_
          have h0 := (Slow.burgers_slope_bounds h ht y).1
          refine mul_le_mul_of_nonneg_right ?_ h0
          rw [he, mul_comm]
          exact mul_le_mul_of_nonneg_right ((hβ.trans hBM).trans hM2) hε0.le
        qp' := fun t ht y => by
          have hD := Slow.burgers_den_pos (hpos t ht) (e * Slow.burgersFoot d t y + K)
          have h1 : (deriv (deriv (Slow.burgersSol d t)) y) ^ 2 ≤ 16 * ε * deriv (Slow.burgersSol d t) y ^ 3 := by
            rw [(Slow.burgers_sol_yy h (hpos t ht) y).deriv, (Slow.burgers_sol_y h (hpos t ht) y).deriv]
            refine curvature_sq h.ha hε0.le hD ?_ he2
            have : 0 ≤ t * a := mul_nonneg ht h.ha
            linarith
          have hA := slopeA_pos hε0 t
          have h2 : deriv (Slow.burgersSol d t) y ^ 3 ≤ (M * slopeA ε t) ^ 3 :=
            pow_le_pow_left₀ (Slow.burgers_slope_bounds h ht y).1 (hp1 t ht y) 3
          have h3 : (slopeA ε t ^ (3 / 2 : ℝ)) ^ 2 = slopeA ε t ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le, ← Real.rpow_natCast]; norm_num
          refine abs_le_of_sq_le_sq ?_ (by positivity)
          rw [mul_pow, h3]
          calc _ ≤ 16 * ε * (M * slopeA ε t) ^ 3 := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
            _ = 16 * (ε * M ^ 3) * slopeA ε t ^ 3 := by ring
            _ ≤ 16 * (1 * M ^ 4) * slopeA ε t ^ 3 := by
                have : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
                have := hε.2
                gcongr
            _ = _ := by ring
        ip := fun t ht => (Slow.burgers_slope_mass h ht).trans
          (ENNReal.ofReal_le_ofReal ((hβ.trans hBM).trans hM2))
        iq := fun t ht => (Slow.burgers_curvature_mass h ht).trans (ENNReal.ofReal_le_ofReal (by
          have h1 := decay_le h.ha hM1 hε0 haM ht
          have h2 := slopeA_pos hε0 t
          have h3 : 2 * M ≤ 4 * M ^ 2 := by nlinarith
          nlinarith)) }

private lemma apart_alg {c₁ X y' e K₂ : ℝ} (hc : c₁ ≤ 1) (hc0 : 0 < c₁) (he : 0 ≤ e) (hK : 0 ≤ K₂) (hX : 0 ≤ X) (hy : c₁ * X ≤ y') :
    c₁ * (K₂ + e * X) ≤ K₂ + e * y' := by
  have h1 : e * (c₁ * X) ≤ e * y' := mul_le_mul_of_nonneg_left hy he
  have h2 : c₁ * K₂ ≤ K₂ := mul_le_of_le_one_left hK hc
  nlinarith

private lemma arctan_far {ξ Y : ℝ} (hY : 0 < Y) (h : Y ≤ ξ) : Real.pi / 2 - Real.arctan ξ ≤ 1 / Y := by
  have hξ : 0 < ξ := hY.trans_le h
  rw [← Real.arctan_inv_of_pos hξ, ← one_div]
  exact (Real.arctan_le_self (by positivity)).trans (one_div_le_one_div_of_le hY h)

private lemma slope_far {b a u Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hY : 0 < Y) (h : Y ^ 2 ≤ u ^ 2) : a / (1 + u ^ 2 + b) ≤ a / Y ^ 2 := by
  have : 0 < Y ^ 2 := by positivity
  exact div_le_div_of_nonneg_left ha this (by linarith)

/-- (9.6) for the wave of the third family: on the side `y ≤ 0` it is almost equal to the state in the middle, and its slope is
small there. Here `β = w₊ - w₋` and `w₋ ≥ c₀`. -/
theorem third_apart {c₀ B₀ : ℝ} (hc₀ : 0 < c₀) (hB₀ : 0 < B₀) :
    ∃ C ≥ (1 : ℝ), ∀ wm wp ε K₂ : ℝ, c₀ ≤ wm → wm ≤ wp → wp - wm ≤ B₀ → ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ K₂ → ∀ t ≥ 0, ∀ y ≤ 0,
      burgersFlow (waveDatum wm wp ε (-K₂)) t y - wm ≤ C * (wp - wm) / (K₂ + ε * (wp - wm) * (|y| + t)) ∧
      deriv (burgersFlow (waveDatum wm wp ε (-K₂)) t) y ≤
        C * ε * (wp - wm) ^ 2 / (K₂ + ε * (wp - wm) * (|y| + t)) ^ 2 := by
  set c₁ := min 1 c₀ with hc₁
  have hc1 : c₁ ≤ 1 := min_le_left _ _
  have hc10 : 0 < c₁ := lt_min one_pos hc₀
  have hcc : c₁ ≤ c₀ := min_le_right _ _
  have hCC : 1 ≤ 1 / c₁ ^ 2 := by rw [one_le_div (by positivity)]; exact pow_le_one₀ hc10.le hc1
  have hC1 : 1 / c₁ ≤ 1 / c₁ ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_of_le_one hc10.le hc1 (by norm_num))
  refine ⟨1 / c₁ ^ 2, hCC, ?_⟩
  intro wm wp ε K₂ hw0 hw hB hε hK t ht y hy
  rcases hw.eq_or_lt with rfl | hlt
  · rw [waveDatum_const]
    have : deriv (burgersFlow (fun _ => wm) t) y = 0 := by
      have e : burgersFlow (fun _ => wm) t = fun _ => wm := funext fun y => flow_const wm t y
      rw [e]; simp
    rw [this, flow_const]
    simp
  have hβ0 : 0 < wp - wm := sub_pos.2 hlt
  have hε0 := hε.1
  have h := waveDatum_data hlt hε0 (-K₂)
  set d := waveDatum wm wp ε (-K₂) with hd
  set e := ε * (wp - wm) with he
  have he0 : 0 < e := by positivity
  rw [flow_eq]
  set z := Slow.burgersFoot d t y with hz
  have hfoot : z + t * d z = y := Slow.burgers_shift_foot h t y
  have hbd := h.bounds z
  have hX : 0 ≤ |y| + t := by positivity
  have hzle : z ≤ y - c₀ * t := by nlinarith [mul_le_mul_of_nonneg_left (hw0.trans hbd.1) ht]
  have hzz : c₁ * (|y| + t) ≤ -z := by
    rw [abs_of_nonpos hy]
    nlinarith [mul_le_mul_of_nonneg_right hcc ht, mul_le_of_le_one_left (by linarith : 0 ≤ -y) hc1]
  have hY : 0 < c₁ * (K₂ + e * (|y| + t)) := by positivity
  have hpi := Real.pi_pos
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hfar := apart_alg hc1 hc10 he0.le (by linarith : 0 ≤ K₂) hX hzz
  have hK0 : 0 < K₂ + e * (|y| + t) := by positivity
  have hdiv : (wp - wm) / Real.pi ≤ wp - wm := div_le_self hβ0.le hpi1
  constructor
  · change d z - wm ≤ _
    have e1 : d z - wm = (wp - wm) / Real.pi * (Real.pi / 2 - Real.arctan (-(e * z + -K₂))) := by
      rw [Real.arctan_neg]
      change (wm + wp) / 2 + (wp - wm) / Real.pi * Real.arctan (e * z + -K₂) - wm = _
      generalize Real.arctan (e * z + -K₂) = X
      field_simp; ring
    rw [e1]
    calc (wp - wm) / Real.pi * (Real.pi / 2 - Real.arctan (-(e * z + -K₂))) ≤
        (wp - wm) * (1 / (c₁ * (K₂ + e * (|y| + t)))) := by
          refine mul_le_mul hdiv (arctan_far hY (by linarith)) ?_ hβ0.le
          linarith [Real.arctan_lt_pi_div_two (-(e * z + -K₂))]
      _ = 1 / c₁ * ((wp - wm) / (K₂ + e * (|y| + t))) := by field_simp
      _ ≤ 1 / c₁ ^ 2 * ((wp - wm) / (K₂ + e * (|y| + t))) := by gcongr
      _ = _ := by ring
  · rw [(Slow.burgers_sol_y h (Slow.burgers_time_pos h.ha ht) y).deriv]
    refine (slope_far h.ha (mul_nonneg ht h.ha) hY (by rw [← neg_sq (e * z + -K₂)]; exact pow_le_pow_left₀ hY.le (by linarith) 2)).trans ?_
    calc (wp - wm) / Real.pi * e / (c₁ * (K₂ + e * (|y| + t))) ^ 2 ≤
        (wp - wm) * e / (c₁ * (K₂ + e * (|y| + t))) ^ 2 := by gcongr
      _ = _ := by rw [he]; field_simp

/-- (9.6) for the wave of the first family on the side `y ≥ 0`, where `w₊ ≤ -c₀`. -/
theorem first_apart {c₀ B₀ : ℝ} (hc₀ : 0 < c₀) (hB₀ : 0 < B₀) :
    ∃ C ≥ (1 : ℝ), ∀ wm wp ε K₂ : ℝ, wp ≤ -c₀ → wm ≤ wp → wp - wm ≤ B₀ → ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ K₂ → ∀ t ≥ 0, ∀ y ≥ 0,
      wp - burgersFlow (waveDatum wm wp ε K₂) t y ≤ C * (wp - wm) / (K₂ + ε * (wp - wm) * (|y| + t)) ∧
      deriv (burgersFlow (waveDatum wm wp ε K₂) t) y ≤
        C * ε * (wp - wm) ^ 2 / (K₂ + ε * (wp - wm) * (|y| + t)) ^ 2 := by
  set c₁ := min 1 c₀ with hc₁
  have hc1 : c₁ ≤ 1 := min_le_left _ _
  have hc10 : 0 < c₁ := lt_min one_pos hc₀
  have hcc : c₁ ≤ c₀ := min_le_right _ _
  have hCC : 1 ≤ 1 / c₁ ^ 2 := by rw [one_le_div (by positivity)]; exact pow_le_one₀ hc10.le hc1
  have hC1 : 1 / c₁ ≤ 1 / c₁ ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_of_le_one hc10.le hc1 (by norm_num))
  refine ⟨1 / c₁ ^ 2, hCC, ?_⟩
  intro wm wp ε K₂ hw0 hw hB hε hK t ht y hy
  rcases hw.eq_or_lt with rfl | hlt
  · rw [waveDatum_const]
    have : deriv (burgersFlow (fun _ => wm) t) y = 0 := by
      have e : burgersFlow (fun _ => wm) t = fun _ => wm := funext fun y => flow_const wm t y
      rw [e]; simp
    rw [this, flow_const]
    simp
  have hβ0 : 0 < wp - wm := sub_pos.2 hlt
  have hε0 := hε.1
  have h := waveDatum_data hlt hε0 K₂
  set d := waveDatum wm wp ε K₂ with hd
  set e := ε * (wp - wm) with he
  have he0 : 0 < e := by positivity
  rw [flow_eq]
  set z := Slow.burgersFoot d t y with hz
  have hfoot : z + t * d z = y := Slow.burgers_shift_foot h t y
  have hbd := h.bounds z
  have hX : 0 ≤ |y| + t := by positivity
  have hzle : y + c₀ * t ≤ z := by nlinarith [mul_le_mul_of_nonneg_left (hbd.2.trans hw0) ht]
  have hzz : c₁ * (|y| + t) ≤ z := by
    have hy0 : 0 ≤ y := hy
    rw [abs_of_nonneg hy0]
    nlinarith [mul_le_mul_of_nonneg_right hcc ht, mul_le_of_le_one_left hy0 hc1]
  have hY : 0 < c₁ * (K₂ + e * (|y| + t)) := by positivity
  have hpi := Real.pi_pos
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hfar := apart_alg hc1 hc10 he0.le (by linarith : 0 ≤ K₂) hX hzz
  have hK0 : 0 < K₂ + e * (|y| + t) := by positivity
  have hdiv : (wp - wm) / Real.pi ≤ wp - wm := div_le_self hβ0.le hpi1
  constructor
  · change wp - d z ≤ _
    have e1 : wp - d z = (wp - wm) / Real.pi * (Real.pi / 2 - Real.arctan (e * z + K₂)) := by
      change wp - ((wm + wp) / 2 + (wp - wm) / Real.pi * Real.arctan (e * z + K₂)) = _
      generalize Real.arctan (e * z + K₂) = X
      field_simp; ring
    rw [e1]
    calc (wp - wm) / Real.pi * (Real.pi / 2 - Real.arctan (e * z + K₂)) ≤
        (wp - wm) * (1 / (c₁ * (K₂ + e * (|y| + t)))) := by
          refine mul_le_mul hdiv (arctan_far hY (by linarith)) ?_ hβ0.le
          linarith [Real.arctan_lt_pi_div_two (e * z + K₂)]
      _ = 1 / c₁ * ((wp - wm) / (K₂ + e * (|y| + t))) := by field_simp
      _ ≤ 1 / c₁ ^ 2 * ((wp - wm) / (K₂ + e * (|y| + t))) := by gcongr
      _ = _ := by ring
  · rw [(Slow.burgers_sol_y h (Slow.burgers_time_pos h.ha ht) y).deriv]
    refine (slope_far h.ha (mul_nonneg ht h.ha) hY (pow_le_pow_left₀ hY.le (by linarith) 2)).trans ?_
    calc (wp - wm) / Real.pi * e / (c₁ * (K₂ + e * (|y| + t))) ^ 2 ≤
        (wp - wm) * e / (c₁ * (K₂ + e * (|y| + t))) ^ 2 := by gcongr
      _ = _ := by rw [he]; field_simp

/-! ### The sum of the two waves -/

namespace SlowPair

open WaveAux

theorem SlowWave.mono {C ε δ δ' wm wp : ℝ} {w p q : ℝ → ℝ → ℝ} (h : SlowWave C ε δ wm wp w p q) (hδ : δ' ≤ δ) :
    SlowWave C ε δ' wm wp w p q :=
  { h with
    smooth := fun t ht => h.smooth t (by linarith)
    d2 := h.d2.mono (by linarith)
    lo := fun t ht => h.lo t (by linarith)
    hi := fun t ht => h.hi t (by linarith) }

theorem comp_D2 {C ε δ wm wp : ℝ} {w p q : ℝ → ℝ → ℝ} (h : SlowWave C ε δ wm wp w p q) {g g' g'' : ℝ → ℝ}
    {b N : ℝ} (hw : ∀ t > -δ, ∀ y, |w t y| ≤ b) (hg : ∀ t > -δ, ∀ y, HasDerivAt g (g' (w t y)) (w t y))
    (hg' : ∀ t > -δ, ∀ y, HasDerivAt g' (g'' (w t y)) (w t y)) (h1 : ∀ t > -δ, ∀ y, |g' (w t y)| ≤ N)
    (h2 : ∀ t > -δ, ∀ y, |g'' (w t y)| ≤ N) :
    ∃ ftt fty fyy : ℝ → ℝ → ℝ, D2 (-δ) (fun t y => g (w t y)) (fun t y => g' (w t y) * -(w t y * p t y))
      (fun t y => g' (w t y) * p t y) ftt fty fyy ∧
      ∀ t > -δ, ∀ y, |ftt t y| + |fty t y| + |fyy t y| ≤ 3 * N * (1 + b) ^ 2 * (p t y ^ 2 + |q t y|) :=
  ⟨_, _, _, h.d2.comp hg hg', fun t ht y => second_alg (h1 t ht y) (h2 t ht y) (hw t ht y)⟩

/-- The data of the two waves. Here `Ca` is the constant in (9.6). -/
structure SPar (C Ca ε δ K₂ a b a' b' N k xL xm xR : ℝ) (w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ) : Prop where
  hδ : 0 < δ
  hε : ε ∈ Ioc (0 : ℝ) 1
  hC : 1 ≤ C
  hCa : 1 ≤ Ca
  hK : 1 ≤ K₂
  ha : 0 < a
  ha1 : a ≤ 1
  hb : 1 ≤ b
  ha' : 0 < a'
  hb' : 1 ≤ b'
  hN : 1 ≤ N
  hk : k ∈ Icc a b
  hL : xL ≤ b
  hR : xR ≤ b
  hm : a ≤ xm
  mL : xm ≤ xL
  mR : xm ≤ xR
  fb : FB a b a' b' N k
  W1 : SlowWave C ε δ (-xL) (-xm) w₁ p₁ q₁
  W3 : SlowWave C ε δ xm xR w₃ p₃ q₃
  box : ∀ t > -δ, ∀ y, tb k xm w₁ w₃ t y ∈ Icc a' b'
  far3 : ∀ t ≥ 0, ∀ y ≤ 0, w₃ t y - xm ≤ Ca * ((xR - xm) / (K₂ + ε * (xR - xm) * t)) ∧
    p₃ t y ≤ Ca * ε * ((xR - xm) / (K₂ + ε * (xR - xm) * t)) ^ 2
  far1 : ∀ t ≥ 0, ∀ y ≥ 0, -xm - w₁ t y ≤ Ca * ((xL - xm) / (K₂ + ε * (xL - xm) * t)) ∧
    p₁ t y ≤ Ca * ε * ((xL - xm) / (K₂ + ε * (xL - xm) * t)) ^ 2

namespace SPar

variable {C Ca ε δ K₂ a b a' b' N k xL xm xR : ℝ} {w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ}
  (H : SPar C Ca ε δ K₂ a b a' b' N k xL xm xR w₁ p₁ q₁ w₃ p₃ q₃)
include H

theorem tn {t : ℝ} (ht : 0 ≤ t) : t > -δ := by linarith [H.hδ]

theorem m1 {t : ℝ} (ht : t > -δ) (y : ℝ) : -w₁ t y ∈ Icc a b :=
  ⟨by linarith [H.W1.hi t ht y, H.hm], by linarith [H.W1.lo t ht y, H.hL]⟩

theorem m3 {t : ℝ} (ht : t > -δ) (y : ℝ) : w₃ t y ∈ Icc a b :=
  ⟨by linarith [H.W3.lo t ht y, H.hm], by linarith [H.W3.hi t ht y, H.hR]⟩

theorem mm : xm ∈ Icc a b := ⟨H.hm, H.mL.trans H.hL⟩

theorem pos1 {t : ℝ} (ht : t > -δ) (y : ℝ) : 0 < -w₁ t y := lt_of_lt_of_le H.ha (H.m1 ht y).1

theorem pos3 {t : ℝ} (ht : t > -δ) (y : ℝ) : 0 < w₃ t y := lt_of_lt_of_le H.ha (H.m3 ht y).1

theorem abs1 {t : ℝ} (ht : t > -δ) (y : ℝ) : |w₁ t y| ≤ b := by
  rw [← abs_neg, abs_of_pos (H.pos1 ht y)]; exact (H.m1 ht y).2

theorem abs3 {t : ℝ} (ht : t > -δ) (y : ℝ) : |w₃ t y| ≤ b := by
  rw [abs_of_pos (H.pos3 ht y)]; exact (H.m3 ht y).2

theorem T_deriv : ∀ x ∈ Icc a b, HasDerivAt (fT k) (fT1 k x) x := fun _ hx => fT_deriv k (lt_of_lt_of_le H.ha hx.1)

theorem tb_D2 : ∃ ftt fty fyy : ℝ → ℝ → ℝ, D2 (-δ) (tb k xm w₁ w₃) (tbt k w₁ p₁ w₃ p₃) (tby k w₁ p₁ w₃ p₃) ftt fty fyy ∧
    ∀ t > -δ, ∀ y, |ftt t y| + |fty t y| + |fyy t y| ≤
      3 * N * (1 + b) ^ 2 * ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)) := by
  obtain ⟨f1, f2, f3, hf, bf⟩ := comp_D2 H.W1 (g := fun x => fT k (-x)) (g' := fun x => -fT1 k (-x))
    (g'' := fun x => fT2 k (-x)) (b := b) (N := N) (fun t ht y => H.abs1 ht y)
    (fun t ht y => neg_comp (fT_deriv k (H.pos1 ht y)))
    (fun t ht y => by simpa using (neg_comp (fT1_deriv k (H.pos1 ht y))).fun_neg)
    (fun t ht y => by rw [abs_neg]; exact H.fb.T1_hi _ (H.m1 ht y)) (fun t ht y => H.fb.T2_hi _ (H.m1 ht y))
  obtain ⟨g1, g2, g3, hg, bg⟩ := comp_D2 H.W3 (g := fT k) (g' := fT1 k)
    (g'' := fT2 k) (b := b) (N := N) (fun t ht y => H.abs3 ht y)
    (fun t ht y => fT_deriv k (H.pos3 ht y)) (fun t ht y => fT1_deriv k (H.pos3 ht y))
    (fun t ht y => H.fb.T1_hi _ (H.m3 ht y)) (fun t ht y => H.fb.T2_hi _ (H.m3 ht y))
  refine ⟨_, _, _, hf.lin hg 1 1 (-fT k xm), fun t ht y => ?_⟩
  have h1 := bf t ht y
  have h2 := bg t ht y
  simp only [one_mul]
  have a1 := abs_add_le (f1 t y) (g1 t y)
  have a2 := abs_add_le (f2 t y) (g2 t y)
  have a3 := abs_add_le (f3 t y) (g3 t y)
  linarith

theorem ub_D2 (u0 : ℝ) : ∃ ftt fty fyy : ℝ → ℝ → ℝ,
    D2 (-δ) (ub k u0 w₁ w₃) (ubt k w₁ p₁ w₃ p₃) (uby k w₁ p₁ w₃ p₃) ftt fty fyy ∧
    ∀ t > -δ, ∀ y, |ftt t y| + |fty t y| + |fyy t y| ≤
      9 * N * (1 + b) ^ 2 * ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)) := by
  obtain ⟨f1, f2, f3, hf, bf⟩ := comp_D2 H.W1 (g := fun x => fS k (-x)) (g' := fun x => -fS1 k (-x))
    (g'' := fun x => fS2 k (-x)) (b := b) (N := N) (fun t ht y => H.abs1 ht y)
    (fun t ht y => neg_comp (fS_deriv k (H.pos1 ht y)))
    (fun t ht y => by simpa using (neg_comp (fS1_deriv k (H.pos1 ht y))).fun_neg)
    (fun t ht y => by rw [abs_neg]; exact H.fb.S1_hi _ (H.m1 ht y)) (fun t ht y => H.fb.S2_hi _ (H.m1 ht y))
  obtain ⟨g1, g2, g3, hg, bg⟩ := comp_D2 H.W3 (g := fS k) (g' := fS1 k)
    (g'' := fS2 k) (b := b) (N := N) (fun t ht y => H.abs3 ht y)
    (fun t ht y => fS_deriv k (H.pos3 ht y)) (fun t ht y => fS1_deriv k (H.pos3 ht y))
    (fun t ht y => H.fb.S1_hi _ (H.m3 ht y)) (fun t ht y => H.fb.S2_hi _ (H.m3 ht y))
  refine ⟨_, _, _, hf.lin hg (-3) 3 u0, fun t ht y => ?_⟩
  have h1 := bf t ht y
  have h2 := bg t ht y
  have aux : ∀ u v : ℝ, |-3 * u + 3 * v| ≤ 3 * |u| + 3 * |v| := fun u v => by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul]; norm_num
  have a1 := aux (f1 t y) (g1 t y)
  have a2 := aux (f2 t y) (g2 t y)
  have a3 := aux (f3 t y) (g3 t y)
  linarith

theorem tbt_eq {t : ℝ} (ht : t > -δ) (y : ℝ) : tbt k w₁ p₁ w₃ p₃ t y = uby k w₁ p₁ w₃ p₃ t y := by
  have h1 := mul_fT1 k (H.pos1 ht y)
  have h3 := mul_fT1 k (H.pos3 ht y)
  unfold tbt uby
  linear_combination (-p₁ t y) * h1 - p₃ t y * h3

theorem ubt_eq {t : ℝ} (ht : t > -δ) (y : ℝ) : ubt k w₁ p₁ w₃ p₃ t y =
    w₁ t y ^ 2 * (-fT1 k (-w₁ t y) * p₁ t y) + w₃ t y ^ 2 * (fT1 k (w₃ t y) * p₃ t y) := by
  have h1 := mul_fT1 k (H.pos1 ht y)
  have h3 := mul_fT1 k (H.pos3 ht y)
  unfold ubt
  linear_combination (-(w₁ t y * p₁ t y)) * h1 - (w₃ t y * p₃ t y) * h3

theorem b0 : 0 < b := by linarith [H.hb]

theorem N0 : 0 < N := by linarith [H.hN]

theorem tby_abs {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : |tby k w₁ p₁ w₃ p₃ t y| ≤ N * (p₁ t y + p₃ t y) := by
  have h1 := H.fb.T1_hi _ (H.m1 (H.tn ht) y)
  have h3 := H.fb.T1_hi _ (H.m3 (H.tn ht) y)
  have e1 := H.W1.p0 t ht y
  have e3 := H.W3.p0 t ht y
  unfold tby
  rw [one_mul, one_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg e1, abs_of_nonneg e3, mul_add]
  gcongr

theorem uby_hi {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : uby k w₁ p₁ w₃ p₃ t y ≤ 3 * N * (p₁ t y + p₃ t y) := by
  have h1 := (le_abs_self _).trans (H.fb.S1_hi _ (H.m1 (H.tn ht) y))
  have h3 := (le_abs_self _).trans (H.fb.S1_hi _ (H.m3 (H.tn ht) y))
  have e1 := H.W1.p0 t ht y
  have e3 := H.W3.p0 t ht y
  have g1 := mul_le_mul_of_nonneg_right h1 e1
  have g3 := mul_le_mul_of_nonneg_right h3 e3
  unfold uby
  linarith

theorem uby_lo {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : 3 * N⁻¹ * (p₁ t y + p₃ t y) ≤ uby k w₁ p₁ w₃ p₃ t y := by
  have h1 := H.fb.S1_lo _ (H.m1 (H.tn ht) y)
  have h3 := H.fb.S1_lo _ (H.m3 (H.tn ht) y)
  have e1 := H.W1.p0 t ht y
  have e3 := H.W3.p0 t ht y
  have g1 := mul_le_mul_of_nonneg_right h1 e1
  have g3 := mul_le_mul_of_nonneg_right h3 e3
  unfold uby
  linarith

theorem P0 {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : 0 ≤ p₁ t y + p₃ t y := add_nonneg (H.W1.p0 t ht y) (H.W3.p0 t ht y)

theorem uby_nonneg {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : 0 ≤ uby k w₁ p₁ w₃ p₃ t y := by
  refine le_trans ?_ (H.uby_lo ht y)
  have := H.P0 ht y
  have := H.N0
  positivity

theorem P_le_uby {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : p₁ t y + p₃ t y ≤ N * uby k w₁ p₁ w₃ p₃ t y := by
  have h1 := H.uby_lo ht y
  have h0 := H.P0 ht y
  have hN := H.N0
  have h2 := mul_le_mul_of_nonneg_left h1 hN.le
  have h3 : N * (3 * N⁻¹ * (p₁ t y + p₃ t y)) = 3 * (p₁ t y + p₃ t y) := by field_simp
  linarith

theorem tbt_abs {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : |tbt k w₁ p₁ w₃ p₃ t y| ≤ 3 * N * (p₁ t y + p₃ t y) := by
  rw [H.tbt_eq (H.tn ht), abs_of_nonneg (H.uby_nonneg ht y)]; exact H.uby_hi ht y

theorem tbpos {t : ℝ} (ht : t > -δ) (y : ℝ) : 0 < tb k xm w₁ w₃ t y := lt_of_lt_of_le H.ha' (H.box t ht y).1

theorem hb_D2 : ∃ ftt fty fyy : ℝ → ℝ → ℝ, D2 (-δ) (hbar k xm w₁ w₃)
      (fun t y => fH1 k (tb k xm w₁ w₃ t y) * tbt k w₁ p₁ w₃ p₃ t y)
      (fun t y => fH1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y) ftt fty fyy ∧
    ∀ t ≥ 0, ∀ y, |ftt t y| + |fty t y| + |fyy t y| ≤
      57 * N ^ 3 * (1 + b) ^ 2 * ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)) := by
  obtain ⟨f1, f2, f3, hf, bf⟩ := H.tb_D2
  refine ⟨_, _, _, hf.comp (g := fH k) (g' := fH1 k) (g'' := fH2 k)
    (fun t ht y => fH_deriv k (H.tbpos ht y)) (fun t ht y => fH1_deriv k (H.tbpos ht y)), fun t ht y => ?_⟩
  have ht0 : 0 ≤ t := ht
  have htn := H.tn ht0
  have h1 := H.fb.H1_hi _ (H.box t htn y)
  have h2 := H.fb.H2_hi _ (H.box t htn y)
  have h3 := bf t htn y
  have a1 := H.tbt_abs ht0 y
  have a2 : |tby k w₁ p₁ w₃ p₃ t y| ≤ 3 * N * (p₁ t y + p₃ t y) := by
    refine (H.tby_abs ht0 y).trans ?_
    have := mul_nonneg H.N0.le (H.P0 ht0 y)
    linarith
  have hP := H.P0 ht0 y
  have hN := H.N0
  have hN1 := H.hN
  have hb1 := H.hb
  set P := p₁ t y + p₃ t y with hPd
  set c1 := tbt k w₁ p₁ w₃ p₃ t y
  set c2 := tby k w₁ p₁ w₃ p₃ t y
  set θ1 := fH1 k (tb k xm w₁ w₃ t y)
  set θ2 := fH2 k (tb k xm w₁ w₃ t y)
  have aux : ∀ x z r : ℝ, |x| ≤ 3 * N * P → |z| ≤ 3 * N * P →
      |θ2 * x * z + θ1 * r| ≤ N * (3 * N * P) * (3 * N * P) + N * |r| := by
    intro x z r hx hz
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul]; gcongr
    · rw [abs_mul]; gcongr
  have b1 := aux c1 c1 (f1 t y) a1 a1
  have b2 := aux c1 c2 (f2 t y) a1 a2
  have b3 := aux c2 c2 (f3 t y) a2 a2
  set D := (p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|) with hD
  have hD0 : 0 ≤ D := by positivity
  have hPD : P ^ 2 ≤ 2 * D := by
    have := sq_nonneg (p₁ t y - p₃ t y)
    have := abs_nonneg (q₁ t y)
    have := abs_nonneg (q₃ t y)
    rw [hD, hPd]; nlinarith
  have hsum : |θ2 * c1 * c1 + θ1 * f1 t y| + |θ2 * c1 * c2 + θ1 * f2 t y| + |θ2 * c2 * c2 + θ1 * f3 t y| ≤
      27 * N ^ 3 * P ^ 2 + N * (3 * N * (1 + b) ^ 2 * D) := by
    have := mul_le_mul_of_nonneg_left h3 hN.le
    nlinarith
  refine hsum.trans ?_
  have c1' : 27 * N ^ 3 * P ^ 2 ≤ 27 * N ^ 3 * (2 * D) := by gcongr
  have c2' : N ^ 3 * D ≤ N ^ 3 * D * (1 + b) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have c3' : N ^ 2 * (1 + b) ^ 2 * D ≤ N ^ 3 * (1 + b) ^ 2 * D := by
    have : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
    gcongr
  nlinarith

/-- The pressure. -/
theorem pres_deriv {t : ℝ} (ht : t > -δ) (y : ℝ) :
    HasDerivAt (fun y => hbar k xm w₁ w₃ t y / tb k xm w₁ w₃ t y)
      (fP1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y) y := by
  have e : (fun y => hbar k xm w₁ w₃ t y / tb k xm w₁ w₃ t y) = fun y => fP k (tb k xm w₁ w₃ t y) :=
    funext fun z => fH_div k (H.tbpos ht z)
  rw [e]
  obtain ⟨f1, f2, f3, hf, -⟩ := H.tb_D2
  exact (fP_deriv k (H.tbpos ht y)).comp y (hf.hy t ht y)

theorem r0_le {t : ℝ} (ht0 : 0 ≤ t) (y : ℝ) :
    |ubt k w₁ p₁ w₃ p₃ t y + fP1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y| ≤
      N ^ 3 * (p₁ t y * (w₃ t y - xm) + p₃ t y * (-xm - w₁ t y)) := by
  have ht := H.tn ht0
  have hN := H.N0
  have k0 : 0 < k := lt_of_lt_of_le H.ha H.hk.1
  have m1 := H.m1 ht y
  have m3 := H.m3 ht y
  have mm := H.mm
  have x1 := H.pos1 ht y
  have x3 := H.pos3 ht y
  have hP : ∀ x ∈ Icc a' b', HasDerivAt (fP1 k) (fP2 k x) x := fun x hx => fP1_deriv k (lt_of_lt_of_le H.ha' hx.1)
  have hb'0 : 0 < b' := by linarith [H.hb']
  have T1m : fT k (-w₁ t y) ∈ Icc a' b' := ⟨by linarith [H.fb.T_lo _ m1, H.ha'], by linarith [H.fb.T_hi _ m1]⟩
  have T3m : fT k (w₃ t y) ∈ Icc a' b' := ⟨by linarith [H.fb.T_lo _ m3, H.ha'], by linarith [H.fb.T_hi _ m3]⟩
  have l1 := lip_of_deriv hP H.fb.P2_hi (H.box t ht y) T1m
  have l3 := lip_of_deriv hP H.fb.P2_hi (H.box t ht y) T3m
  have d1 : tb k xm w₁ w₃ t y - fT k (-w₁ t y) = fT k (w₃ t y) - fT k xm := by unfold tb; ring
  have d3 : tb k xm w₁ w₃ t y - fT k (w₃ t y) = fT k (-w₁ t y) - fT k xm := by unfold tb; ring
  have g1 := lip_of_deriv H.T_deriv H.fb.T1_hi m1 mm
  have g3 := lip_of_deriv H.T_deriv H.fb.T1_hi m3 mm
  have h3 : 0 ≤ w₃ t y - xm := by linarith [H.W3.lo t ht y]
  have h1 : 0 ≤ -w₁ t y - xm := by linarith [H.W1.hi t ht y]
  rw [abs_of_nonneg h1] at g1
  rw [abs_of_nonneg h3] at g3
  rw [d1] at l1
  rw [d3] at l3
  have l1' : |fP1 k (tb k xm w₁ w₃ t y) - fP1 k (fT k (-w₁ t y))| ≤ N * (N * (w₃ t y - xm)) :=
    l1.trans (mul_le_mul_of_nonneg_left g3 hN.le)
  have l3' : |fP1 k (tb k xm w₁ w₃ t y) - fP1 k (fT k (w₃ t y))| ≤ N * (N * (-w₁ t y - xm)) :=
    l3.trans (mul_le_mul_of_nonneg_left g1 hN.le)
  rw [fP1_fT k0 x1] at l1'
  rw [fP1_fT k0 x3] at l3'
  have e : ubt k w₁ p₁ w₃ p₃ t y + fP1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y =
      (fP1 k (tb k xm w₁ w₃ t y) - -(-w₁ t y) ^ 2) * (-fT1 k (-w₁ t y) * p₁ t y) +
      (fP1 k (tb k xm w₁ w₃ t y) - -w₃ t y ^ 2) * (fT1 k (w₃ t y) * p₃ t y) := by
    rw [H.ubt_eq ht]; unfold tby; ring
  rw [e]
  have e1 := H.W1.p0 t ht0 y
  have e3 := H.W3.p0 t ht0 y
  have t1 := H.fb.T1_hi _ m1
  have t3 := H.fb.T1_hi _ m3
  calc _ ≤ N * (N * (w₃ t y - xm)) * (N * p₁ t y) + N * (N * (-w₁ t y - xm)) * (N * p₃ t y) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg e1]; gcongr
        · rw [abs_mul, abs_mul, abs_of_nonneg e3]; gcongr
    _ = _ := by ring

/-! #### Bounds by `A` -/

theorem p_cont1 {t : ℝ} (ht : 0 ≤ t) : Continuous (p₁ t) :=
  continuous_iff_continuousAt.2 fun y => (H.W1.d2.hyy t (H.tn ht) y).continuousAt

theorem p_cont3 {t : ℝ} (ht : 0 ≤ t) : Continuous (p₃ t) :=
  continuous_iff_continuousAt.2 fun y => (H.W3.d2.hyy t (H.tn ht) y).continuousAt

theorem q_meas1 {t : ℝ} (ht : 0 ≤ t) : Measurable (q₁ t) := by
  rw [show q₁ t = deriv (p₁ t) from funext fun y => (H.W1.d2.hyy t (H.tn ht) y).deriv.symm]; exact measurable_deriv _

theorem Apos (t : ℝ) : 0 < slopeA ε t := slopeA_pos H.hε.1 t

theorem A1 (t : ℝ) : slopeA ε t ≤ 1 := (slopeA_le H.hε.1 t).trans H.hε.2

theorem P_hi {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : p₁ t y + p₃ t y ≤ 2 * C * slopeA ε t := by
  linarith [H.W1.p1 t ht y, H.W3.p1 t ht y]

theorem D_slope {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    (p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|) ≤ 2 * C * ε * (p₁ t y + p₃ t y) := by
  have hC := H.hC
  have aux : ∀ p : ℝ, 0 ≤ p → p ≤ C * slopeA ε t → p ^ 2 ≤ C * ε * p := fun p h0 h1 => by
    have h2 : p ≤ C * ε := h1.trans (by have := slopeA_le H.hε.1 t; gcongr)
    calc p ^ 2 = p * p := sq p
      _ ≤ C * ε * p := by gcongr
  have a1 := aux _ (H.W1.p0 t ht y) (H.W1.p1 t ht y)
  have a3 := aux _ (H.W3.p0 t ht y) (H.W3.p1 t ht y)
  linarith [H.W1.qp t ht y, H.W3.qp t ht y]

theorem D_sup {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    (p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|) ≤ 4 * C ^ 2 * slopeA ε t ^ (3 / 2 : ℝ) := by
  have hC := H.hC
  have hA := H.Apos t
  have hA1 := H.A1 t
  have h32 : slopeA ε t ^ 2 ≤ slopeA ε t ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hA hA1 (by norm_num)
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC (by norm_num)
  have h0 : 0 ≤ slopeA ε t ^ (3 / 2 : ℝ) := by positivity
  have aux : ∀ p : ℝ, 0 ≤ p → p ≤ C * slopeA ε t → p ^ 2 ≤ C ^ 2 * slopeA ε t ^ (3 / 2 : ℝ) := fun p h0 h1 =>
    calc p ^ 2 ≤ (C * slopeA ε t) ^ 2 := by gcongr
      _ = C ^ 2 * slopeA ε t ^ 2 := by ring
      _ ≤ _ := by gcongr
  have a1 := aux _ (H.W1.p0 t ht y) (H.W1.p1 t ht y)
  have a3 := aux _ (H.W3.p0 t ht y) (H.W3.p1 t ht y)
  have b1 := (H.W1.qp' t ht y).trans (mul_le_mul_of_nonneg_right hC2 h0)
  have b3 := (H.W3.qp' t ht y).trans (mul_le_mul_of_nonneg_right hC2 h0)
  linarith

theorem D_int {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ y, ENNReal.ofReal ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|))) ≤ ENNReal.ofReal (4 * C ^ 2 * slopeA ε t) := by
  have hC := H.hC
  have hC0 : 0 < C := by linarith
  have hA := H.Apos t
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC (by norm_num)
  have aux : ∀ {f : ℝ → ℝ}, (∀ y, 0 ≤ f y) → (∀ y, f y ≤ C * slopeA ε t) → (∫⁻ y, ENNReal.ofReal (f y)) ≤ ENNReal.ofReal C →
      (∫⁻ y, ENNReal.ofReal (f y ^ 2)) ≤ ENNReal.ofReal (C ^ 2 * slopeA ε t) := by
    intro f h0 h1 h2
    calc (∫⁻ y, ENNReal.ofReal (f y ^ 2)) ≤ ∫⁻ y, ENNReal.ofReal (C * slopeA ε t) * ENNReal.ofReal (f y) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_mul (by positivity), sq]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (h1 y) (h0 y))
      _ = ENNReal.ofReal (C * slopeA ε t) * ∫⁻ y, ENNReal.ofReal (f y) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C * slopeA ε t) * ENNReal.ofReal C := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have i1 := aux (H.W1.p0 t ht) (H.W1.p1 t ht) (H.W1.ip t ht)
  have i3 := aux (H.W3.p0 t ht) (H.W3.p1 t ht) (H.W3.ip t ht)
  have m1 : Measurable fun y => ENNReal.ofReal (p₁ t y ^ 2) := ((H.p_cont1 ht).measurable.pow_const 2).ennreal_ofReal
  have m3 : Measurable fun y => ENNReal.ofReal (p₃ t y ^ 2) := ((H.p_cont3 ht).measurable.pow_const 2).ennreal_ofReal
  have n1 : Measurable fun y => ENNReal.ofReal |q₁ t y| := (H.q_meas1 ht).abs.ennreal_ofReal
  calc (∫⁻ y, ENNReal.ofReal ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)))
      = ∫⁻ y, ((ENNReal.ofReal (p₁ t y ^ 2) + ENNReal.ofReal |q₁ t y|) + (ENNReal.ofReal (p₃ t y ^ 2) + ENNReal.ofReal |q₃ t y|)) := by
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_add (by positivity) (by positivity)]
    _ = ((∫⁻ y, ENNReal.ofReal (p₁ t y ^ 2)) + ∫⁻ y, ENNReal.ofReal |q₁ t y|) +
          ((∫⁻ y, ENNReal.ofReal (p₃ t y ^ 2)) + ∫⁻ y, ENNReal.ofReal |q₃ t y|) := by
        have m13 : Measurable fun y => ENNReal.ofReal (p₁ t y ^ 2) + ENNReal.ofReal |q₁ t y| := m1.add n1
        rw [lintegral_add_left m13, lintegral_add_left m1, lintegral_add_left m3]
    _ ≤ (ENNReal.ofReal (C ^ 2 * slopeA ε t) + ENNReal.ofReal (C ^ 2 * slopeA ε t)) +
          (ENNReal.ofReal (C ^ 2 * slopeA ε t) + ENNReal.ofReal (C ^ 2 * slopeA ε t)) := by
        have hq : C * slopeA ε t ≤ C ^ 2 * slopeA ε t := by gcongr
        exact add_le_add (add_le_add i1 ((H.W1.iq t ht).trans (ENNReal.ofReal_le_ofReal hq)))
          (add_le_add i3 ((H.W3.iq t ht).trans (ENNReal.ofReal_le_ofReal hq)))
    _ = _ := by
        have : 0 ≤ C ^ 2 * slopeA ε t := by positivity
        rw [← ENNReal.ofReal_add this this, ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring

/-! #### The product of one wave with the other one -/

/-- `β / (K₂ + ε β t)` is at most `2 b X Y` and `2 b Y²` with `X = K₂^{-1/2}` and `Y = (1 + ε t)^{-1/2}`. -/
theorem uu_le {β t X Y : ℝ} (hβ : 0 ≤ β) (hβb : β ≤ b) (ht : 0 ≤ t) (hX : 0 < X) (hY : 0 < Y) (hX2 : X ^ 2 = 1 / K₂)
    (hY2 : Y ^ 2 = 1 / (1 + ε * t)) :
    0 ≤ β / (K₂ + ε * β * t) ∧ β / (K₂ + ε * β * t) ≤ 2 * b * (X * Y) ∧ β / (K₂ + ε * β * t) ≤ 2 * b * Y ^ 2 := by
  have hK := H.hK
  have hb := H.hb
  have hb0 : 0 < b := H.b0
  have hs : 0 ≤ ε * t := mul_nonneg H.hε.1.le ht
  have hβs : 0 ≤ β * (ε * t) := by positivity
  have e : ε * β * t = β * (ε * t) := by ring
  rw [e]
  have hD : 0 < K₂ + β * (ε * t) := by linarith
  have h1 : β / (K₂ + β * (ε * t)) ≤ b * X ^ 2 := by
    rw [hX2, mul_one_div]
    exact div_le_div₀ (by linarith) hβb (by linarith) (by linarith)
  have h2 : β / (K₂ + β * (ε * t)) ≤ 2 * b * Y ^ 2 := by
    rw [hY2, mul_one_div, div_le_div_iff₀ hD (by linarith)]
    have e1 : β * 1 ≤ b * K₂ := mul_le_mul hβb hK zero_le_one (by linarith)
    have e2 : β * (ε * t) ≤ b * (β * (ε * t)) := le_mul_of_one_le_left hβs hb
    nlinarith
  have h0 : 0 ≤ β / (K₂ + β * (ε * t)) := div_nonneg hβ hD.le
  refine ⟨h0, ?_, h2⟩
  refine (sq_le_sq₀ h0 (by positivity)).1 ?_
  calc (β / (K₂ + β * (ε * t))) ^ 2 = β / (K₂ + β * (ε * t)) * (β / (K₂ + β * (ε * t))) := sq _
    _ ≤ (b * X ^ 2) * (2 * b * Y ^ 2) := mul_le_mul h1 h2 h0 (by positivity)
    _ = 2 * (b * X * Y) ^ 2 := by ring
    _ ≤ 4 * (b * X * Y) ^ 2 := by have := sq_nonneg (b * X * Y); linarith
    _ = _ := by ring

theorem A_le_Y {t Y : ℝ} (ht : 0 ≤ t) (hY2 : Y ^ 2 = 1 / (1 + ε * t)) : slopeA ε t ≤ 2 * ε * Y ^ 2 := by
  have hs : 0 ≤ ε * t := mul_nonneg H.hε.1.le ht
  have h1 : (0 : ℝ) < max 1 (ε * t) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [hY2, mul_one_div]
  unfold slopeA
  rw [div_le_div_iff₀ h1 (by linarith)]
  have h2 := le_max_left 1 (ε * t)
  have h3 := le_max_right 1 (ε * t)
  have := H.hε.1
  nlinarith

theorem E_sup {t X Y : ℝ} (ht : 0 ≤ t) (hX : 0 < X) (hY : 0 < Y) (hX2 : X ^ 2 = 1 / K₂) (hY2 : Y ^ 2 = 1 / (1 + ε * t)) (y : ℝ) :
    p₁ t y * (w₃ t y - xm) + p₃ t y * (-xm - w₁ t y) ≤ (4 * C * Ca * b + 4 * Ca * b ^ 3) * (ε * (X * Y ^ 3)) := by
  have hC0 : 0 < C := by linarith [H.hC]
  have hCa0 : 0 < Ca := by linarith [H.hCa]
  have hb0 := H.b0
  have hε := H.hε.1
  have hA := H.A_le_Y ht hY2
  have htn := H.tn ht
  -- one product for a side
  have key : ∀ {p v p' v' u : ℝ}, 0 ≤ p → p ≤ C * slopeA ε t → 0 ≤ v → v ≤ Ca * u → 0 ≤ p' → p' ≤ Ca * ε * u ^ 2 → 0 ≤ v' → v' ≤ b →
      0 ≤ u → u ≤ 2 * b * (X * Y) → u ≤ 2 * b * Y ^ 2 →
      p * v + p' * v' ≤ (4 * C * Ca * b + 4 * Ca * b ^ 3) * (ε * (X * Y ^ 3)) := by
    intro p v p' v' u hp hp1 hv hv1 hp' hp'1 hv' hv'1 hu hu1 hu2
    have a1 : p * v ≤ (C * (2 * ε * Y ^ 2)) * (Ca * (2 * b * (X * Y))) :=
      mul_le_mul (hp1.trans (by gcongr)) (hv1.trans (by gcongr)) hv (by positivity)
    have a2 : u ^ 2 ≤ (2 * b * (X * Y)) * (2 * b * Y ^ 2) := by
      rw [sq]; exact mul_le_mul hu1 hu2 hu (by positivity)
    have a3 : p' * v' ≤ (Ca * ε * ((2 * b * (X * Y)) * (2 * b * Y ^ 2))) * b :=
      mul_le_mul (hp'1.trans (by gcongr)) hv'1 hv' (by positivity)
    calc _ ≤ _ := add_le_add a1 a3
      _ = _ := by ring
  have v3 : 0 ≤ w₃ t y - xm := by linarith [H.W3.lo t htn y]
  have v1 : 0 ≤ -xm - w₁ t y := by linarith [H.W1.hi t htn y]
  have v3' : w₃ t y - xm ≤ b := by linarith [(H.m3 htn y).2, H.mm.1, H.ha]
  have v1' : -xm - w₁ t y ≤ b := by linarith [(H.m1 htn y).2, H.mm.1, H.ha]
  rcases le_total y 0 with hy | hy
  · obtain ⟨g1, g2⟩ := H.far3 t ht y hy
    obtain ⟨u0, u1, u2⟩ := H.uu_le (β := xR - xm) (by linarith [H.mR]) (by linarith [H.hR, H.hm, H.ha]) ht hX hY hX2 hY2
    exact key (H.W1.p0 t ht y) (H.W1.p1 t ht y) v3 g1 (H.W3.p0 t ht y) g2 v1 v1' u0 u1 u2
  · obtain ⟨g1, g2⟩ := H.far1 t ht y hy
    obtain ⟨u0, u1, u2⟩ := H.uu_le (β := xL - xm) (by linarith [H.mL]) (by linarith [H.hL, H.hm, H.ha]) ht hX hY hX2 hY2
    rw [add_comm]
    exact key (H.W3.p0 t ht y) (H.W3.p1 t ht y) v1 g1 (H.W1.p0 t ht y) g2 v3 v3' u0 u1 u2

/-- The part of one wave on the side of the other one. -/
theorem side3 {t : ℝ} (ht : 0 ≤ t) : (∫⁻ y in Iic (0 : ℝ), ENNReal.ofReal (p₃ t y)) ≤
    ENNReal.ofReal (Ca * ((xR - xm) / (K₂ + ε * (xR - xm) * t))) := by
  have hc := H.p_cont3 ht
  refine Slow.burgers_primitive_bound measurableSet_Iic hc.measurable hc.continuousOn (fun y _ => H.W3.p0 t ht y)
    (F := w₃ t) (fun y _ => H.W3.d2.hy t (H.tn ht) y) (fun n => -(n : ℝ)) (fun _ => 0) (fun n => by simp) ?_ ?_ ?_ ?_
  · intro i j hij
    exact Icc_subset_Icc (neg_le_neg (by exact_mod_cast hij)) le_rfl
  · exact fun n x hx => hx.2
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt (-x)
    exact ⟨n, by constructor <;> [linarith; exact hx]⟩
  · intro n
    linarith [(H.far3 t ht 0 le_rfl).1, H.W3.lo t (H.tn ht) (-(n : ℝ))]

theorem side1 {t : ℝ} (ht : 0 ≤ t) : (∫⁻ y in Ici (0 : ℝ), ENNReal.ofReal (p₁ t y)) ≤
    ENNReal.ofReal (Ca * ((xL - xm) / (K₂ + ε * (xL - xm) * t))) := by
  have hc := H.p_cont1 ht
  refine Slow.burgers_primitive_bound measurableSet_Ici hc.measurable hc.continuousOn (fun y _ => H.W1.p0 t ht y)
    (F := w₁ t) (fun y _ => H.W1.d2.hy t (H.tn ht) y) (fun _ => 0) (fun n => (n : ℝ)) (fun n => by simp) ?_ ?_ ?_ ?_
  · intro i j hij
    exact Icc_subset_Icc le_rfl (by exact_mod_cast hij)
  · exact fun n x hx => hx.1
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hx, hn.le⟩
  · intro n
    linarith [(H.far1 t ht 0 le_rfl).1, H.W1.hi t (H.tn ht) (n : ℝ)]

theorem E_int {t Y : ℝ} (ht : 0 ≤ t) (hY : 0 < Y) (hY2 : Y ^ 2 = 1 / (1 + ε * t)) :
    (∫⁻ y, ENNReal.ofReal (p₁ t y * (w₃ t y - xm) + p₃ t y * (-xm - w₁ t y))) ≤
      ENNReal.ofReal (4 * (C + b) * Ca * b * Y ^ 2) := by
  have hC0 : 0 < C := by linarith [H.hC]
  have hCa0 : 0 < Ca := by linarith [H.hCa]
  have hb0 := H.b0
  have htn := H.tn ht
  have hX : 0 < (Real.sqrt K₂)⁻¹ := by have := H.hK; positivity
  have hX2 : (Real.sqrt K₂)⁻¹ ^ 2 = 1 / K₂ := by rw [inv_pow, Real.sq_sqrt (by linarith [H.hK]), one_div]
  have v3 : ∀ y, 0 ≤ w₃ t y - xm := fun y => by linarith [H.W3.lo t htn y]
  have v1 : ∀ y, 0 ≤ -xm - w₁ t y := fun y => by linarith [H.W1.hi t htn y]
  have v3' : ∀ y, w₃ t y - xm ≤ b := fun y => by linarith [(H.m3 htn y).2, H.mm.1, H.ha]
  have v1' : ∀ y, -xm - w₁ t y ≤ b := fun y => by linarith [(H.m1 htn y).2, H.mm.1, H.ha]
  have key : ∀ {S : Set ℝ} {p v p' v' : ℝ → ℝ} {u : ℝ}, MeasurableSet S → Measurable p → (∀ y, 0 ≤ p y) → (∀ y, 0 ≤ p' y) →
      (∀ y ∈ S, v y ≤ Ca * u) → (∀ y, v' y ≤ b) → 0 ≤ u → u ≤ 2 * b * Y ^ 2 → (∫⁻ y, ENNReal.ofReal (p y)) ≤ ENNReal.ofReal C →
      (∫⁻ y in S, ENNReal.ofReal (p' y)) ≤ ENNReal.ofReal (Ca * u) →
      (∫⁻ y in S, ENNReal.ofReal (p y * v y + p' y * v' y)) ≤ ENNReal.ofReal (2 * (C + b) * Ca * b * Y ^ 2) := by
    intro S p v p' v' u hS hpm hp hp' hv hv' hu hu2 hi hi'
    calc (∫⁻ y in S, ENNReal.ofReal (p y * v y + p' y * v' y))
        ≤ ∫⁻ y in S, (ENNReal.ofReal (Ca * u) * ENNReal.ofReal (p y) + ENNReal.ofReal b * ENNReal.ofReal (p' y)) := by
          refine setLIntegral_mono' hS fun y hy => ?_
          have h3 := hp y
          have h4 := hp' y
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hb0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 := mul_le_mul_of_nonneg_left (hv y hy) h3
          have e2 := mul_le_mul_of_nonneg_left (hv' y) h4
          linarith
      _ = ENNReal.ofReal (Ca * u) * (∫⁻ y in S, ENNReal.ofReal (p y)) + ENNReal.ofReal b * ∫⁻ y in S, ENNReal.ofReal (p' y) := by
          rw [lintegral_add_left (hpm.ennreal_ofReal.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (Ca * u) * ENNReal.ofReal C + ENNReal.ofReal b * ENNReal.ofReal (Ca * u) := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans hi
      _ = ENNReal.ofReal ((C + b) * Ca * u) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hb0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc (C + b) * Ca * u ≤ (C + b) * Ca * (2 * b * Y ^ 2) := by gcongr
            _ = _ := by ring
  obtain ⟨u0, -, u2⟩ := H.uu_le (β := xR - xm) (by linarith [H.mR]) (by linarith [H.hR, H.hm, H.ha]) ht hX hY hX2 hY2
  obtain ⟨u0', -, u2'⟩ := H.uu_le (β := xL - xm) (by linarith [H.mL]) (by linarith [H.hL, H.hm, H.ha]) ht hX hY hX2 hY2
  have k1 := key (v := fun y => w₃ t y - xm) (v' := fun y => -xm - w₁ t y) measurableSet_Iic (H.p_cont1 ht).measurable
    (H.W1.p0 t ht) (H.W3.p0 t ht) (fun y hy => (H.far3 t ht y hy).1) v1' u0 u2 (H.W1.ip t ht) (H.side3 ht)
  have k2 := key (v := fun y => -xm - w₁ t y) (v' := fun y => w₃ t y - xm) measurableSet_Ici (H.p_cont3 ht).measurable
    (H.W3.p0 t ht) (H.W1.p0 t ht) (fun y hy => (H.far1 t ht y hy).1) v3' u0' u2' (H.W3.ip t ht) (H.side1 ht)
  have hu : Iic (0 : ℝ) ∪ Ici 0 = univ := by ext x; simp [le_total]
  rw [← setLIntegral_univ, ← hu]
  refine (lintegral_union_le _ _ _).trans ?_
  have k2' : (∫⁻ y in Ici (0 : ℝ), ENNReal.ofReal (p₁ t y * (w₃ t y - xm) + p₃ t y * (-xm - w₁ t y))) ≤
      ENNReal.ofReal (2 * (C + b) * Ca * b * Y ^ 2) := by
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) k2
    rw [add_comm]
  refine (add_le_add k1 k2').trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end SPar

/-- `∫₀^∞ (1 + ε t)^{-e} dt ≤ 1 / (ε (e - 1))`. -/
theorem time_int {ε e : ℝ} (hε : 0 < ε) (he : 1 < e) :
    (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal ((1 + ε * t) ^ (-e))) ≤ ENNReal.ofReal (1 / (ε * (e - 1))) := by
  have he1 : 0 < e - 1 := by linarith
  have hpos : ∀ t ∈ Ici (0 : ℝ), 0 < 1 + ε * t := fun t ht => by have : (0 : ℝ) ≤ t := ht; positivity
  have hc : ContinuousOn (fun t : ℝ => (1 + ε * t) ^ (-e)) (Ici 0) :=
    ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (hpos t ht).ne'
  refine Slow.burgers_primitive_bound measurableSet_Ici (by fun_prop) hc (fun t ht => (Real.rpow_pos_of_pos (hpos t ht) _).le)
    (F := fun t => -((1 + ε * t) ^ (1 - e) / (ε * (e - 1)))) ?_ (fun _ => 0) (fun n => (n : ℝ)) (fun n => by simp) ?_ ?_ ?_ ?_
  · intro t ht
    have h1 : HasDerivAt (fun t : ℝ => 1 + ε * t) ε t := by simpa using ((hasDerivAt_id t).const_mul ε).const_add 1
    have h2 := ((h1.rpow_const (p := 1 - e) (Or.inl (hpos t ht).ne')).div_const (ε * (e - 1))).neg
    convert h2 using 1
    rw [show 1 - e - 1 = -e by ring]
    field_simp
    ring
  · intro i j hij
    exact Icc_subset_Icc le_rfl (by exact_mod_cast hij)
  · exact fun n x hx => hx.1
  · intro x hx
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hx, hn.le⟩
  · intro n
    have h1 : 0 ≤ (1 + ε * (n : ℝ)) ^ (1 - e) / (ε * (e - 1)) := by positivity
    simp only [mul_zero, add_zero, Real.one_rpow]
    linarith

/-! #### The reference of two waves -/

/-- The reference that belongs to `w₁` and `w₃`. -/
noncomputable def pairRef (k xm u0 : ℝ) (w₁ w₃ : ℝ → ℝ → ℝ) : Ref := ⟨tb k xm w₁ w₃, ub k u0 w₁ w₃, hbar k xm w₁ w₃⟩

/-- The factor in the bound of `𝗋`. -/
noncomputable def cG (b N : ℝ) : ℝ := 18 * N ^ 2 + 69 * N ^ 3 * (1 + b) ^ 2

noncomputable def cM₁ (C Ca b : ℝ) : ℝ := 4 * C * Ca * b + 4 * Ca * b ^ 3

noncomputable def cM₂ (C Ca b : ℝ) : ℝ := 4 * (C + b) * Ca * b

/-- The list for the smooth waves. -/
noncomputable def pairList (C Ca b a' b' N U : ℝ) : RefList where
  m := min a' N⁻¹
  B := b' + 7 * N + U
  ϖ := 1
  C := 6 * N * C + (N ^ 2 + N ^ 3 + N ^ 4 * b) + 2 * C * N * cG b N + 4 * cG b N * C ^ 2 + 4 * N ^ 3 * cM₁ C Ca b * cM₂ C Ca b
  Cl := fun l => (6 * N * C) ^ l

namespace SPar

variable {C Ca ε δ K₂ a b a' b' N k xL xm xR : ℝ} {w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ}
  (H : SPar C Ca ε δ K₂ a b a' b' N k xL xm xR w₁ p₁ q₁ w₃ p₃ q₃)
include H

theorem tb_smooth {t : ℝ} (ht : t > -δ) (y : ℝ) : ContDiffAt ℝ 2 (Function.uncurry (tb k xm w₁ w₃)) (t, y) := by
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => fT k (-w₁ q.1 q.2)) (t, y) :=
    ContDiffAt.comp (g := fT k) (f := fun q : ℝ × ℝ => -w₁ q.1 q.2) (t, y) (pk_contDiffAt _ _ _ k (H.pos1 ht y)) (H.W1.smooth t ht y).neg
  have h3 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => fT k (w₃ q.1 q.2)) (t, y) :=
    ContDiffAt.comp (g := fT k) (f := fun q : ℝ × ℝ => w₃ q.1 q.2) (t, y) (pk_contDiffAt _ _ _ k (H.pos3 ht y)) (H.W3.smooth t ht y)
  exact ((contDiffAt_const.mul h1).add (contDiffAt_const.mul h3)).add contDiffAt_const

theorem ub_smooth (u0 : ℝ) {t : ℝ} (ht : t > -δ) (y : ℝ) : ContDiffAt ℝ 2 (Function.uncurry (ub k u0 w₁ w₃)) (t, y) := by
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => fS k (-w₁ q.1 q.2)) (t, y) :=
    ContDiffAt.comp (g := fS k) (f := fun q : ℝ × ℝ => -w₁ q.1 q.2) (t, y) (pk_contDiffAt _ _ _ k (H.pos1 ht y)) (H.W1.smooth t ht y).neg
  have h3 : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => fS k (w₃ q.1 q.2)) (t, y) :=
    ContDiffAt.comp (g := fS k) (f := fun q : ℝ × ℝ => w₃ q.1 q.2) (t, y) (pk_contDiffAt _ _ _ k (H.pos3 ht y)) (H.W3.smooth t ht y)
  exact ((contDiffAt_const.mul h1).add (contDiffAt_const.mul h3)).add contDiffAt_const

theorem hb_smooth {t : ℝ} (ht : t > -δ) (y : ℝ) : ContDiffAt ℝ 2 (Function.uncurry (hbar k xm w₁ w₃)) (t, y) :=
  ContDiffAt.comp (g := fH k) (f := Function.uncurry (tb k xm w₁ w₃)) (t, y) (pk_contDiffAt _ _ _ k (H.tbpos ht y)) (H.tb_smooth ht y)

/-- All derivatives of the reference for `t ≥ 0`. -/
theorem derivs (u0 : ℝ) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : let F := pairRef k xm u0 w₁ w₃
    F.a t y = uby k w₁ p₁ w₃ p₃ t y ∧ deriv (F.τ t) y = tby k w₁ p₁ w₃ p₃ t y ∧
      F.b t y = fH1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y ∧ deriv (fun s => F.τ s y) t = F.a t y ∧
      deriv (fun s => F.θ s y) t = -(2 / 3) * F.pres t y * F.a t y ∧
      F.r₀ t y = ubt k w₁ p₁ w₃ p₃ t y + fP1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y ∧
      F.rr t y ≤ cG b N * ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)) := by
  intro F
  have htn := H.tn ht
  obtain ⟨f1, f2, f3, hf, bf⟩ := H.tb_D2
  obtain ⟨g1, g2, g3, hg, bg⟩ := H.ub_D2 u0
  obtain ⟨h1, h2, h3, hh, bh⟩ := H.hb_D2
  have ea : F.a t y = uby k w₁ p₁ w₃ p₃ t y := (hg.hy t htn y).deriv
  have eτ : deriv (fun s => F.τ s y) t = tbt k w₁ p₁ w₃ p₃ t y := (hf.ht t htn y).deriv
  have hN := H.hN
  refine ⟨ea, (hf.hy t htn y).deriv, (hh.hy t htn y).deriv, ?_, ?_, ?_, ?_⟩
  · rw [ea, eτ, H.tbt_eq htn]
  · have e1 : deriv (fun s => F.θ s y) t = fH1 k (tb k xm w₁ w₃ t y) * tbt k w₁ p₁ w₃ p₃ t y := (hh.ht t htn y).deriv
    rw [e1, ea, mul_fH1 k (H.tbpos htn y), H.tbt_eq htn]
    rfl
  · have e1 : deriv (fun s => F.u s y) t = ubt k w₁ p₁ w₃ p₃ t y := (hg.ht t htn y).deriv
    have e2 : deriv (F.pres t) y = fP1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y := (H.pres_deriv htn y).deriv
    unfold Ref.r₀
    rw [e1, e2]
  · set D := (p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|) with hD
    have hD0 : 0 ≤ D := by positivity
    have s1 : Ref.second F.τ t y ≤ 3 * N * (1 + b) ^ 2 * D := by
      change Ref.second (tb k xm w₁ w₃) t y ≤ _
      rw [hf.second_eq htn]; exact bf t htn y
    have s2 : Ref.second F.u t y ≤ 9 * N * (1 + b) ^ 2 * D := by
      change Ref.second (ub k u0 w₁ w₃) t y ≤ _
      rw [hg.second_eq htn]; exact bg t htn y
    have s3 : Ref.second F.θ t y ≤ 57 * N ^ 3 * (1 + b) ^ 2 * D := by
      change Ref.second (hbar k xm w₁ w₃) t y ≤ _
      rw [hh.second_eq htn]; exact bh t ht y
    have s0 : F.a t y ^ 2 ≤ 18 * N ^ 2 * D := by
      rw [ea]
      have e1 := pow_le_pow_left₀ (H.uby_nonneg ht y) (H.uby_hi ht y) 2
      have e2 : (p₁ t y + p₃ t y) ^ 2 ≤ 2 * D := by
        have := sq_nonneg (p₁ t y - p₃ t y)
        have := abs_nonneg (q₁ t y)
        have := abs_nonneg (q₃ t y)
        rw [hD]; nlinarith
      calc _ ≤ _ := e1
        _ = 9 * N ^ 2 * (p₁ t y + p₃ t y) ^ 2 := by ring
        _ ≤ 9 * N ^ 2 * (2 * D) := by gcongr
        _ = _ := by ring
    have hNN : N ≤ N ^ 3 := le_self_pow₀ hN (by norm_num)
    have e3 : N * ((1 + b) ^ 2 * D) ≤ N ^ 3 * ((1 + b) ^ 2 * D) := by gcongr
    unfold Ref.rr cG
    nlinarith

theorem ent_const {t : ℝ} (ht : 0 ≤ t) (u0 y : ℝ) :
    (pairRef k xm u0 w₁ w₃).ent t y = 3 / 2 * Real.log (3 / 5 * k ^ (-(2 / 3) : ℝ)) := by
  have h1 := H.tbpos (H.tn ht) y
  have k0 : 0 < k := lt_of_lt_of_le H.ha H.hk.1
  change Real.log (tb k xm w₁ w₃ t y) + 3 / 2 * Real.log (3 / 5 * k ^ (-(2 / 3) : ℝ) * tb k xm w₁ w₃ t y ^ (-(2 / 3) : ℝ)) = _
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow h1]
  ring

theorem box_all {U u0 : ℝ} (hu : |u0| ≤ U) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : let F := pairRef k xm u0 w₁ w₃
    let c := pairList C Ca b a' b' N U
    (c.m ≤ F.τ t y ∧ F.τ t y ≤ c.B) ∧ |F.u t y| ≤ c.B ∧ c.m ≤ F.θ t y ∧ F.θ t y ≤ c.B := by
  intro F c
  have htn := H.tn ht
  have hbx := H.box t htn y
  have hN := H.hN
  have hb' := H.hb'
  have hU : 0 ≤ U := (abs_nonneg _).trans hu
  have e1 : c.m = min a' N⁻¹ := rfl
  have e2 : c.B = b' + 7 * N + U := rfl
  have s1 := H.fb.S_hi _ (H.m1 htn y)
  have s3 := H.fb.S_hi _ (H.m3 htn y)
  have t1 := H.fb.H_lo _ hbx
  have t2 := (le_abs_self _).trans (H.fb.H_hi _ hbx)
  rw [e1, e2]
  refine ⟨⟨(min_le_left _ _).trans hbx.1, ?_⟩, ?_, (min_le_right _ _).trans t1, ?_⟩
  · change tb k xm w₁ w₃ t y ≤ _
    linarith [hbx.2]
  · change |-3 * fS k (-w₁ t y) + 3 * fS k (w₃ t y) + u0| ≤ _
    rw [abs_le] at s1 s3 hu ⊢
    constructor <;> linarith [s1.1, s1.2, s3.1, s3.2, hu.1, hu.2]
  · change fH k (tb k xm w₁ w₃ t y) ≤ _
    linarith

/-- The two bounds for `𝗋₀` at one time. -/
theorem r₀_bounds (u0 : ℝ) {t X : ℝ} (ht : 0 ≤ t) (hX : 0 < X) (hX2 : X ^ 2 = 1 / K₂) :
    supY ((pairRef k xm u0 w₁ w₃).r₀ t) ≤ ENNReal.ofReal (N ^ 3 * cM₁ C Ca b * ε * X * (1 + ε * t) ^ (-(3 / 2) : ℝ)) ∧
      normY ((pairRef k xm u0 w₁ w₃).r₀ t) ≤
        ENNReal.ofReal (N ^ 3 * cM₁ C Ca b * cM₂ C Ca b * ε ^ (1 / 2 : ℝ) * (1 + ε * t) ^ (-(5 / 4) : ℝ)) := by
  have hC := H.hC
  have hCa := H.hCa
  have hb := H.hb
  have hN := H.hN
  have hε := H.hε.1
  have hs : 0 < 1 + ε * t := by positivity
  set Y := (1 + ε * t) ^ (-(1 / 2) : ℝ) with hYd
  have hY : 0 < Y := Real.rpow_pos_of_pos hs _
  have hYp : ∀ n : ℕ, Y ^ n = (1 + ε * t) ^ (-(n / 2) : ℝ) := fun n => by
    rw [hYd, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 1; ring
  have hY2 : Y ^ 2 = 1 / (1 + ε * t) := by
    rw [hYp 2, one_div, ← Real.rpow_neg_one]; norm_num
  have hY3 : Y ^ 3 = (1 + ε * t) ^ (-(3 / 2) : ℝ) := by rw [hYp 3]; norm_num
  have hX1 : X ≤ 1 := by
    have h1 : X ^ 2 ≤ 1 := by rw [hX2, div_le_one (by linarith [H.hK])]; exact H.hK
    exact (sq_le_one_iff₀ hX.le).1 h1
  have hbb : 1 ≤ b ^ 3 := one_le_pow₀ hb
  have hM1 : 1 ≤ cM₁ C Ca b := by
    unfold cM₁
    have h1 : 1 ≤ Ca * b ^ 3 := one_le_mul_of_one_le_of_one_le hCa hbb
    have h2 : 0 ≤ C * Ca * b := by positivity
    linarith
  have hM2 : 1 ≤ cM₂ C Ca b := by
    unfold cM₂
    have h1 : 1 ≤ (C + b) * Ca := one_le_mul_of_one_le_of_one_le (by linarith) hCa
    have h2 := one_le_mul_of_one_le_of_one_le h1 hb
    linarith
  set E := fun y => p₁ t y * (w₃ t y - xm) + p₃ t y * (-xm - w₁ t y) with hE
  have hr : ∀ y, |(pairRef k xm u0 w₁ w₃).r₀ t y| ≤ N ^ 3 * E y := fun y => by
    rw [(H.derivs u0 ht y).2.2.2.2.2.1]; exact H.r0_le ht y
  have hEs : ∀ y, E y ≤ cM₁ C Ca b * (ε * (X * Y ^ 3)) := H.E_sup ht hX hY hX2 hY2
  have hrs : ∀ y, |(pairRef k xm u0 w₁ w₃).r₀ t y| ≤ N ^ 3 * cM₁ C Ca b * ε * X * Y ^ 3 := fun y =>
    (hr y).trans (by
      calc N ^ 3 * E y ≤ N ^ 3 * (cM₁ C Ca b * (ε * (X * Y ^ 3))) := by gcongr; exact hEs y
        _ = _ := by ring)
  constructor
  · rw [← hY3]
    exact iSup_le fun y => ENNReal.ofReal_le_ofReal (hrs y)
  · set W := N ^ 3 * cM₁ C Ca b * cM₂ C Ca b * ε ^ (1 / 2 : ℝ) * (1 + ε * t) ^ (-(5 / 4) : ℝ) with hW
    have hW0 : 0 ≤ W := by positivity
    have hW2 : W ^ 2 = N ^ 6 * (cM₁ C Ca b * cM₂ C Ca b) ^ 2 * ε * Y ^ 5 := by
      have e1 : (ε ^ (1 / 2 : ℝ)) ^ 2 = ε := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le]; norm_num
      have e2 : ((1 + ε * t) ^ (-(5 / 4) : ℝ)) ^ 2 = Y ^ 5 := by
        rw [hYp 5, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; norm_num
      calc W ^ 2 = N ^ 6 * (cM₁ C Ca b * cM₂ C Ca b) ^ 2 * (ε ^ (1 / 2 : ℝ)) ^ 2 * ((1 + ε * t) ^ (-(5 / 4) : ℝ)) ^ 2 := by
            rw [hW]; ring
        _ = _ := by rw [e1, e2]
    have hmain : (∫⁻ y, ENNReal.ofReal ((pairRef k xm u0 w₁ w₃).r₀ t y ^ 2)) ≤ ENNReal.ofReal (W ^ 2) := by
      have hc0 : 0 ≤ N ^ 3 * cM₁ C Ca b * ε * X * Y ^ 3 := by positivity
      calc (∫⁻ y, ENNReal.ofReal ((pairRef k xm u0 w₁ w₃).r₀ t y ^ 2))
          ≤ ∫⁻ y, ENNReal.ofReal (N ^ 3 * cM₁ C Ca b * ε * X * Y ^ 3 * N ^ 3) * ENNReal.ofReal (E y) := by
            refine lintegral_mono fun y => ?_
            rw [← ENNReal.ofReal_mul (by positivity), ← sq_abs, sq]
            refine ENNReal.ofReal_le_ofReal ((mul_le_mul (hrs y) (hr y) (abs_nonneg _) hc0).trans (le_of_eq (by ring)))
        _ = ENNReal.ofReal (N ^ 3 * cM₁ C Ca b * ε * X * Y ^ 3 * N ^ 3) * ∫⁻ y, ENNReal.ofReal (E y) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (N ^ 3 * cM₁ C Ca b * ε * X * Y ^ 3 * N ^ 3) * ENNReal.ofReal (cM₂ C Ca b * Y ^ 2) := by
            gcongr; exact H.E_int ht hY hY2
        _ = ENNReal.ofReal (N ^ 6 * (cM₁ C Ca b * cM₂ C Ca b) * ε * Y ^ 5 * X) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ ≤ _ := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [hW2]
            have h12 : 1 ≤ cM₁ C Ca b * cM₂ C Ca b := one_le_mul_of_one_le_of_one_le hM1 hM2
            have h13 : cM₁ C Ca b * cM₂ C Ca b ≤ (cM₁ C Ca b * cM₂ C Ca b) ^ 2 := le_self_pow₀ h12 (by norm_num)
            calc N ^ 6 * (cM₁ C Ca b * cM₂ C Ca b) * ε * Y ^ 5 * X ≤ N ^ 6 * (cM₁ C Ca b * cM₂ C Ca b) ^ 2 * ε * Y ^ 5 * 1 := by
                  gcongr
              _ = _ := mul_one _
    unfold normY
    refine (ENNReal.rpow_le_rpow hmain (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq hW0]

/-- **The sum of two smooth waves is an admissible reference.** -/
theorem admissible {U u0 : ℝ} (hu : |u0| ≤ U) :
    (pairList C Ca b a' b' N U).Good ∧
      IsAdmRef (pairList C Ca b a' b' N U) (2 * N ^ 3 * cM₁ C Ca b * K₂ ^ (-(1 / 2) : ℝ)) ε (Ici 0) (pairRef k xm u0 w₁ w₃) ∧
      RefH1 (pairList C Ca b a' b' N U).C ε (Ici 0) (pairRef k xm u0 w₁ w₃) := by
  have hC := H.hC
  have hCa := H.hCa
  have hb := H.hb
  have hN := H.hN
  have hε := H.hε.1
  have hK := H.hK
  have hU : 0 ≤ U := (abs_nonneg _).trans hu
  have hG0 : 0 < cG b N := by unfold cG; positivity
  have hM1 : 0 < cM₁ C Ca b := by unfold cM₁; positivity
  have hM2 : 0 < cM₂ C Ca b := by unfold cM₂; positivity
  set c := pairList C Ca b a' b' N U with hc
  set F := pairRef k xm u0 w₁ w₃ with hF
  have eC : c.C = 6 * N * C + (N ^ 2 + N ^ 3 + N ^ 4 * b) + 2 * C * N * cG b N + 4 * cG b N * C ^ 2 +
    4 * N ^ 3 * cM₁ C Ca b * cM₂ C Ca b := rfl
  have t1 : 0 < 6 * N * C := by positivity
  have t2 : 0 < N ^ 2 + N ^ 3 + N ^ 4 * b := by positivity
  have t3 : 0 < 2 * C * N * cG b N := by positivity
  have t4 : 0 < 4 * cG b N * C ^ 2 := by positivity
  have t5 : 0 < 4 * N ^ 3 * cM₁ C Ca b * cM₂ C Ca b := by positivity
  have hN2 : 1 ≤ N ^ 2 := one_le_pow₀ hN
  have t2' : 1 ≤ N ^ 2 + N ^ 3 + N ^ 4 * b := by
    have : 0 < N ^ 3 + N ^ 4 * b := by positivity
    linarith
  have hgood : c.Good :=
    { m_pos := lt_min H.ha' (by positivity)
      m_le := (min_le_right _ _).trans (inv_le_one_of_one_le₀ hN)
      one_le_B := by change 1 ≤ b' + 7 * N + U; linarith [H.hb']
      ϖ_pos := one_pos
      ϖ_le := le_rfl
      one_le_C := by rw [eC]; linarith
      Cl_nonneg := fun l => by change 0 ≤ (6 * N * C) ^ l; positivity }
  have ha : ∀ t ∈ Ici (0 : ℝ), ∀ y, F.a t y = uby k w₁ p₁ w₃ p₃ t y := fun t ht y => (H.derivs u0 ht y).1
  have ha0 : ∀ t ∈ Ici (0 : ℝ), ∀ y, 0 ≤ F.a t y := fun t ht y => by rw [ha t ht y]; exact H.uby_nonneg ht y
  have hPa : ∀ t ∈ Ici (0 : ℝ), ∀ y, p₁ t y + p₃ t y ≤ N * F.a t y := fun t ht y => by rw [ha t ht y]; exact H.P_le_uby ht y
  have haA : ∀ t ∈ Ici (0 : ℝ), ∀ y, F.a t y ≤ 6 * N * C * slopeA ε t := fun t ht y => by
    rw [ha t ht y]
    calc _ ≤ 3 * N * (p₁ t y + p₃ t y) := H.uby_hi ht y
      _ ≤ 3 * N * (2 * C * slopeA ε t) := by gcongr; exact H.P_hi ht y
      _ = _ := by ring
  have hai : ∀ t ∈ Ici (0 : ℝ), (∫⁻ y, ENNReal.ofReal (F.a t y)) ≤ ENNReal.ofReal (6 * N * C) := fun t ht => by
    have ht' : 0 ≤ t := ht
    calc (∫⁻ y, ENNReal.ofReal (F.a t y))
        ≤ ∫⁻ y, ENNReal.ofReal (3 * N) * (ENNReal.ofReal (p₁ t y) + ENNReal.ofReal (p₃ t y)) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_add (H.W1.p0 t ht y) (H.W3.p0 t ht y), ← ENNReal.ofReal_mul (by positivity), ha t ht y]
          exact ENNReal.ofReal_le_ofReal (H.uby_hi ht y)
      _ = ENNReal.ofReal (3 * N) * ((∫⁻ y, ENNReal.ofReal (p₁ t y)) + ∫⁻ y, ENNReal.ofReal (p₃ t y)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (H.p_cont1 ht').measurable.ennreal_ofReal]
      _ ≤ ENNReal.ofReal (3 * N) * (ENNReal.ofReal C + ENNReal.ofReal C) := by
          gcongr
          · exact H.W1.ip t ht
          · exact H.W3.ip t ht
      _ = _ := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hrr : ∀ t ∈ Ici (0 : ℝ), ∀ y, F.rr t y ≤ cG b N * ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)) := fun t ht y =>
    (H.derivs u0 ht y).2.2.2.2.2.2
  have hrs : ∀ t ∈ Ici (0 : ℝ), ∀ y, F.rr t y ≤ 4 * cG b N * C ^ 2 * slopeA ε t ^ (3 / 2 : ℝ) := fun t ht y =>
    (hrr t ht y).trans (by
      calc _ ≤ cG b N * (4 * C ^ 2 * slopeA ε t ^ (3 / 2 : ℝ)) := by gcongr; exact H.D_sup ht y
        _ = _ := by ring)
  have hri : ∀ t ∈ Ici (0 : ℝ), (∫⁻ y, ENNReal.ofReal (F.rr t y)) ≤ ENNReal.ofReal (4 * cG b N * C ^ 2 * slopeA ε t) := fun t ht => by
    calc (∫⁻ y, ENNReal.ofReal (F.rr t y))
        ≤ ∫⁻ y, ENNReal.ofReal (cG b N) * ENNReal.ofReal ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)) := by
          refine lintegral_mono fun y => ?_
          rw [← ENNReal.ofReal_mul hG0.le]; exact ENNReal.ofReal_le_ofReal (hrr t ht y)
      _ = ENNReal.ofReal (cG b N) * _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (cG b N) * ENNReal.ofReal (4 * C ^ 2 * slopeA ε t) := by gcongr; exact H.D_int ht
      _ = _ := by rw [← ENNReal.ofReal_mul hG0.le]; congr 1; ring
  have hApow : ∀ t, ∀ e : ℝ, 0 ≤ e → slopeA ε t ^ e ≤ 1 := fun t e he => Real.rpow_le_one (H.Apos t).le (H.A1 t) he
  have hH1 : RefH1 c.C ε (Ici 0) F := by
    refine ⟨fun t ht y => ?_, fun t ht y => ?_, fun t ht => ?_⟩
    · have h0 := ha0 t ht y
      calc F.rr t y ≤ cG b N * (2 * C * ε * (p₁ t y + p₃ t y)) := (hrr t ht y).trans (by gcongr; exact H.D_slope ht y)
        _ ≤ cG b N * (2 * C * ε * (N * F.a t y)) := by gcongr; exact hPa t ht y
        _ = 2 * C * N * cG b N * (ε * F.a t y) := by ring
        _ ≤ c.C * (ε * F.a t y) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [eC]; linarith
        _ = _ := by ring
    · refine (hrs t ht y).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (H.Apos t).le _))
      rw [eC]; linarith
    · have hA := H.Apos t
      set V := 4 * cG b N * C ^ 2 with hV
      have hV0 : 0 < V := t4
      have e1 : slopeA ε t ^ (3 / 2 : ℝ) * slopeA ε t = (slopeA ε t ^ (5 / 4 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le, ← Real.rpow_add_one hA.ne']; norm_num
      have h1 : (∫⁻ y, ENNReal.ofReal (F.rr t y ^ 2)) ≤ ENNReal.ofReal ((V * slopeA ε t ^ (5 / 4 : ℝ)) ^ 2) := by
        calc (∫⁻ y, ENNReal.ofReal (F.rr t y ^ 2))
            ≤ ∫⁻ y, ENNReal.ofReal (V * slopeA ε t ^ (3 / 2 : ℝ)) * ENNReal.ofReal (F.rr t y) := by
              refine lintegral_mono fun y => ?_
              rw [← ENNReal.ofReal_mul (by positivity), sq]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hrs t ht y) (F.rr_nonneg t y))
          _ = ENNReal.ofReal (V * slopeA ε t ^ (3 / 2 : ℝ)) * ∫⁻ y, ENNReal.ofReal (F.rr t y) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (V * slopeA ε t ^ (3 / 2 : ℝ)) * ENNReal.ofReal (V * slopeA ε t) := by gcongr; exact hri t ht
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← e1]; congr 1; ring
      unfold normY
      refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hA.le _))
      rw [eC]; linarith
  set X := K₂ ^ (-(1 / 2) : ℝ) with hXd
  have hK0 : 0 < K₂ := by linarith
  have hX : 0 < X := Real.rpow_pos_of_pos hK0 _
  have hX2 : X ^ 2 = 1 / K₂ := by
    have e : (-(1 / 2) : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hXd, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le, e, Real.rpow_neg_one, one_div]
  refine ⟨hgood, ?_, hH1⟩
  exact
    { ε_pos := hε
      ε_le := H.hε.2
      conn := ordConnected_Ici
      nonneg := fun t ht => ht
      smooth_τ := fun t ht y => H.tb_smooth (H.tn ht) y
      smooth_u := fun t ht y => H.ub_smooth u0 (H.tn ht) y
      smooth_θ := fun t ht y => H.hb_smooth (H.tn ht) y
      box_τ := fun t ht y => (H.box_all hu ht y).1
      box_u := fun t ht y => (H.box_all hu ht y).2.1
      box_θ := fun t ht y => (H.box_all hu ht y).2.2
      entropy := ⟨_, fun t ht y => H.ent_const ht u0 y⟩
      mass := fun t ht y => (H.derivs u0 ht y).2.2.2.1
      energy := fun t ht y => (H.derivs u0 ht y).2.2.2.2.1
      a_nonneg := ha0
      a_le := fun t ht y => (haA t ht y).trans (mul_le_mul_of_nonneg_right (by rw [eC]; linarith) (H.Apos t).le)
      slopes := fun t ht y => by
        obtain ⟨-, d2, d3, -, -, d6, -⟩ := H.derivs u0 ht y
        have htn := H.tn (show (0 : ℝ) ≤ t from ht)
        have h0 := ha0 t ht y
        have hP := hPa t ht y
        have hP0 := H.P0 ht y
        have e1 : |deriv (F.τ t) y| ≤ N ^ 2 * F.a t y := by
          rw [d2]
          calc _ ≤ N * (p₁ t y + p₃ t y) := H.tby_abs ht y
            _ ≤ N * (N * F.a t y) := by gcongr
            _ = _ := by ring
        have e2 : |F.b t y| ≤ N ^ 3 * F.a t y := by
          rw [d3, abs_mul]
          calc _ ≤ N * (N * (p₁ t y + p₃ t y)) :=
                mul_le_mul (H.fb.H1_hi _ (H.box t htn y)) (H.tby_abs ht y) (abs_nonneg _) (by linarith)
            _ ≤ N * (N * (N * F.a t y)) := by gcongr
            _ = _ := by ring
        have e3 : |F.r₀ t y| ≤ N ^ 4 * b * F.a t y := by
          rw [d6]
          calc _ ≤ N ^ 3 * (b * (p₁ t y + p₃ t y)) := by
                refine (H.r0_le ht y).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
                have v3' : w₃ t y - xm ≤ b := by linarith [(H.m3 htn y).2, H.mm.1, H.ha]
                have v1' : -xm - w₁ t y ≤ b := by linarith [(H.m1 htn y).2, H.mm.1, H.ha]
                nlinarith [mul_le_mul_of_nonneg_left v3' (H.W1.p0 t ht y), mul_le_mul_of_nonneg_left v1' (H.W3.p0 t ht y)]
            _ ≤ N ^ 3 * (b * (N * F.a t y)) := by gcongr
            _ = _ := by ring
        calc _ ≤ (N ^ 2 + N ^ 3 + N ^ 4 * b) * F.a t y := by linarith
          _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [eC]; linarith) h0
      a_int := fun t ht l hl => by
        have hA := H.Apos t
        change _ ≤ ENNReal.ofReal ((6 * N * C) ^ l * slopeA ε t ^ (l - 1))
        have h1 : ∀ y, F.a t y ^ l ≤ (6 * N * C * slopeA ε t) ^ (l - 1) * F.a t y := fun y => by
          have h2 := ha0 t ht y
          calc F.a t y ^ l = F.a t y ^ (l - 1) * F.a t y := by
                rw [← Real.rpow_add_one' h2 (by linarith)]; congr 1; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h2 (haA t ht y) (by linarith)) h2
        calc (∫⁻ y, ENNReal.ofReal (F.a t y ^ l))
            ≤ ∫⁻ y, ENNReal.ofReal ((6 * N * C * slopeA ε t) ^ (l - 1)) * ENNReal.ofReal (F.a t y) := by
              refine lintegral_mono fun y => ?_
              rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (h1 y)
          _ = ENNReal.ofReal ((6 * N * C * slopeA ε t) ^ (l - 1)) * ∫⁻ y, ENNReal.ofReal (F.a t y) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal ((6 * N * C * slopeA ε t) ^ (l - 1)) * ENNReal.ofReal (6 * N * C) := by gcongr; exact hai t ht
          _ = _ := by
              rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow t1.le hA.le]
              congr 1
              have h3 : (6 * N * C) ^ l = (6 * N * C) ^ (l - 1) * (6 * N * C) := by
                rw [← Real.rpow_add_one t1.ne']; congr 1; ring
              rw [h3]; ring
      rr_le := fun t ht y => (hrs t ht y).trans (by
        have := mul_le_mul_of_nonneg_left (hApow t (3 / 2) (by norm_num)) t4.le
        rw [eC]; linarith)
      rr_int := fun t ht => (hri t ht).trans (ENNReal.ofReal_le_ofReal (by
        have := mul_le_mul_of_nonneg_left (H.A1 t) t4.le
        rw [eC]; linarith))
      cond := Or.inl hH1
      r₀_norm := by
        have h1 : ∀ t ∈ Ici (0 : ℝ), normY (F.r₀ t) ≤ ENNReal.ofReal (N ^ 3 * cM₁ C Ca b * cM₂ C Ca b * ε ^ (1 / 2 : ℝ)) *
            ENNReal.ofReal ((1 + ε * t) ^ (-(5 / 4) : ℝ)) := fun t ht => by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact (H.r₀_bounds u0 ht hX hX2).2
        refine (setLIntegral_mono' measurableSet_Ici h1).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right (time_int hε (by norm_num : (1 : ℝ) < 5 / 4)) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : ε ^ (1 / 2 : ℝ) = ε * ε ^ (-(1 / 2) : ℝ) := by
          rw [← Real.rpow_one_add' hε.le (by norm_num)]; norm_num
        have e2 : ε ≠ 0 := hε.ne'
        calc N ^ 3 * cM₁ C Ca b * cM₂ C Ca b * ε ^ (1 / 2 : ℝ) * (1 / (ε * (5 / 4 - 1)))
            = 4 * N ^ 3 * cM₁ C Ca b * cM₂ C Ca b * ε ^ (-(1 / 2) : ℝ) := by rw [e1]; field_simp; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [eC]; linarith) (by positivity)
      r₀_sup := by
        have h1 : ∀ t ∈ Ici (0 : ℝ), supY (F.r₀ t) ≤ ENNReal.ofReal (N ^ 3 * cM₁ C Ca b * ε * X) *
            ENNReal.ofReal ((1 + ε * t) ^ (-(3 / 2) : ℝ)) := fun t ht => by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact (H.r₀_bounds u0 ht hX hX2).1
        refine (setLIntegral_mono' measurableSet_Ici h1).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul_right (time_int hε (by norm_num : (1 : ℝ) < 3 / 2)) _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        field_simp
        norm_num }

end SPar

end SlowPair

/-! ### The two waves of a state -/

open WaveAux in
/-- For all times after a short time before zero the third wave is almost constant for `y ≤ 0`. -/
private lemma near3 {b xm xR ε K₂ : ℝ} (hb : 1 ≤ b) (h0 : 0 < xm) (hm : xm ≤ xR) (hR : xR ≤ b) (hε : ε ∈ Ioc (0 : ℝ) 1) (hK : 1 ≤ K₂)
    {t : ℝ} (ht : t > -(1 / (2 * b ^ 2))) {y : ℝ} (hy : y ≤ 0) :
    burgersFlow (waveDatum xm xR ε (-K₂)) t y - xm ≤ 2 * b / K₂ := by
  have hK0 : 0 < K₂ := by linarith
  have hb0 : 0 < b := by linarith
  rcases hm.eq_or_lt with rfl | hlt
  · rw [waveDatum_const, flow_const]; simp; positivity
  have h := waveDatum_data hlt hε.1 (-K₂)
  rw [flow_eq]
  set d := waveDatum xm xR ε (-K₂) with hd
  set e := ε * (xR - xm) with he
  set z := Slow.burgersFoot d t y with hz
  have hfoot : z + t * d z = y := Slow.burgers_shift_foot h t y
  have hbd := h.bounds z
  have hβ0 : 0 < xR - xm := sub_pos.2 hlt
  have heb : e ≤ b := by
    rw [he]
    calc ε * (xR - xm) ≤ 1 * b := mul_le_mul hε.2 (by linarith) hβ0.le zero_le_one
      _ = b := one_mul b
  have he0 : 0 < e := by have := hε.1; positivity
  have hzz : z ≤ 1 / (2 * b) := by
    have h1 : -(t * d z) ≤ 1 / (2 * b ^ 2) * b := by
      have h2 : -t ≤ 1 / (2 * b ^ 2) := by linarith
      calc -(t * d z) = -t * d z := by ring
        _ ≤ 1 / (2 * b ^ 2) * d z := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 1 / (2 * b ^ 2) * b = 1 / (2 * b) := by field_simp
    linarith
  have hez : e * z ≤ 1 / 2 := by
    calc e * z ≤ e * (1 / (2 * b)) := mul_le_mul_of_nonneg_left hzz he0.le
      _ ≤ b * (1 / (2 * b)) := mul_le_mul_of_nonneg_right heb (by positivity)
      _ = 1 / 2 := by field_simp
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hpi := Real.pi_pos
  change d z - xm ≤ _
  have e1 : d z - xm = (xR - xm) / Real.pi * (Real.pi / 2 - Real.arctan (-(e * z + -K₂))) := by
    rw [Real.arctan_neg]
    change (xm + xR) / 2 + (xR - xm) / Real.pi * Real.arctan (e * z + -K₂) - xm = _
    generalize Real.arctan (e * z + -K₂) = X
    field_simp; ring
  rw [e1]
  calc _ ≤ b * (1 / (K₂ / 2)) := by
        refine mul_le_mul ((div_le_self hβ0.le hpi1).trans (by linarith)) (arctan_far (by positivity) (by linarith)) ?_ hb0.le
        linarith [Real.arctan_lt_pi_div_two (-(e * z + -K₂))]
    _ = _ := by field_simp

open WaveAux in
private lemma near1 {b xm xL ε K₂ : ℝ} (hb : 1 ≤ b) (h0 : 0 < xm) (hm : xm ≤ xL) (hL : xL ≤ b) (hε : ε ∈ Ioc (0 : ℝ) 1) (hK : 1 ≤ K₂)
    {t : ℝ} (ht : t > -(1 / (2 * b ^ 2))) {y : ℝ} (hy : 0 ≤ y) :
    -xm - burgersFlow (waveDatum (-xL) (-xm) ε K₂) t y ≤ 2 * b / K₂ := by
  have hK0 : 0 < K₂ := by linarith
  have hb0 : 0 < b := by linarith
  rcases hm.eq_or_lt with rfl | hlt
  · rw [waveDatum_const, flow_const]; simp; positivity
  have h := waveDatum_data (neg_lt_neg hlt) hε.1 K₂
  rw [flow_eq]
  set d := waveDatum (-xL) (-xm) ε K₂ with hd
  set e := ε * (-xm - -xL) with he
  set z := Slow.burgersFoot d t y with hz
  have hfoot : z + t * d z = y := Slow.burgers_shift_foot h t y
  have hbd := h.bounds z
  have hβ0 : 0 < -xm - -xL := by linarith
  have heb : e ≤ b := by
    rw [he]
    calc ε * (-xm - -xL) ≤ 1 * b := mul_le_mul hε.2 (by linarith) hβ0.le zero_le_one
      _ = b := one_mul b
  have he0 : 0 < e := by have := hε.1; positivity
  have hzz : -(1 / (2 * b)) ≤ z := by
    have h1 : t * d z ≤ 1 / (2 * b ^ 2) * b := by
      have h2 : -t ≤ 1 / (2 * b ^ 2) := by linarith
      calc t * d z = -t * -d z := by ring
        _ ≤ 1 / (2 * b ^ 2) * -d z := mul_le_mul_of_nonneg_right h2 (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h3 : 1 / (2 * b ^ 2) * b = 1 / (2 * b) := by field_simp
    linarith
  have hez : -(1 / 2) ≤ e * z := by
    have h4 : e * -z ≤ 1 / 2 := by
      calc e * -z ≤ e * (1 / (2 * b)) := mul_le_mul_of_nonneg_left (by linarith) he0.le
        _ ≤ b * (1 / (2 * b)) := mul_le_mul_of_nonneg_right heb (by positivity)
        _ = 1 / 2 := by field_simp
    linarith
  have hpi1 : 1 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hpi := Real.pi_pos
  change -xm - d z ≤ _
  have e1 : -xm - d z = (-xm - -xL) / Real.pi * (Real.pi / 2 - Real.arctan (e * z + K₂)) := by
    change -xm - ((-xL + -xm) / 2 + (-xm - -xL) / Real.pi * Real.arctan (e * z + K₂)) = _
    generalize Real.arctan (e * z + K₂) = X
    field_simp; ring
  rw [e1]
  calc _ ≤ b * (1 / (K₂ / 2)) := by
        refine mul_le_mul ((div_le_self hβ0.le hpi1).trans (by linarith)) (arctan_far (by positivity) (by linarith)) ?_ hb0.le
        linarith [Real.arctan_lt_pi_div_two (e * z + K₂)]
    _ = _ := by field_simp

/-- A larger denominator. -/
private lemma far_mono {β K₂ ε Ca t s : ℝ} (hβ : 0 ≤ β) (hK : 1 ≤ K₂) (hε : 0 < ε) (hCa : 0 ≤ Ca) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    Ca * β / (K₂ + ε * β * (s + t)) ≤ Ca * (β / (K₂ + ε * β * t)) ∧
      Ca * ε * β ^ 2 / (K₂ + ε * β * (s + t)) ^ 2 ≤ Ca * ε * (β / (K₂ + ε * β * t)) ^ 2 := by
  have h1 : 0 < K₂ + ε * β * t := by have : 0 ≤ ε * β * t := by positivity
                                     linarith
  have h2 : K₂ + ε * β * t ≤ K₂ + ε * β * (s + t) := by
    have : 0 ≤ ε * β * s := by positivity
    nlinarith
  constructor
  · rw [mul_div_assoc]; gcongr
  · rw [div_pow, ← mul_div_assoc]; gcongr

open WaveAux in
/-- The two waves of a state satisfy all that is used. The constants depend only on the box. -/
theorem exists_slowPair {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C Ca a b a' b' N : ℝ, ∃ Ks ≥ (1 : ℝ), 1 ≤ N ∧ 1 ≤ b ∧ 1 ≤ C ∧ 1 ≤ Ca ∧
      ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B → ∀ K₂ ≥ (1 : ℝ),
        ∀ ε ∈ Ioc (0 : ℝ) 1, 0 < massK L ∧ 0 < massK L * midSound L R ^ 4 ∧ |L.u + 3 * L.sound - 3 * midSound L R| ≤ B + 6 * N ∧
          (massWave L R 0).u = L.u + 3 * L.sound - 3 * midSound L R ∧
          (∀ t ≥ 0, |(smoothWave L R K₂ ε).u t 0 - (L.u + 3 * L.sound - 3 * midSound L R)| ≤ 12 * N * Ca * b / (1 + ε * t)) ∧
          (Ks ≤ K₂ → ∃ (δ : ℝ) (p₁ q₁ p₃ q₃ : ℝ → ℝ → ℝ), SlowPair.SPar C Ca ε δ K₂ a b a' b' N (massK L) (massK L * L.sound ^ 4)
            (massK L * midSound L R ^ 4) (massK L * R.sound ^ 4) (firstW L R K₂ ε) p₁ q₁ (thirdW L R K₂ ε) p₃ q₃) := by
  obtain ⟨a, b, ha, ha1, hb1, hbounds⟩ := state_bounds hm hB
  have hab : a ≤ b := ha1.trans hb1
  obtain ⟨a', b', N, ha', ha'1, hb'1, hN, hFB⟩ := exists_FB ha hab
  obtain ⟨C, hC, hW⟩ := slow_wave (B₀ := b) (by linarith)
  obtain ⟨C₃, hC₃, hA3⟩ := third_apart ha (B₀ := b) (by linarith)
  obtain ⟨C₁, hC₁, hA1⟩ := first_apart ha (B₀ := b) (by linarith)
  have hN0 : 0 < N := by linarith
  have hb0 : 0 < b := by linarith
  set Ca := C₁ + C₃ with hCa
  have hCa1 : 1 ≤ Ca := by linarith
  have hCa0 : 0 < Ca := by linarith
  have hKs : 1 ≤ 4 * N * b / a' := by
    rw [le_div_iff₀ ha']
    have : 1 ≤ N * b := one_le_mul_of_one_le_of_one_le hN hb1
    linarith
  refine ⟨C, Ca, a, b, a', b', N, 4 * N * b / a', hKs, hN, hb1, hC, hCa1, ?_⟩
  intro L R hLR hL hR hMid K₂ hK₂ ε hε
  obtain ⟨hk, hxm, hxL, hxR⟩ := hbounds L R hLR hL hR hMid
  have ek : massK L = L.ρ / L.sound ^ 3 := rfl
  rw [← ek] at hk hxm hxL hxR
  have k0 : 0 < massK L := lt_of_lt_of_le ha hk.1
  have cm0 := hLR.noVacuum
  have cL0 : 0 < L.sound := lt_of_lt_of_le cm0 hLR.first
  set k := massK L with hkd
  set xm := k * midSound L R ^ 4 with hxmd
  set xL := k * L.sound ^ 4 with hxLd
  set xR := k * R.sound ^ 4 with hxRd
  set u0 := L.u + 3 * L.sound - 3 * midSound L R with hu0
  have mL : xm ≤ xL := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cm0.le hLR.first 4) k0.le
  have mR : xm ≤ xR := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cm0.le hLR.third 4) k0.le
  have xm0 : 0 < xm := lt_of_lt_of_le ha hxm
  have hfb := hFB k hk
  have hu : |u0| ≤ B + 6 * N := by
    have s1 := hfb.S_hi xL ⟨hxm.trans mL, hxL⟩
    have s3 := hfb.S_hi xm ⟨hxm, mL.trans hxL⟩
    rw [hxLd, fS_mass k0 cL0] at s1
    rw [hxmd, fS_mass k0 cm0] at s3
    have s2 := hL.2.2.1
    rw [abs_le] at s1 s2 s3 ⊢
    constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2]
  have hmid : (massWave L R 0).u = u0 := by
    obtain ⟨h1, -⟩ := massWave_eq hLR (k := k) (xm := xm) (xL := xL) (xR := xR) rfl rfl rfl rfl 0
    have hmW : massWave L R 0 = mW L R 0 := rfl
    rw [hmW, h1, neg_clamp mL, neg_zero, clamp_left xm0.le, clamp_left xm0.le]
    show -3 * fS k xm + 3 * fS k xm + u0 = u0
    ring
  have hε0 := hε.1
  -- the bounds (9.6)
  have hβ3 : 0 ≤ xR - xm := by linarith
  have hβ1 : 0 ≤ xL - xm := by linarith
  have far3 : ∀ t ≥ 0, ∀ y ≤ 0, thirdW L R K₂ ε t y - xm ≤ Ca * ((xR - xm) / (K₂ + ε * (xR - xm) * t)) ∧
      deriv (thirdW L R K₂ ε t) y ≤ Ca * ε * ((xR - xm) / (K₂ + ε * (xR - xm) * t)) ^ 2 := by
    intro t ht y hy
    obtain ⟨g1, g2⟩ := hA3 xm xR ε K₂ hxm mR (by linarith) hε hK₂ t ht y hy
    obtain ⟨f1, f2⟩ := far_mono (K₂ := K₂) (Ca := C₃) hβ3 hK₂ hε0 (by linarith) ht (abs_nonneg y)
    have hD : 0 ≤ (xR - xm) / (K₂ + ε * (xR - xm) * t) := by positivity
    exact ⟨(g1.trans f1).trans (mul_le_mul_of_nonneg_right (by linarith) hD),
      (g2.trans f2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hε0.le) (by positivity))⟩
  have far1 : ∀ t ≥ 0, ∀ y ≥ 0, -xm - firstW L R K₂ ε t y ≤ Ca * ((xL - xm) / (K₂ + ε * (xL - xm) * t)) ∧
      deriv (firstW L R K₂ ε t) y ≤ Ca * ε * ((xL - xm) / (K₂ + ε * (xL - xm) * t)) ^ 2 := by
    intro t ht y hy
    obtain ⟨g1, g2⟩ := hA1 (-xL) (-xm) ε K₂ (by linarith) (by linarith) (by linarith) hε hK₂ t ht y hy
    rw [show -xm - -xL = xL - xm by ring] at g1 g2
    obtain ⟨f1, f2⟩ := far_mono (K₂ := K₂) (Ca := C₁) hβ1 hK₂ hε0 (by linarith) ht (abs_nonneg y)
    have hD : 0 ≤ (xL - xm) / (K₂ + ε * (xL - xm) * t) := by positivity
    exact ⟨(g1.trans f1).trans (mul_le_mul_of_nonneg_right (by linarith) hD),
      (g2.trans f2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hε0.le) (by positivity))⟩
  obtain ⟨δ₁, hδ₁, p₁, q₁, W1⟩ := hW (-xL) (-xm) ε K₂ (by linarith) (by linarith) hε
  obtain ⟨δ₃, hδ₃, p₃, q₃, W3⟩ := hW xm xR ε (-K₂) mR (by linarith) hε
  have hm1 : ∀ t > -δ₁, ∀ y, -firstW L R K₂ ε t y ∈ Icc a b := fun t ht y => by
    have g1 : firstW L R K₂ ε t y ≤ -xm := W1.hi t ht y
    have g2 : -xL ≤ firstW L R K₂ ε t y := W1.lo t ht y
    exact ⟨by linarith, by linarith⟩
  have hm3 : ∀ t > -δ₃, ∀ y, thirdW L R K₂ ε t y ∈ Icc a b := fun t ht y => by
    have g1 : thirdW L R K₂ ε t y ≤ xR := W3.hi t ht y
    have g2 : xm ≤ thirdW L R K₂ ε t y := W3.lo t ht y
    exact ⟨by linarith, by linarith⟩
  refine ⟨k0, xm0, hu, hmid, fun t ht => ?_, fun hKK => ?_⟩
  · -- the velocity at `y = 0`
    have ht' : (0 : ℝ) ≤ t := ht
    have hs : 0 ≤ ε * t := by positivity
    have g1 := (far1 t ht 0 le_rfl).1
    have g3 := (far3 t ht 0 le_rfl).1
    have num : ∀ β : ℝ, 0 ≤ β → β ≤ b → β / (K₂ + ε * β * t) ≤ 2 * b / (1 + ε * t) := by
      intro β h0 h1
      have h2 : 0 ≤ β * (ε * t) := by positivity
      have h3 : ε * β * t = β * (ε * t) := by ring
      rw [h3, div_le_div_iff₀ (by linarith) (by linarith)]
      have e1 : β * 1 ≤ b * K₂ := mul_le_mul h1 hK₂ zero_le_one hb0.le
      have e2 : β * (ε * t) ≤ b * (β * (ε * t)) := le_mul_of_one_le_left h2 hb1
      nlinarith
    have n1 := num _ hβ1 (by linarith)
    have n3 := num _ hβ3 (by linarith)
    have hS : ∀ x ∈ Icc a b, HasDerivAt (fS k) (fS1 k x) x := fun x hx => fS_deriv k (lt_of_lt_of_le ha hx.1)
    have mm : xm ∈ Icc a b := ⟨hxm, mL.trans hxL⟩
    have l1 := lip_of_deriv hS hfb.S1_hi (hm1 t (by linarith) 0) mm
    have l3 := lip_of_deriv hS hfb.S1_hi (hm3 t (by linarith) 0) mm
    have v3 : 0 ≤ thirdW L R K₂ ε t 0 - xm := by have := W3.lo t (by linarith) 0; exact sub_nonneg.2 this
    have v1 : 0 ≤ -firstW L R K₂ ε t 0 - xm := by
      have : firstW L R K₂ ε t 0 ≤ -xm := W1.hi t (by linarith) 0
      linarith
    rw [abs_of_nonneg v1] at l1
    rw [abs_of_nonneg v3] at l3
    have eu : (smoothWave L R K₂ ε).u t 0 - u0 =
        -3 * (fS k (-firstW L R K₂ ε t 0) - fS k xm) + 3 * (fS k (thirdW L R K₂ ε t 0) - fS k xm) := by
      change -3 * fS k (-firstW L R K₂ ε t 0) + 3 * fS k (thirdW L R K₂ ε t 0) + u0 - u0 = _
      ring
    rw [eu]
    have b1 : N * (-firstW L R K₂ ε t 0 - xm) ≤ N * (Ca * (2 * b / (1 + ε * t))) := by
      refine mul_le_mul_of_nonneg_left ?_ hN0.le
      have := mul_le_mul_of_nonneg_left n1 hCa0.le
      linarith
    have b3 : N * (thirdW L R K₂ ε t 0 - xm) ≤ N * (Ca * (2 * b / (1 + ε * t))) := by
      refine mul_le_mul_of_nonneg_left ?_ hN0.le
      have := mul_le_mul_of_nonneg_left n3 hCa0.le
      linarith
    have e12 : 12 * N * Ca * b / (1 + ε * t) = 6 * (N * (Ca * (2 * b / (1 + ε * t)))) := by ring
    rw [e12]
    rw [abs_le] at l1 l3 ⊢
    constructor <;> linarith [l1.1, l1.2, l3.1, l3.2]
  · set δ := min (min δ₁ δ₃) (1 / (2 * b ^ 2)) with hδ
    have hδ0 : 0 < δ := lt_min (lt_min hδ₁ hδ₃) (by positivity)
    have hd1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hd3 : δ ≤ δ₃ := (min_le_left _ _).trans (min_le_right _ _)
    have hdb : δ ≤ 1 / (2 * b ^ 2) := min_le_right _ _
    have W1' := SlowPair.SlowWave.mono W1 hd1
    have W3' := SlowPair.SlowWave.mono W3 hd3
    refine ⟨δ, p₁, q₁, p₃, q₃, ?_⟩
    have hsmall : N * (2 * b / K₂) ≤ a' / 2 := by
      have hK0 : 0 < K₂ := by linarith
      rw [div_le_iff₀ ha'] at hKK
      rw [← mul_div_assoc, div_le_iff₀ hK0]
      nlinarith
    exact
      { hδ := hδ0, hε := hε, hC := hC, hCa := hCa1, hK := hK₂, ha := ha, ha1 := ha1, hb := hb1, ha' := ha', hb' := hb'1, hN := hN
        hk := hk, hL := hxL, hR := hxR, hm := hxm, mL := mL, mR := mR, fb := hfb, W1 := W1', W3 := W3'
        box := by
          intro t ht y
          have m1 := hm1 t (by linarith) y
          have m3 := hm3 t (by linarith) y
          have mm : xm ∈ Icc a b := ⟨hxm, mL.trans hxL⟩
          have hT : ∀ x ∈ Icc a b, HasDerivAt (fT k) (fT1 k x) x := fun x hx => fT_deriv k (lt_of_lt_of_le ha hx.1)
          have a1 := hfb.T_lo _ m1
          have a2 := hfb.T_hi _ m1
          have a3 := hfb.T_lo _ m3
          have a4 := hfb.T_hi _ m3
          change 1 * fT k (-firstW L R K₂ ε t y) + 1 * fT k (thirdW L R K₂ ε t y) + -fT k xm ∈ Icc a' b'
          rcases le_total y 0 with hy | hy
          · have l3 := lip_of_deriv hT hfb.T1_hi m3 mm
            have v3 : 0 ≤ thirdW L R K₂ ε t y - xm := sub_nonneg.2 (W3.lo t (by linarith) y)
            rw [abs_of_nonneg v3] at l3
            have n3 : thirdW L R K₂ ε t y - xm ≤ 2 * b / K₂ := near3 hb1 xm0 mR hxR hε hK₂ (by linarith) hy
            have l3' := (l3.trans (mul_le_mul_of_nonneg_left n3 hN0.le)).trans hsmall
            rw [abs_le] at l3'
            constructor <;> linarith [l3'.1, l3'.2]
          · have l1 := lip_of_deriv hT hfb.T1_hi m1 mm
            have v1 : 0 ≤ -firstW L R K₂ ε t y - xm := by
              have : firstW L R K₂ ε t y ≤ -xm := W1.hi t (by linarith) y
              linarith
            rw [abs_of_nonneg v1] at l1
            have n1 : -xm - firstW L R K₂ ε t y ≤ 2 * b / K₂ := near1 hb1 xm0 mL hxL hε hK₂ (by linarith) hy
            have l1' := (l1.trans (mul_le_mul_of_nonneg_left (by linarith) hN0.le)).trans hsmall
            rw [abs_le] at l1'
            constructor <;> linarith [l1'.1, l1'.2]
        far3 := fun t ht y hy => by
          have e : p₃ t y = deriv (thirdW L R K₂ ε t) y := (W3.d2.hy t (by linarith [show (0 : ℝ) ≤ t from ht]) y).deriv.symm
          rw [e]; exact far3 t ht y hy
        far1 := fun t ht y hy => by
          have e : p₁ t y = deriv (firstW L R K₂ ε t) y := (W1.d2.hy t (by linarith [show (0 : ℝ) ≤ t from ht]) y).deriv.symm
          rw [e]; exact far1 t ht y hy }

/-! ### Both waves -/

/-- **Lemma 9.1**, together with the sentence after the definition of an admissible reference in Section 9.3. The list, `K_*` and the
constant `C` depend only on the box with the states of the waves, and not on `K₂`, `ε` or the strengths. The bounds (9.2), (9.3) and
(9.4) are the fields of `IsAdmRef` and `RefH1`, where the integral of `sup |𝗋₀|` is at most `C K₂^{-1/2}`. -/
theorem smooth_wave_admissible {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ c : RefList, c.Good ∧ ∃ Ks ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B →
      R.InBox m B → (midState L R).InBox m B → ∀ K₂ ≥ Ks, ∀ ε ∈ Ioc (0 : ℝ) 1,
        IsAdmRef c (C * K₂ ^ (-(1 / 2) : ℝ)) ε (Ici 0) (smoothWave L R K₂ ε) ∧
          RefH1 c.C ε (Ici 0) (smoothWave L R K₂ ε) := by
  obtain ⟨C, Ca, a, b, a', b', N, Ks, hKs, hN, hb, hC, hCa, H⟩ := exists_slowPair hm hB
  have hM : 1 ≤ 2 * N ^ 3 * SlowPair.cM₁ C Ca b := by
    unfold SlowPair.cM₁
    have h1 : 1 ≤ N ^ 3 := one_le_pow₀ hN
    have h2 : 1 ≤ Ca * b ^ 3 := one_le_mul_of_one_le_of_one_le hCa (one_le_pow₀ hb)
    have h3 : 0 ≤ C * Ca * b := by positivity
    have h4 : 1 ≤ 4 * C * Ca * b + 4 * Ca * b ^ 3 := by linarith
    have := one_le_mul_of_one_le_of_one_le h1 h4
    linarith
  by_cases hne : ∃ L R : State, RarefactionConnected L R ∧ L.InBox m B ∧ R.InBox m B ∧ (midState L R).InBox m B
  · refine ⟨SlowPair.pairList C Ca b a' b' N (B + 6 * N), ?_, Ks, hKs, 2 * N ^ 3 * SlowPair.cM₁ C Ca b, hM, ?_⟩
    · obtain ⟨L, R, h1, h2, h3, h4⟩ := hne
      obtain ⟨-, -, hu, -, -, hp⟩ := H L R h1 h2 h3 h4 Ks hKs 1 ⟨one_pos, le_rfl⟩
      obtain ⟨δ, p₁, q₁, p₃, q₃, P⟩ := hp le_rfl
      exact (P.admissible hu).1
    · intro L R h1 h2 h3 h4 K₂ hK₂ ε hε
      obtain ⟨-, -, hu, -, -, hp⟩ := H L R h1 h2 h3 h4 K₂ (hKs.trans hK₂) ε hε
      obtain ⟨δ, p₁, q₁, p₃, q₃, P⟩ := hp hK₂
      exact (P.admissible hu).2
  · refine ⟨⟨1, 1, 1, 1, fun _ => 0⟩, ⟨one_pos, le_rfl, le_rfl, one_pos, le_rfl, le_rfl, fun _ => le_rfl⟩, 1, le_rfl, 1, le_rfl, ?_⟩
    exact fun L R h1 h2 h3 h4 => absurd ⟨L, R, h1, h2, h3, h4⟩ hne

/-- The velocity of the smooth wave at `y = 0` is close to the one of the state in the middle, by (9.6) for both waves. This is used
in Section 11.2. -/
theorem smooth_wave_mid {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      ∀ K₂ ≥ (1 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ t ≥ 0,
        |(smoothWave L R K₂ ε).u t 0 - (massWave L R 0).u| ≤ C / (1 + ε * t) := by
  obtain ⟨C, Ca, a, b, a', b', N, Ks, hKs, hN, hb, hC, hCa, H⟩ := exists_slowPair hm hB
  refine ⟨12 * N * Ca * b, ?_, ?_⟩
  · have := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN hCa) hb
    linarith
  · intro L R h1 h2 h3 h4 K₂ hK₂ ε hε t ht
    obtain ⟨-, -, -, hmid, hu, -⟩ := H L R h1 h2 h3 h4 K₂ hK₂ ε hε
    rw [hmid]
    exact hu t ht

end GasFollowsEuler
