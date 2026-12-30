-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.ExpandingFlowAuxF

public import GasFollowsEuler.Steps.CenteredWave

@[expose] public section

/-!
# The flow turns into rarefaction waves: the comparison in the mass coordinate
-/

namespace GasFollowsEuler.XFlow

open MeasureTheory Set Filter

open scoped ENNReal Topology NNReal

/-- The state with the speed of sound `c` on the isentrope with the constant `K₀`. -/
noncomputable def stC (K₀ c u : ℝ) : State := ⟨K₀ * c ^ 3, u, 3 / 5 * c ^ 2⟩

/-- The states at the two ends. -/
structure Ends (K₀ L : ℝ) (r s : ℝ → ℝ → ℝ) (A B : State) : Prop where
  cA : 0 < A.sound
  cB : 0 < B.sound
  hA : A = stC K₀ A.sound A.u
  hB : B = stC K₀ B.sound B.u
  rA : r 0 (-L) = A.u + 3 * A.sound
  sA : s 0 (-L) = A.u - 3 * A.sound
  rB : r 0 L = B.u + 3 * B.sound
  sB : s 0 L = B.u - 3 * B.sound

theorem stateDist_triangle (S S' S'' : State) : stateDist S S'' ≤ stateDist S S' + stateDist S' S'' := by
  unfold stateDist
  have h1 := abs_sub_le S.ρ S'.ρ S''.ρ
  have h2 := abs_sub_le S.u S'.u S''.u
  have h3 := abs_sub_le S.θ S'.θ S''.θ
  linarith

theorem stateDist_stC {K₀ b c c' u u' : ℝ} (hK : 0 ≤ K₀) (hc : 0 ≤ c) (hc' : 0 ≤ c') (hb : c ≤ b) (hb' : c' ≤ b)
    (hu : |u - u'| ≤ 3 * |c - c'|) :
    stateDist (stC K₀ c u) (stC K₀ c' u') ≤ (3 * K₀ * b ^ 2 + 3 + 6 / 5 * b) * |c - c'| := by
  have hb0 : 0 ≤ b := hc.trans hb
  have h1 : |K₀ * c ^ 3 - K₀ * c' ^ 3| ≤ 3 * K₀ * b ^ 2 * |c - c'| := by
    have e : K₀ * c ^ 3 - K₀ * c' ^ 3 = K₀ * (c ^ 2 + c * c' + c' ^ 2) * (c - c') := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    have : c ^ 2 + c * c' + c' ^ 2 ≤ 3 * b ^ 2 := by
      have a1 : c ^ 2 ≤ b ^ 2 := by gcongr
      have a2 : c' ^ 2 ≤ b ^ 2 := by gcongr
      have a3 : c * c' ≤ b * b := by gcongr
      nlinarith
    calc K₀ * (c ^ 2 + c * c' + c' ^ 2) * |c - c'| ≤ K₀ * (3 * b ^ 2) * |c - c'| := by gcongr
      _ = _ := by ring
  have h2 : |3 / 5 * c ^ 2 - 3 / 5 * c' ^ 2| ≤ 6 / 5 * b * |c - c'| := by
    have e : 3 / 5 * c ^ 2 - 3 / 5 * c' ^ 2 = 3 / 5 * (c + c') * (c - c') := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    calc 3 / 5 * (c + c') * |c - c'| ≤ 3 / 5 * (b + b) * |c - c'| := by gcongr
      _ = _ := by ring
  simp only [stateDist, stC]
  linarith

section

variable {F : ℝ → ℝ} {c₀ V K₀ a b L δ : ℝ} {r s : ℝ → ℝ → ℝ} {A B : State}

theorem Ends.midSound_eq (e : Ends K₀ L r s A B) : midSound A B = (r 0 (-L) - s 0 L) / 6 := by
  rw [e.rA, e.sB, midSound]; ring

/-- The speed of sound of the flow and of the centered wave on the right side. -/
theorem ExpSol.late_c (h : ExpSol F c₀ V K₀ a b L δ r s) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ sepTime c₀ L, ∀ y ≥ 0,
    |(r t y - s 0 L) / 6 - max ((r 0 (-L) - s 0 L) / 6) (min ((r 0 L - s 0 L) / 6) ((max 0 (y / t) / K₀) ^ (1 / 4 : ℝ)))| ≤
      C / t := by
  set T := sepTime c₀ L with hT
  have hT1 : 1 ≤ T := h.sepTime_ge
  have hT0 : 0 ≤ T := by linarith
  have hV0 := h.speed.V_pos
  have hL0 := h.L_nonneg
  have ha := h.a_pos
  have hK := h.K_pos
  set M : ℝ := L + V * T with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨(M + T * V) / (K₀ * a ^ 3), by positivity, fun t ht y hy => ?_⟩
  have ht0 : 0 < t := by linarith
  obtain ⟨z, hz⟩ := h.late_surj hT0 ht y
  have hr : r t y = r T z := by rw [← hz]; exact h.late_lines le_rfl ht z
  set x : ℝ := (max 0 (y / t) / K₀) ^ (1 / 4 : ℝ) with hx
  have hη0 : 0 ≤ y / t := by positivity
  have hx0 : 0 ≤ x := by positivity
  have hx4 : K₀ * x ^ 4 = y / t := by
    rw [hx, max_eq_right hη0, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    field_simp
  set c : ℝ := (r t y - s 0 L) / 6 with hc
  have hcab : c ∈ Ioo a b := h.range_t ht0.le le_rfl y L
  set mid : ℝ := (r 0 (-L) - s 0 L) / 6 with hmid
  set cR : ℝ := (r 0 L - s 0 L) / 6 with hcR
  have hm0 : a < mid := (h.range (-L) L).1
  have hrange : mid ≤ c ∧ c ≤ cR := by
    have h1 : r 0 (-L) ≤ r t y := by
      have := h.monotone_r ht0.le (min_le_left y (c₀ * t - L))
      rwa [h.left_r ht0.le (min_le_right _ _)] at this
    have h2 : r t y ≤ r 0 L := by
      have := h.monotone_r ht0.le (le_max_left y (L + V * t))
      rwa [h.right_r ht0.le (le_max_right _ _)] at this
    constructor
    · rw [hmid, hc]; linarith
    · rw [hcR, hc]; linarith
  have hφ : lateDatum F T (s 0 L) r z = K₀ * c ^ 4 := by
    rw [lateDatum, ← hr, ← hc]; exact h.law c hcab
  have hφV : K₀ * c ^ 4 ≤ V := by rw [← hφ]; exact h.speed.upper _
  have hφ0 : 0 ≤ K₀ * c ^ 4 := by positivity
  rw [hφ] at hz
  have hdiff : t * (K₀ * c ^ 4 - K₀ * x ^ 4) = T * (K₀ * c ^ 4) - z := by
    rw [hx4]; field_simp; linarith
  have hKa : 0 < K₀ * a ^ 3 := by positivity
  -- from the fourth powers to the numbers
  have hpow : ∀ p q : ℝ, 0 ≤ p → 0 ≤ q → a ≤ max p q → p ≤ q → a ^ 3 * (q - p) ≤ q ^ 4 - p ^ 4 := by
    intro p q hp hq hm hpq
    rw [max_eq_right hpq] at hm
    have e : q ^ 4 - p ^ 4 = (q ^ 3 + q ^ 2 * p + q * p ^ 2 + p ^ 3) * (q - p) := by ring
    rw [e]
    have : a ^ 3 ≤ q ^ 3 := by gcongr
    have h2 : 0 ≤ q ^ 2 * p + q * p ^ 2 + p ^ 3 := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  set c₃ : ℝ := max mid (min cR x) with hc₃
  have key : ∀ d : ℝ, (K₀ * a ^ 3) * d * t ≤ M + T * V → d ≤ (M + T * V) / (K₀ * a ^ 3) / t := by
    intro d hd
    rw [le_div_iff₀ ht0, le_div_iff₀ hKa]; linarith
  rw [abs_le]
  constructor
  · -- `c₃ - c`
    rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add']
    apply key
    rcases le_total z M with hzM | hzM
    · rcases le_total x c with hxc | hxc
      · have : c₃ ≤ c := max_le hrange.1 ((min_le_right _ _).trans hxc)
        have h1 : K₀ * a ^ 3 * (c₃ - c) * t ≤ 0 := by
          have : 0 ≤ K₀ * a ^ 3 * (c - c₃) * t := by
            have : 0 ≤ c - c₃ := by linarith
            positivity
          linarith
        have : 0 ≤ M + T * V := by positivity
        linarith
      · have h1 : c₃ ≤ x := max_le (hrange.1.trans hxc) (min_le_right _ _)
        have h2 := hpow c x (ha.trans hcab.1).le hx0 (hcab.1.le.trans (le_max_left _ _)) hxc
        have h3 : K₀ * a ^ 3 * (c₃ - c) * t ≤ t * (K₀ * x ^ 4 - K₀ * c ^ 4) := by
          calc K₀ * a ^ 3 * (c₃ - c) * t = K₀ * t * (a ^ 3 * (c₃ - c)) := by ring
            _ ≤ K₀ * t * (a ^ 3 * (x - c)) := by gcongr
            _ ≤ K₀ * t * (x ^ 4 - c ^ 4) := by gcongr
            _ = _ := by ring
        have h4 : 0 ≤ T * (K₀ * c ^ 4) := by positivity
        have h5 : 0 ≤ T * V := by positivity
        linarith
    · have h1 : c = cR := by
        rw [hc, hr, h.right_r hT0 hzM]
      have h2 : c₃ ≤ c := max_le hrange.1 ((min_le_left _ _).trans h1.ge)
      have h3 : 0 ≤ K₀ * a ^ 3 * (c - c₃) * t := by
        have : 0 ≤ c - c₃ := by linarith
        positivity
      have : 0 ≤ M + T * V := by positivity
      linarith
  · -- `c - c₃`
    apply key
    rcases le_total (-M) z with hzM | hzM
    · rcases le_total c x with hxc | hxc
      · have : c ≤ c₃ := (le_min hrange.2 hxc).trans (le_max_right _ _)
        have h1 : 0 ≤ K₀ * a ^ 3 * (c₃ - c) * t := by
          have : 0 ≤ c₃ - c := by linarith
          positivity
        have : 0 ≤ M + T * V := by positivity
        linarith
      · have h1 : x ≤ c₃ := (le_min (hxc.trans hrange.2) le_rfl).trans (le_max_right _ _)
        have h2 := hpow x c hx0 (ha.trans hcab.1).le (hcab.1.le.trans (le_max_right _ _)) hxc
        have h3 : K₀ * a ^ 3 * (c - c₃) * t ≤ t * (K₀ * c ^ 4 - K₀ * x ^ 4) := by
          calc K₀ * a ^ 3 * (c - c₃) * t = K₀ * t * (a ^ 3 * (c - c₃)) := by ring
            _ ≤ K₀ * t * (a ^ 3 * (c - x)) := by gcongr
            _ ≤ K₀ * t * (c ^ 4 - x ^ 4) := by gcongr
            _ = _ := by ring
        have h4 : T * (K₀ * c ^ 4) ≤ T * V := by gcongr
        linarith
    · have h1 : c = mid := by
        rw [hc, hr, h.left_r hT0 (by
          have := mul_nonneg h.speed.pos.le hT0
          have := mul_nonneg hV0.le hT0
          linarith)]
      have h2 : c ≤ c₃ := h1.le.trans (le_max_left _ _)
      have h3 : 0 ≤ K₀ * a ^ 3 * (c₃ - c) * t := by
        have : 0 ≤ c₃ - c := by linarith
        positivity
      have : 0 ≤ M + T * V := by positivity
      linarith

theorem Ends.k_eq (e : Ends K₀ L r s A B) : A.ρ / A.sound ^ 3 = K₀ := by
  have h1 := congrArg State.ρ e.hA
  simp only [stC] at h1
  rw [h1]
  have := e.cA
  field_simp

theorem Ends.isentropic_eq (e : Ends K₀ L r s A B) (c u : ℝ) : isentropic A c u = stC K₀ c u := by
  have h1 := e.k_eq
  have := e.cA
  simp only [isentropic, stC]
  congr 1
  rw [← h1, div_pow]; ring

/-- The centered wave on the right side. -/
theorem Ends.massWave_right (h : ExpSol F c₀ V K₀ a b L δ r s) (e : Ends K₀ L r s A B) {η : ℝ} (hη : 0 ≤ η) :
    massWave A B η =
      stC K₀ (max ((r 0 (-L) - s 0 L) / 6) (min ((r 0 L - s 0 L) / 6) ((max 0 η / K₀) ^ (1 / 4 : ℝ))))
        (s 0 L + 3 * max ((r 0 (-L) - s 0 L) / 6) (min ((r 0 L - s 0 L) / 6) ((max 0 η / K₀) ^ (1 / 4 : ℝ)))) := by
  have hm := h.a_pos.trans (h.range (-L) L).1
  have h1 : max 0 (-η) = 0 := max_eq_left (by linarith)
  have hB : B.sound = (r 0 L - s 0 L) / 6 := by rw [e.rB, e.sB]; ring
  have hz : ((0 : ℝ) / K₀) ^ (1 / 4 : ℝ) = 0 := by rw [zero_div]; exact Real.zero_rpow (by norm_num)
  simp only [massWave, e.k_eq, e.isentropic_eq, h1, hz, e.midSound_eq, hB]
  rw [min_eq_right e.cA.le, max_eq_left hm.le]
  congr 1
  · ring
  · have := e.rA; linarith

theorem Ends.massWave_left (h : ExpSol F c₀ V K₀ a b L δ r s) (e : Ends K₀ L r s A B) {η : ℝ} (hη : η ≤ 0) :
    massWave A B η =
      stC K₀ (max ((r 0 (-L) - s 0 L) / 6) (min ((r 0 (-L) - s 0 (-L)) / 6) ((max 0 (-η) / K₀) ^ (1 / 4 : ℝ))))
        (r 0 (-L) - 3 * max ((r 0 (-L) - s 0 L) / 6) (min ((r 0 (-L) - s 0 (-L)) / 6) ((max 0 (-η) / K₀) ^ (1 / 4 : ℝ)))) := by
  have hm := h.a_pos.trans (h.range (-L) L).1
  have h1 : max 0 η = 0 := max_eq_left hη
  have hA : A.sound = (r 0 (-L) - s 0 (-L)) / 6 := by rw [e.rA, e.sA]; ring
  have hz : ((0 : ℝ) / K₀) ^ (1 / 4 : ℝ) = 0 := by rw [zero_div]; exact Real.zero_rpow (by norm_num)
  have hB0 := e.cB.le
  simp only [massWave, e.k_eq, e.isentropic_eq, h1, hz, e.midSound_eq]
  rw [min_eq_right hB0, max_eq_left hm.le, hA]
  congr 1
  · ring
  · have := e.rA; linarith

theorem expRef_state (t y : ℝ) :
    (expRef K₀ r s).state t y = stC K₀ ((r t y - s t y) / 6) ((r t y + s t y) / 2) := by
  simp only [Ref.state, expRef, stC, inv_inv]

/-- The flow and the centered wave in the mass coordinate. -/
theorem ExpSol.late_state (h : ExpSol F c₀ V K₀ a b L δ r s) (e : Ends K₀ L r s A B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ≥ sepTime c₀ L, ∀ y, stateDist ((expRef K₀ r s).state t y) (massWave A B (y / t)) ≤ C / t := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := h.late_c
  obtain ⟨C₂, hC₂0, hC₂⟩ := h.mirror.late_c
  have hb0 : 0 ≤ b := (h.a_pos.trans ((h.range 0 0).1.trans (h.range 0 0).2)).le
  have hK := h.K_pos.le
  set K₁ : ℝ := 3 * K₀ * b ^ 2 + 3 + 6 / 5 * b with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨K₁ * (C₁ + C₂), by positivity, fun t ht y => ?_⟩
  have ht1 : 1 ≤ t := h.sepTime_ge.trans ht
  have ht0 : 0 < t := by linarith
  have hsep := h.sepTime_mul ht
  have hL0 := h.L_nonneg
  have hmid := h.range (-L) L
  rw [expRef_state]
  have hcab := h.range_t ht0.le ht0.le y y
  rcases le_total 0 y with hy | hy
  · have hs : s t y = s 0 L := h.right_s ht0.le (by linarith)
    have h1 := hC₁ t ht y hy
    rw [Ends.massWave_right h e (by positivity), hs]
    rw [hs] at hcab
    refine (stateDist_stC (b := b) hK (h.a_pos.trans hcab.1).le ?_ hcab.2.le ?_ ?_).trans ?_
    · exact (h.a_pos.trans hmid.1).le.trans (le_max_left _ _)
    · exact max_le hmid.2.le ((min_le_left _ _).trans (h.range L L).2.le)
    · rw [show (r t y + s 0 L) / 2 - (s 0 L + 3 * max ((r 0 (-L) - s 0 L) / 6)
        (min ((r 0 L - s 0 L) / 6) ((max 0 (y / t) / K₀) ^ (1 / 4 : ℝ)))) = 3 * ((r t y - s 0 L) / 6 -
        max ((r 0 (-L) - s 0 L) / 6) (min ((r 0 L - s 0 L) / 6) ((max 0 (y / t) / K₀) ^ (1 / 4 : ℝ)))) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    · calc _ ≤ K₁ * (C₁ / t) := by gcongr
        _ ≤ K₁ * ((C₁ + C₂) / t) := by gcongr; linarith
        _ = _ := by ring
  · have hr : r t y = r 0 (-L) := h.left_r ht0.le (by linarith)
    have h1 := hC₂ t ht (-y) (by linarith)
    simp only [neg_neg] at h1
    have e1 : (-s t y - -r 0 (-L)) / 6 = (r 0 (-L) - s t y) / 6 := by ring
    have e2 : (-s 0 L - -r 0 (-L)) / 6 = (r 0 (-L) - s 0 L) / 6 := by ring
    have e3 : (-s 0 (-L) - -r 0 (-L)) / 6 = (r 0 (-L) - s 0 (-L)) / 6 := by ring
    have e4 : -y / t = -(y / t) := by ring
    rw [e1, e2, e3, e4] at h1
    rw [Ends.massWave_left h e (div_nonpos_of_nonpos_of_nonneg hy ht0.le), hr]
    rw [hr] at hcab
    refine (stateDist_stC (b := b) hK (h.a_pos.trans hcab.1).le ?_ hcab.2.le ?_ ?_).trans ?_
    · exact (h.a_pos.trans hmid.1).le.trans (le_max_left _ _)
    · exact max_le hmid.2.le ((min_le_left _ _).trans (h.range (-L) (-L)).2.le)
    · rw [show (r 0 (-L) + s t y) / 2 - (r 0 (-L) - 3 * max ((r 0 (-L) - s 0 L) / 6)
        (min ((r 0 (-L) - s 0 (-L)) / 6) ((max 0 (-(y / t)) / K₀) ^ (1 / 4 : ℝ)))) = -(3 * ((r 0 (-L) - s t y) / 6 -
        max ((r 0 (-L) - s 0 L) / 6) (min ((r 0 (-L) - s 0 (-L)) / 6) ((max 0 (-(y / t)) / K₀) ^ (1 / 4 : ℝ))))) by ring,
        abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    · calc _ ≤ K₁ * (C₂ / t) := by gcongr
        _ ≤ K₁ * ((C₁ + C₂) / t) := by gcongr; linarith
        _ = _ := by ring

end

end GasFollowsEuler.XFlow
