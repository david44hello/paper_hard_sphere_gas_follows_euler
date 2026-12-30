-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoAge

public import GasFollowsEuler.Steps.TwoExpRef

public import GasFollowsEuler.Steps.TwoUnits

public import GasFollowsEuler.Steps.SmoothFlow

public import GasFollowsEuler.Steps.ExpandingMain

import GasFollowsEuler.Steps.StartAux

public import GasFollowsEuler.Steps.TwoDispAux

public import GasFollowsEuler.Steps.MeanFlow

import all GasFollowsEuler.Steps.TwoStart

import Mathlib.Tactic

@[expose] public section

/-!
# The limit to the equations of Euler (Section 11.3, Theorem 1.11)
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The jump and the centered wave do not change if `t` and `x` are multiplied by the same number. -/
theorem agedGas_units {ε : ℝ} (hε : 0 < ε) (L R : State) (t : ℝ) (z : Phase) :
    mfp ε (agedGas L R) t z = agedGas L R t z := by
  by_cases ht : t = 0
  · subst t
    have hx : ε * z.1 < 0 ↔ z.1 < 0 := by
      simpa only [mul_zero] using
        (mul_lt_mul_iff_right₀ hε : ε * z.1 < ε * 0 ↔ z.1 < 0)
    have hx' : ε * z.1 ≤ 0 ↔ z.1 ≤ 0 := by
      simpa only [mul_zero] using
        (mul_le_mul_iff_right₀ hε : ε * z.1 ≤ ε * 0 ↔ z.1 ≤ 0)
    simp [mfp, agedGas, jumpGas, hx, hx']
  · have hx : ε * z.1 / (ε * t) = z.1 / t := by
      field_simp
    simp [mfp, agedGas, waveGas, ht, hε.ne', hx]

private lemma tl_aged_at {ε : ℝ} (hε : 0 < ε) (L R : State) (t : ℝ) :
    mfpAt ε (agedGas L R (ε * t)) = agedGas L R t := by
  funext z
  exact agedGas_units hε L R t z

private lemma tl_aged_zero {ε : ℝ} (hε : 0 < ε) (L R : State) :
    mfpAt ε (agedGas L R 0) = agedGas L R 0 := by
  simpa only [mul_zero] using tl_aged_at hε L R 0

private lemma tl_ent_congr {g g' : Phase → ℝ} (h : g =ᵐ[volume] g') (k : Phase → ℝ) :
    relEnt g k = relEnt g' k := by
  unfold relEnt
  apply lintegral_congr_ae
  filter_upwards [h] with z hz
  simp only [hz]

private lemma tl_ent_zero {ε p : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution ε p 0 (Ici 0) f f₀) (k : Phase → ℝ) :
    relEnt (f 0) k = relEnt f₀ k := by
  apply tl_ent_congr
  apply hf.init <;> simp

private lemma tl_inv_units {ε : ℝ} (hε : 0 < ε) (g : Phase → ℝ) :
    mfpAt ε⁻¹ (mfpAt ε g) = g := by
  funext z
  simp [mfpAt, ← mul_assoc, hε.ne']

private lemma tl_ent_units {ε : ℝ} (hε : 0 < ε) (g k : Phase → ℝ) :
    relEnt (mfpAt ε g) (mfpAt ε k) = ENNReal.ofReal ε⁻¹ * relEnt g k := by
  have h := relEnt_mfpAt (inv_pos.mpr hε) (mfpAt ε g) (mfpAt ε k)
  rw [tl_inv_units hε g, tl_inv_units hε k] at h
  exact h.symm

private lemma tl_ent_units_le {ε h : ℝ} (hε : 0 < ε) {g k : Phase → ℝ}
    (he : relEnt g k ≤ ENNReal.ofReal h) :
    relEnt (mfpAt ε g) (mfpAt ε k) ≤ ENNReal.ofReal (h / ε) := by
  rw [tl_ent_units hε, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)]
  gcongr

private lemma tl_ent_back {ε h C : ℝ} (hε : 0 < ε) {g k : Phase → ℝ}
    (he : relEnt (mfpAt ε g) (mfpAt ε k) ≤ ENNReal.ofReal (C * (h / ε + 1))) :
    relEnt g k ≤ ENNReal.ofReal (C * (h + ε)) := by
  calc
    relEnt g k = ENNReal.ofReal ε * relEnt (mfpAt ε g) (mfpAt ε k) :=
      (relEnt_mfpAt hε g k).symm
    _ ≤ ENNReal.ofReal ε * ENNReal.ofReal (C * (h / ε + 1)) := by gcongr
    _ = ENNReal.ofReal (C * (h + ε)) := by
      rw [← ENNReal.ofReal_mul hε.le]
      congr 1
      field_simp
      <;> ring

private lemma tl_ent_real {g k : Phase → ℝ} (he : relEnt g k < ⊤) :
    ∃ h : ℝ, 0 ≤ h ∧ relEnt g k = ENNReal.ofReal h := by
  exact ⟨(relEnt g k).toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal he.ne).symm⟩

private lemma tl_factor {C h a : ℝ} (hC : 0 ≤ C) (hh : 0 ≤ h) (ha : 0 ≤ a) :
    ENNReal.ofReal C * (ENNReal.ofReal h + ENNReal.ofReal a) =
      ENNReal.ofReal (C * (h + a)) := by
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add hh ha]

private lemma tl_units_time {ε : ℝ} (hε : 0 < ε) (f : ℝ → Phase → ℝ) (t : ℝ) :
    mfp ε f (t / ε) = mfpAt ε (f t) := by
  rw [mfp_eq, mul_div_cancel₀ _ hε.ne']

private lemma tl_aged_time {ε : ℝ} (hε : 0 < ε) (L R : State) (t : ℝ) :
    mfpAt ε (agedGas L R t) = agedGas L R (t / ε) := by
  have h := tl_aged_at hε L R (t / ε)
  rw [mul_div_cancel₀ _ hε.ne'] at h
  exact h

private lemma tl_flow_time {ε : ℝ} (hε : 0 < ε) (U : ℝ → ℝ → State) (t : ℝ) :
    mfpAt ε (flowGas U t) = flowGas (scaleFlow ε U) (t / ε) := by
  rw [← tl_units_time hε, mfp_flowGas]

/-- **Theorem 1.11** for the rarefaction waves, `theorem_1_11_waves` in Theorems.lean. -/
theorem limit_waves (H : CitedInputs) {m B : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ < ⊤ → relEnt f₀ (agedGas L R 0) < ⊤ →
          ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
            ∀ t ≥ 0, relEnt (f t) (agedGas L R t) ≤
              ENNReal.ofReal C * (relEnt f₀ (agedGas L R 0) + ENNReal.ofReal ε) := by
  obtain ⟨C, hC⟩ := age_theorem H (B := B) hm
  refine ⟨max 1 C, ?_⟩
  intro L R hLR hL hR hM p hp ε hε f₀ hf₀ h0 hn he
  have hεp := hε.1
  have hn' : phaseNorm p (mfpAt ε f₀) < ⊤ := by
    rw [phaseNorm_mfpAt hεp]
    exact hn
  have he' : relEnt (mfpAt ε f₀) (agedGas L R 0) < ⊤ := by
    have h := tl_ent_units hεp f₀ (agedGas L R 0)
    rw [tl_aged_zero hεp] at h
    rw [h]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top he
  obtain ⟨F, hF, hu, _, _, hb⟩ :=
    hC L R hLR hL hR hM p hp 0 le_rfl (mfpAt ε f₀) (measurable_mfpAt hf₀)
      (fun z => h0 (ε * z.1, z.2)) hn' he'
  obtain ⟨f, rfl⟩ := mfp_surjective hεp F
  have hf := (isSolution_mfp_Ici hεp).mpr hF
  refine ⟨f, hf, ?_, ?_⟩
  · intro g hg t ht
    have h := hu (mfp ε g) ((isSolution_mfp_Ici hεp).mp hg) (t / ε)
      (div_nonneg ht hεp.le)
    rw [tl_units_time hεp, tl_units_time hεp] at h
    exact (ae_eq_mfpAt hεp (g t) (f t)).mp h
  · intro t ht
    rcases eq_or_lt_of_le ht with ht | ht
    · subst t
      rw [tl_ent_zero hf]
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (max 1 C) := by
        simpa using ENNReal.ofReal_le_ofReal (le_max_left (1 : ℝ) C)
      calc
        relEnt f₀ (agedGas L R 0) ≤ relEnt f₀ (agedGas L R 0) + ENNReal.ofReal ε :=
          le_add_of_nonneg_right bot_le
        _ = 1 * (relEnt f₀ (agedGas L R 0) + ENNReal.ofReal ε) := (one_mul _).symm
        _ ≤ _ := by gcongr
    · have htp := div_pos ht hεp
      have hb' := hb (t / ε) htp.le htp
      rw [tl_units_time hεp, ← agedGas_of_pos htp, ← tl_aged_time hεp] at hb'
      have heq := relEnt_mfpAt hεp f₀ (agedGas L R 0)
      rw [tl_aged_zero hεp] at heq
      calc
        relEnt (f t) (agedGas L R t) =
            ENNReal.ofReal ε * relEnt (mfpAt ε (f t)) (mfpAt ε (agedGas L R t)) :=
          (relEnt_mfpAt hεp _ _).symm
        _ ≤ ENNReal.ofReal ε *
            (ENNReal.ofReal C * (relEnt (mfpAt ε f₀) (agedGas L R 0) + 1)) := by
          gcongr
        _ = ENNReal.ofReal C * (relEnt f₀ (agedGas L R 0) + ENNReal.ofReal ε) := by
          rw [mul_left_comm, mul_add, heq, mul_one]
        _ ≤ _ := by
          gcongr
          exact le_max_right _ _

private lemma tl_box_distance {m B : ℝ} (hm : 0 < m) {P Q : State}
    (hP : P.InBox m B) (hQ : Q.InBox m B) :
    stateDist P Q ≤ 6 * B := by
  cases hP
  cases hQ
  simp only [mem_Icc, abs_le] at *
  have hρ : |P.ρ - Q.ρ| ≤ 2 * B := by
    rw [abs_le]
    constructor <;> linarith
  have hu : |P.u - Q.u| ≤ 2 * B := by
    rw [abs_le]
    constructor <;> linarith
  have hθ : |P.θ - Q.θ| ≤ 2 * B := by
    rw [abs_le]
    constructor <;> linarith
  unfold stateDist
  linarith

private lemma tl_square_integral {r d : ℝ} (g : ℝ → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hb : ∀ x, g x ≤ d) (hz : ∀ x, r ≤ |x| → g x = 0) :
    (∫⁻ x, ENNReal.ofReal (g x ^ 2)) ≤ ENNReal.ofReal (d ^ 2 * (2 * r)) := by
  calc
    (∫⁻ x, ENNReal.ofReal (g x ^ 2)) ≤
        ∫⁻ x, (Icc (-r) r).indicator (fun _ => ENNReal.ofReal (d ^ 2)) x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ Icc (-r) r
      · rw [Set.indicator_of_mem hx]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hg x) (hb x) 2)
      · have hxr : r ≤ |x| := by
          by_contra! h
          exact hx (abs_le.mp h.le)
        simp [hx, hz x hxr]
    _ = ENNReal.ofReal (d ^ 2 * (2 * r)) := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        ENNReal.ofReal_mul (sq_nonneg d)]
      ring_nf

private lemma tl_flow_far {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hS : IsExpandingDatum L₀ S) (hU : IsExpandingFlow L₀ m B C₀ S U G X) :
    ∃ K ≥ (1 : ℝ), C₀ 0 ≤ K ∧ 6 * B ≤ K ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, K ≤ |x| → U t x = if x < 0 then S (-L₀) else S L₀ := by
  obtain ⟨L, hF⟩ := hU.flow 1 one_pos
  obtain ⟨P, hP⟩ := hF.left
  obtain ⟨Q, hQ⟩ := hF.right
  let K := max 1 (max L (max L₀ (max (C₀ 0) (6 * B))))
  have hK : 1 ≤ K := le_max_left _ _
  have hL : L ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hL₀ : L₀ ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC : C₀ 0 ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hB : 6 * B ≤ K :=
    (le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  refine ⟨K, hK, hC, hB, ?_⟩
  intro t ht x hx
  have hzero : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  by_cases h : x < 0
  · rw [if_pos h]
    rw [abs_of_neg h] at hx
    have hxL : x ≤ -L := by linarith
    have hxL₀ : x ≤ -L₀ := by linarith
    calc
      U t x = P := hP t ht x hxL
      _ = U 0 x := (hP 0 hzero x hxL).symm
      _ = S x := congrFun hU.init x
      _ = S (-L₀) := hS.left x hxL₀
  · rw [if_neg h]
    rw [abs_of_nonneg (le_of_not_gt h)] at hx
    have hxL : L ≤ x := hL.trans hx
    have hxL₀ : L₀ ≤ x := hL₀.trans hx
    calc
      U t x = Q := hQ t ht x hxL
      _ = U 0 x := (hQ 0 hzero x hxL).symm
      _ = S x := congrFun hU.init x
      _ = S L₀ := hS.right x hxL₀

private lemma tl_flow_short {L₀ m B K : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C₀ S U G X)
    (hK : 1 ≤ K) (hC : C₀ 0 ≤ K) (hB : 6 * B ≤ K)
    (hfar : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, K ≤ |x| → U t x = if x < 0 then S (-L₀) else S L₀)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (stateDist (U t x) (centeredWave (S (-L₀)) (S L₀) (x / t)) ^ 2)) ≤
      ENNReal.ofReal ((2 * K) ^ 2 * (2 * K)) := by
  apply tl_square_integral (r := K) (d := 2 * K)
  · intro x
    apply StartDat.stateDist_nonneg
  · intro x
    have h₁ := tl_box_distance hU.m_pos (hU.box t ht.le x)
      (hU.box 1 zero_le_one (x / t))
    have h₂ := (hU.late 1 le_rfl (x / t)).1
    rw [div_one, div_one] at h₂
    calc
      stateDist (U t x) (centeredWave (S (-L₀)) (S L₀) (x / t)) ≤
          stateDist (U t x) (U 1 (x / t)) +
            stateDist (U 1 (x / t)) (centeredWave (S (-L₀)) (S L₀) (x / t)) := by
        apply StartDat.stateDist_triangle
      _ ≤ 2 * K := by linarith
  · intro x hx
    have hx' : K ≤ |x / t| := by
      rw [abs_div, abs_of_pos ht, le_div_iff₀ ht]
      exact (mul_le_of_le_one_right (by linarith : 0 ≤ K) ht').trans hx
    have he := (hU.late 1 le_rfl (x / t)).2 (by simpa using hC.trans hx')
    rw [div_one] at he
    have hneg : x / t < 0 ↔ x < 0 := by
      rw [div_neg_iff]
      constructor
      · rintro (h | h)
        · exact False.elim ((not_lt_of_ge ht.le) h.2)
        · exact h.1
      · intro h
        exact Or.inr ⟨h, ht⟩
    have heq : U t x = U 1 (x / t) := by
      rw [hfar t ⟨ht.le, ht'⟩ x hx, hfar 1 ⟨zero_le_one, le_rfl⟩ (x / t) hx']
      simp only [hneg]
    rw [heq, he]
    simp [stateDist]

/-- The flow and the rarefaction waves that connect its two states at the ends: for every `t ≥ 0` the integral of the square of the distance
of the states is bounded, and it is at most `C / t` for `t ≥ 1`. The constant depends on the flow. -/
theorem flow_near_wave {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hS : IsExpandingDatum L₀ S) (hU : IsExpandingFlow L₀ m B C₀ S U G X) :
    ∃ C ≥ (1 : ℝ),
      (∫⁻ x, ENNReal.ofReal (stateDist (U 0 x) (if x < 0 then S (-L₀) else S L₀) ^ 2)) ≤ ENNReal.ofReal C ∧
      ∀ t > 0, (∫⁻ x, ENNReal.ofReal (stateDist (U t x) (centeredWave (S (-L₀)) (S L₀) (x / t)) ^ 2)) ≤
        ENNReal.ofReal (C / max 1 t) := by
  obtain ⟨K, hK, hC, hB, hfar⟩ := tl_flow_far hS hU
  have hK' : 0 < K := by linarith
  refine ⟨(2 * K) ^ 2 * (2 * K), ?_, ?_, ?_⟩
  · calc
      (1 : ℝ) = 1 ^ 2 * 1 := by norm_num
      _ ≤ (2 * K) ^ 2 * (2 * K) := by gcongr <;> linarith
  · apply tl_square_integral (r := K) (d := 2 * K)
    · intro x
      apply StartDat.stateDist_nonneg
    · intro x
      have hbox : (if x < 0 then S (-L₀) else S L₀).InBox m B := by
        split
        · simpa only [hU.init] using hU.box 0 le_rfl (-L₀)
        · simpa only [hU.init] using hU.box 0 le_rfl L₀
      have hd := tl_box_distance hU.m_pos (hU.box 0 le_rfl x) hbox
      linarith
    · intro x hx
      rw [hfar 0 ⟨le_rfl, zero_le_one⟩ x hx]
      simp [stateDist]
  · intro t ht
    rcases le_total t 1 with ht' | ht'
    · rw [max_eq_left ht', div_one]
      exact tl_flow_short hU hK hC hB hfar ht ht'
    · rw [max_eq_right ht']
      calc
        (∫⁻ x, ENNReal.ofReal
            (stateDist (U t x) (centeredWave (S (-L₀)) (S L₀) (x / t)) ^ 2)) ≤
            ENNReal.ofReal ((2 * K / t) ^ 2 * (2 * (K * t))) := by
          apply tl_square_integral (r := K * t) (d := 2 * K / t)
          · intro x
            apply StartDat.stateDist_nonneg
          · intro x
            exact (hU.late t ht' x).1.trans
              (div_le_div_of_nonneg_right (by linarith) ht.le)
          · intro x hx
            have h := (hU.late t ht' x).2
              ((mul_le_mul_of_nonneg_right hC ht.le).trans hx)
            rw [h]
            simp [stateDist]
        _ = ENNReal.ofReal ((2 * K) ^ 2 * (2 * K) / t) := by
          congr 1
          field_simp
          <;> ring

private lemma tl_restart {p s T : ℝ} (hp : 6 < p) (hs : 0 ≤ s) (hsT : s ≤ T)
    {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p 0 (Ici 0) f f₀) :
    IsSolution 1 p s (Icc s T) f (f s) := by
  have hf' : IsSolution 1 p 0 (Icc 0 T) f f₀ := by
    refine ⟨hf.meas, fun t ht => hf.nonneg t ht.1,
      fun t ht => hf.bounded t ht.1, hf.init, ?_⟩
    filter_upwards [hf.mild] with z hz t ht
    exact hz t ht.1
  exact solution_restart hp hs hsT hf'

private lemma tl_meas {ε p : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution ε p 0 (Ici 0) f f₀) (t : ℝ) :
    Measurable (f t) := by
  have h : Measurable (fun z : Phase => (t, z)) := by fun_prop
  exact hf.meas.comp h

private lemma tl_wave_interval (H : CitedInputs) {m B : ℝ} (hm : 0 < m) :
    ∃ W ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B →
      (midState L R).InBox m B → ∀ (p ε s t h : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      6 < p → 0 < ε → 0 ≤ s → s ≤ t → 0 ≤ h → IsSolution ε p 0 (Ici 0) f f₀ →
      relEnt (f s) (agedGas L R s) ≤ ENNReal.ofReal h →
        relEnt (f t) (agedGas L R t) ≤ ENNReal.ofReal (W * (h + ε)) := by
  obtain ⟨W, hW, hw⟩ := age_entropy H (B := B) hm
  refine ⟨W, hW, ?_⟩
  intro L R hLR hL hR hM p ε s t h f f₀ hp hε hs hst hh hf he
  rcases eq_or_lt_of_le hst with heq | hst'
  · rw [← heq]
    apply he.trans
    apply ENNReal.ofReal_le_ofReal
    exact (le_add_of_nonneg_right hε.le).trans
      (le_mul_of_one_le_left (by positivity) hW)
  have ht : 0 < t := hs.trans_lt hst'
  have hs' := div_nonneg hs hε.le
  have ht' := div_pos ht hε
  have hst'' := div_le_div_of_nonneg_right hst hε.le
  have hF := (isSolution_mfp_Ici hε).mp hf
  have hF' := tl_restart hp hs' hst'' hF
  have he' := tl_ent_units_le hε he
  rw [← tl_units_time hε, tl_aged_time hε] at he'
  have hb := hw L R hLR hL hR hM p (h / ε) (s / ε) (t / ε) (mfp ε f)
    (mfp ε f (s / ε)) hp (div_nonneg hh hε.le) hs' hst'' hF' he'
    (t / ε) ⟨hst'', le_rfl⟩ ht'
  apply tl_ent_back (C := W) hε
  rw [← tl_units_time hε, tl_aged_time hε, agedGas_of_pos ht']
  exact hb

private noncomputable def tl_profile (L R : State) (t x : ℝ) : State :=
  if t = 0 then (if x < 0 then L else R) else centeredWave L R (x / t)

private lemma tl_flow_state_meas {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsExpandingFlow L₀ m B C₀ S U G X) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => (U t x).ρ) ∧ Continuous (fun x => (U t x).u) ∧ Continuous (fun x => (U t x).θ) := by
  obtain ⟨L, hL⟩ := hU.flow (t + 1) (by linarith)
  have key : ∀ φ : State → ℝ, ContDiffOn ℝ 2 (fun q : ℝ × ℝ => φ (U q.1 q.2)) (Icc 0 (t + 1) ×ˢ univ) →
      Continuous fun x => φ (U t x) := fun φ hφ =>
    hφ.continuousOn.comp_continuous (f := fun x : ℝ => (t, x)) (by fun_prop) fun x => ⟨⟨ht, by linarith⟩, mem_univ _⟩
  exact ⟨key State.ρ hL.smooth_ρ, key State.u hL.smooth_u, key State.θ hL.smooth_θ⟩

private lemma tl_change {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hS : IsExpandingDatum L₀ S) (hU : IsExpandingFlow L₀ m B C₀ S U G X) :
    ∃ D ≥ (1 : ℝ), ∀ t ≥ 0, ∀ d ≥ (0 : ℝ),
      (∫⁻ x, ENNReal.ofReal (stateDist (U t x) (tl_profile (S (-L₀)) (S L₀) t x) ^ 2)) ≤
        ENNReal.ofReal d →
      ∀ g : Phase → ℝ, Measurable g → (∀ z, 0 ≤ g z) → ∀ h ≥ (0 : ℝ),
        (relEnt g (flowGas U t) ≤ ENNReal.ofReal h →
          relEnt g (agedGas (S (-L₀)) (S L₀) t) ≤ ENNReal.ofReal (D * (h + d))) ∧
        (relEnt g (agedGas (S (-L₀)) (S L₀) t) ≤ ENNReal.ofReal h →
          relEnt g (flowGas U t) ≤ ENNReal.ofReal (D * (h + d))) := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  obtain ⟨K₀, hK₀, hprops⟩ := aged_props hm hB
  have hK : 0 < K₀ := by linarith
  have h1 : m / K₀ ≤ m := div_le_self hm.le hK₀
  have h2 : B ≤ K₀ * B := le_mul_of_one_le_left (by linarith) hK₀
  obtain ⟨C, hC, hch⟩ := SFlow.relEnt_change (m := m / K₀) (B := K₀ * B) (by positivity) (one_le_mul_of_one_le_of_one_le hK₀ hB)
  refine ⟨C, hC, fun t ht d hd hdist g hg hg0 h hh => ?_⟩
  have hbS : ∀ x, (S x).InBox m B := fun x => by rw [← hU.init]; exact hU.box 0 le_rfl x
  obtain ⟨b1, -, m1, -⟩ := hprops (S (-L₀)) (S L₀) hU.conn (hbS _) (hbS _) hU.boxM t ht
  obtain ⟨c1, c2, c3⟩ := tl_flow_state_meas hU ht
  have m2 : SFlow.StateMeas (U t) := ⟨c1.measurable, c2.measurable, c3.measurable⟩
  have b2 : ∀ x, (U t x).InBox (m / K₀) (K₀ * B) := fun x => AgeStart.inBox_mono_two h1 h2 (hU.box t ht x)
  have e1 : agedGas (S (-L₀)) (S L₀) t = fun z : Phase => (agedState (S (-L₀)) (S L₀) t z.1).gas z.2 :=
    funext (agedGas_eq _ _ t)
  constructor
  · intro he
    have h3 := hch (U t) (agedState (S (-L₀)) (S L₀) t) g m2 m1 b2 b1 hg hg0 h d hh hd he hdist
    rw [e1, mul_add]
    exact h3
  · intro he
    rw [e1] at he
    have h3 := hch (agedState (S (-L₀)) (S L₀) t) (U t) g m1 m2 b1 b2 hg hg0 h d hh hd he (by
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) hdist
      rw [AgeStart.stateDist_comm]
      rfl)
    rw [mul_add]
    exact h3

private lemma tl_profile_bound {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hS : IsExpandingDatum L₀ S) (hU : IsExpandingFlow L₀ m B C₀ S U G X) :
    ∃ K ≥ (1 : ℝ), ∀ t ≥ 0, ∀ a : ℝ, 1 / max 1 t ≤ a →
      (∫⁻ x, ENNReal.ofReal (stateDist (U t x) (tl_profile (S (-L₀)) (S L₀) t x) ^ 2)) ≤
        ENNReal.ofReal (K * a) := by
  obtain ⟨K, hK, h0, hpos⟩ := flow_near_wave hS hU
  refine ⟨K, hK, ?_⟩
  intro t ht a ha
  have hK' : 0 ≤ K := by linarith
  rcases eq_or_lt_of_le ht with ht | ht
  · subst t
    simp only [tl_profile, if_true]
    apply h0.trans
    apply ENNReal.ofReal_le_ofReal
    have ha' : 1 ≤ a := by simpa using ha
    exact le_mul_of_one_le_right hK' ha'
  · simp only [tl_profile, if_neg ht.ne']
    apply (hpos t ht).trans
    apply ENNReal.ofReal_le_ofReal
    calc
      K / max 1 t = K * (1 / max 1 t) := by ring
      _ ≤ K * a := mul_le_mul_of_nonneg_left ha hK'

private lemma tl_transfer (H : CitedInputs) {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hS : IsExpandingDatum L₀ S) (hU : IsExpandingFlow L₀ m B C₀ S U G X) :
    ∃ C ≥ (1 : ℝ), ∀ (p ε s t h a : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      6 < p → 0 < ε → 0 ≤ s → s ≤ t → 0 ≤ h → ε ≤ a → 1 / max 1 s ≤ a →
      IsSolution ε p 0 (Ici 0) f f₀ → relEnt (f s) (flowGas U s) ≤ ENNReal.ofReal h →
        relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal (C * (h + a)) := by
  obtain ⟨D, hD, hd⟩ := tl_change hS hU
  obtain ⟨K, hK, hk⟩ := tl_profile_bound hS hU
  obtain ⟨W, hW, hw⟩ := tl_wave_interval H (B := B) hU.m_pos
  have hD' : 0 < D := by linarith
  have hK' : 0 < K := by linarith
  have hW' : 0 < W := by linarith
  have hL : (S (-L₀)).InBox m B := by
    simpa only [hU.init] using hU.box 0 le_rfl (-L₀)
  have hR : (S L₀).InBox m B := by
    simpa only [hU.init] using hU.box 0 le_rfl L₀
  let C := D * (W * (D * K + 1) + K)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro p ε s t h a f f₀ hp hε hs hst hh hεa hsa hf he
  have ha : 0 < a := hε.trans_le hεa
  have ht := hs.trans hst
  have hta : 1 / max 1 t ≤ a := by
    apply le_trans _ hsa
    exact one_div_le_one_div_of_le (by positivity) (max_le_max le_rfl hst)
  have hs' := (hd s hs (K * a) (by positivity) (hk s hs a hsa)
    (f s) (tl_meas hf s) (hf.nonneg s hs) h hh).1 he
  have ht' := hw (S (-L₀)) (S L₀) hU.conn hL hR hU.boxM
    p ε s t (D * (h + K * a)) f f₀ hp hε hs hst (by positivity) hf hs'
  have ht'' := (hd t ht (K * a) (by positivity) (hk t ht a hta)
    (f t) (tl_meas hf t) (hf.nonneg t ht)
    (W * (D * (h + K * a) + ε)) (by positivity)).2 ht'
  apply ht''.trans
  apply ENNReal.ofReal_le_ofReal
  have h₁ : h + K * a ≤ K * (h + a) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) hh]
  have h₂ : ε ≤ h + a := by linarith
  have h₃ : a ≤ h + a := by linarith
  calc
    D * (W * (D * (h + K * a) + ε) + K * a) ≤
        D * (W * (D * (K * (h + a)) + (h + a)) + K * (h + a)) := by
      gcongr
    _ = C * (h + a) := by unfold C; ring
    _ ≤ max 1 C * (h + a) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Case 1 in Section 11.3: the entropy of the datum is not small, or `ε` is not small. This follows from the first part. -/
theorem limit_flow_large (H : CitedInputs) {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hS : IsExpandingDatum L₀ S) (hU : IsExpandingFlow L₀ m B C₀ S U G X) :
    ∃ C ≥ (1 : ℝ), ∀ (p ε : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), 6 < p → ε ∈ Ioc (0 : ℝ) 1 → IsSolution ε p 0 (Ici 0) f f₀ →
      ∀ t ≥ 0, relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal C * (relEnt f₀ (flowGas U 0) + 1) := by
  obtain ⟨C, hC, hc⟩ := tl_transfer H hS hU
  refine ⟨C, hC, ?_⟩
  intro p ε f f₀ hp hε hf t ht
  have hC' : 0 < C := by linarith
  by_cases he : relEnt f₀ (flowGas U 0) = ⊤
  · have hne : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC').ne'
    simp [he, hne]
  obtain ⟨h, hh, heq⟩ := tl_ent_real (lt_top_iff_ne_top.mpr he)
  have hinit : relEnt (f 0) (flowGas U 0) ≤ ENNReal.ofReal h := by
    rw [tl_ent_zero hf, heq]
  have hb := hc p ε 0 t h 1 f f₀ hp hε.1 le_rfl ht hh hε.2 (by norm_num) hf hinit
  rw [heq, ← ENNReal.ofReal_one, tl_factor hC'.le hh zero_le_one]
  exact hb

private lemma tl_weight_comparison {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C₀ S U G X)
    {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (f : ℝ → Phase → ℝ) (y : ℝ → ℝ → ℝ) :
    weightedEnt (G.scale ε) y f t ≤
        ENNReal.ofReal B * relEnt (f t) (refGas (G.scale ε) y t) ∧
      relEnt (f t) (refGas (G.scale ε) y t) ≤
        ENNReal.ofReal (max 1 m⁻¹) * weightedEnt (G.scale ε) y f t := by
  have hm := hU.m_pos
  have hθ : ∀ z : Phase, m ≤ (G.scale ε).θ t (y t z.1) ∧
      (G.scale ε).θ t (y t z.1) ≤ B := by
    intro z
    exact (hU.boxG (ε * t) (mul_nonneg hε.le ht) (ε * y t z.1)).2.2.2
  rw [← entOn_univ]
  unfold entOn relEnt
  simp only [Set.mem_univ, Set.setOf_true, Measure.restrict_univ]
  constructor
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    have hz := hθ z
    beta_reduce
    rw [ENNReal.ofReal_mul (hm.le.trans hz.1)]
    exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hz.2) bot_le
  · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro z
    have hz := hθ z
    have hb : 0 ≤ max 1 m⁻¹ := le_trans zero_le_one (le_max_left _ _)
    have hone : 1 ≤ max 1 m⁻¹ * (G.scale ε).θ t (y t z.1) := by
      calc
        (1 : ℝ) = m⁻¹ * m := (inv_mul_cancel₀ hm.ne').symm
        _ ≤ max 1 m⁻¹ * (G.scale ε).θ t (y t z.1) :=
          mul_le_mul (le_max_right _ _) hz.1 hm.le hb
    beta_reduce
    rw [ENNReal.ofReal_mul (hm.le.trans hz.1), ← mul_assoc,
      ← ENNReal.ofReal_mul hb]
    have hone' : (1 : ℝ≥0∞) ≤
        ENNReal.ofReal (max 1 m⁻¹ * (G.scale ε).θ t (y t z.1)) := by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hone
    exact le_mul_of_one_le_left bot_le hone'

/-- The points `X(ε t, ε y) / ε` of the flow in the units of the mean free path. -/
private noncomputable def tl_pos (ε : ℝ) (X : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := ε⁻¹ * X (ε * t) (ε * y)

private lemma tl_disp_ref {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsExpandingFlow L₀ m B C₀ S U G X) {ε : ℝ} (hε : 0 < ε) :
    Disp.DispRef m B 0 (G.scale ε) (tl_pos ε X) := by
  have hs : ∀ t ≥ (0 : ℝ), 0 ≤ ε * t := fun t ht => mul_nonneg hε.le ht
  have hc : ∀ k : ℝ → ℝ → ℝ, (∀ s ≥ 0, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (s, y)) → ∀ t ≥ (0 : ℝ), ∀ y,
      ContinuousAt (Function.uncurry fun t y => k (ε * t) (ε * y)) (t, y) := fun k hk t ht y =>
    ContinuousAt.comp (f := fun q : ℝ × ℝ => (ε * q.1, ε * q.2)) (g := Function.uncurry k) (x := (t, y))
      (hk (ε * t) (hs t ht) (ε * y)).continuousAt (by fun_prop)
  refine ⟨hc G.τ hU.smooth_τ, hc G.u hU.smooth_u, hc G.θ hU.smooth_θ, fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_,
    fun t ht y => ?_, fun t ht y => ?_⟩
  · have := hU.boxG (ε * t) (hs t ht) (ε * y); exact ⟨this.1, this.2.1⟩
  · exact (hU.boxG (ε * t) (hs t ht) (ε * y)).2.2.1
  · have := hU.boxG (ε * t) (hs t ht) (ε * y); exact ⟨this.2.2.2.1, this.2.2.2.2⟩
  · have h1 := (hU.space (ε * t) (hs t ht) (ε * y)).1
    have h2 : HasDerivAt (fun r : ℝ => ε * r) ε y := by simpa using (hasDerivAt_id y).const_mul ε
    have h3 := (HasDerivAt.comp y h1 h2).const_mul ε⁻¹
    have e : ε⁻¹ * (G.τ (ε * t) (ε * y) * ε) = G.τ (ε * t) (ε * y) := by field_simp
    rw [e] at h3
    exact h3
  · have h1 := (hU.space (ε * t) (hs t ht) (ε * y)).2
    have h2 : HasDerivWithinAt (fun r : ℝ => ε * r) ε (Ici 0) t := by
      simpa using ((hasDerivAt_id t).const_mul ε).hasDerivWithinAt
    have h3 := (HasDerivWithinAt.comp t h1 h2 fun r hr => hs r hr).const_mul ε⁻¹
    have e : ε⁻¹ * (G.u (ε * t) (ε * y) * ε) = G.u (ε * t) (ε * y) := by field_simp
    rw [e] at h3
    exact h3

private lemma tl_scale_state {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsExpandingFlow L₀ m B C₀ S U G X) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t)
    (y : ℝ) : (G.scale ε).state t y = scaleFlow ε U t (tl_pos ε X t y) := by
  have h1 := hU.state (ε * t) (mul_nonneg hε.le ht) (ε * y)
  unfold scaleFlow tl_pos
  rw [mul_inv_cancel_left₀ hε.ne', ← h1]
  rfl

/-- The states of the flow in the units of the mean free path: the distance of two states is at most `C |x - x'| / (t + 1/ε)`, and the
states are equal far away on the same side. -/
private lemma tl_flow_dist {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsExpandingFlow L₀ m B C₀ S U G X) :
    ∃ K ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ x z : ℝ,
      stateDist (scaleFlow ε U t z) (scaleFlow ε U t x) ≤ K ∧
      stateDist (scaleFlow ε U t z) (scaleFlow ε U t x) ≤ K * |z / (t + ε⁻¹) - x / (t + ε⁻¹)| ∧
      (2 * K ≤ |x / (t + ε⁻¹)| → 2 * |z / (t + ε⁻¹) - x / (t + ε⁻¹)| ≤ |x / (t + ε⁻¹)| →
        stateDist (scaleFlow ε U t z) (scaleFlow ε U t x) = 0) := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  have hC0 : 0 ≤ C₀ 0 := by
    have h1 := (hU.slope 0 le_rfl 0)
    have h2 := h1.1.trans h1.2.1
    simpa using h2
  have hD1 := tl_disp_ref hU (ε := 1) one_pos
  -- the slope in the mass coordinate
  have hlip : ∀ s ≥ 0, ∀ y y', stateDist (G.state s y) (G.state s y') ≤
      ((m⁻¹ ^ 2 + 2) * (C₀ 0 * (C₀ 0 + 1))) / (1 + s) * |y - y'| := by
    intro s hs y y'
    have hs1 : 0 < 1 + s := by linarith
    set D := C₀ 0 * (C₀ 0 + 1) / (1 + s) with hD
    have hsl : ∀ y, G.a s y + (|deriv (G.τ s) y| + |G.b s y|) ≤ D := fun y => by
      obtain ⟨h1, h2, h3, -⟩ := hU.slope s hs y
      calc _ ≤ G.a s y + C₀ 0 * G.a s y := by linarith
        _ = (C₀ 0 + 1) * G.a s y := by ring
        _ ≤ (C₀ 0 + 1) * (C₀ 0 / (1 + s)) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = D := by rw [hD]; ring
    have hline : ∀ y : ℝ, ContDiffAt ℝ 2 (fun y : ℝ => (s, y)) y := fun y => by fun_prop
    have lip : ∀ k : ℝ → ℝ → ℝ, (∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (s, y)) → (∀ y, |deriv (k s) y| ≤ D) →
        |k s y - k s y'| ≤ D * |y - y'| := by
      intro k hk hk'
      have hd : ∀ y, DifferentiableAt ℝ (k s) y := fun y => ((hk y).comp y (hline y)).differentiableAt (by norm_num)
      have := Convex.norm_image_sub_le_of_norm_deriv_le (f := k s) (s := univ) (C := D) (fun y _ => hd y)
        (fun y _ => by rw [Real.norm_eq_abs]; exact hk' y) convex_univ (mem_univ y') (mem_univ y)
      simpa only [Real.norm_eq_abs] using this
    have h1 := lip G.τ (hU.smooth_τ s hs) fun y => by
      linarith [hsl y, (hU.slope s hs y).1, abs_nonneg (G.b s y)]
    have h2 := lip G.u (hU.smooth_u s hs) fun y => by
      have h4 := hsl y
      have h5 : |deriv (G.u s) y| = G.a s y := abs_of_nonneg (hU.slope s hs y).1
      linarith [abs_nonneg (deriv (G.τ s) y), abs_nonneg (G.b s y)]
    have h3 := lip G.θ (hU.smooth_θ s hs) fun y => by
      have h4 := hsl y
      have h5 : |deriv (G.θ s) y| = |G.b s y| := rfl
      linarith [abs_nonneg (deriv (G.τ s) y), (hU.slope s hs y).1]
    have h4 := SpaceAux.abs_inv_sub_inv_le hm (hU.boxG s hs y).1 (hU.boxG s hs y').1
    have hy := abs_nonneg (y - y')
    have h5 : |(G.τ s y)⁻¹ - (G.τ s y')⁻¹| ≤ m⁻¹ ^ 2 * (D * |y - y'|) := by
      refine h4.trans ?_
      rw [div_eq_inv_mul, inv_pow]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    calc stateDist (G.state s y) (G.state s y')
        = |(G.τ s y)⁻¹ - (G.τ s y')⁻¹| + |G.u s y - G.u s y'| + |G.θ s y - G.θ s y'| := rfl
      _ ≤ m⁻¹ ^ 2 * (D * |y - y'|) + D * |y - y'| + D * |y - y'| := add_le_add (add_le_add h5 h2) h3
      _ = _ := by rw [hD]; ring
  set K₁ := (m⁻¹ ^ 2 + 2) * (C₀ 0 * (C₀ 0 + 1)) * m⁻¹ with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set K₂ := B + B * C₀ 0 with hK₂
  have hK₂0 : 0 ≤ K₂ := by positivity
  refine ⟨1 + 4 * B + K₁ + K₂, by linarith, fun ε hε t ht x z => ?_⟩
  set s := ε * t with hs
  have hs0 : 0 ≤ s := mul_nonneg hε.le ht
  have hs1 : 0 < 1 + s := by linarith
  have hT : 0 < t + ε⁻¹ := by positivity
  have hTe : ε * (t + ε⁻¹) = 1 + s := by rw [mul_add, mul_inv_cancel₀ hε.ne']; ring
  have hdiv : ∀ r : ℝ, r / (t + ε⁻¹) = ε * r / (1 + s) := fun r => by
    rw [← hTe]; field_simp
  have hX1 : ∀ s y, tl_pos 1 X s y = X s y := fun s y => by unfold tl_pos; simp
  have hsurj := hD1.X_surjective hm hs0
  obtain ⟨y, hy⟩ := hsurj (ε * z)
  obtain ⟨y', hy'⟩ := hsurj (ε * x)
  rw [hX1] at hy hy'
  have e1 : scaleFlow ε U t z = G.state s y := by rw [hU.state s hs0 y, hy]; rfl
  have e2 : scaleFlow ε U t x = G.state s y' := by rw [hU.state s hs0 y', hy']; rfl
  have hd := (hD1.X_dist hm hs0 y y').1
  rw [hX1, hX1, hy, hy'] at hd
  refine ⟨?_, ?_, ?_⟩
  · have := AgeStart.stateDist_box hm (hU.box s hs0 (ε * z)) (hU.box s hs0 (ε * x))
    have h2 : stateDist (scaleFlow ε U t z) (scaleFlow ε U t x) ≤ 4 * B := this
    linarith
  · rw [hdiv, hdiv, e1, e2, ← sub_div, abs_div, abs_of_pos hs1]
    refine (hlip s hs0 y y').trans ?_
    have h3 : |y - y'| ≤ m⁻¹ * |ε * z - ε * x| := by rw [← div_eq_inv_mul, le_div_iff₀ hm]; linarith
    calc _ ≤ (m⁻¹ ^ 2 + 2) * (C₀ 0 * (C₀ 0 + 1)) / (1 + s) * (m⁻¹ * |ε * z - ε * x|) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = K₁ * (|ε * z - ε * x| / (1 + s)) := by rw [hK₁]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · intro hfar hnear
    rw [hdiv] at hfar
    rw [hdiv, hdiv] at hnear
    -- both points are far away on the same side
    have hX0 : |X s 0| ≤ B * s := by
      have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => X r 0) (f' := fun r => G.u r 0)
        (s := Ici (0 : ℝ)) (C := B) (fun r hr => (hU.space r hr 0).2) (fun r hr => (hU.boxG r hr 0).2.2.1)
        (convex_Ici _) (mem_Ici.2 le_rfl) (mem_Ici.2 hs0)
      rw [hU.base, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg hs0] at h1
      exact h1
    have hbig : ∀ r w : ℝ, X s w = r → K₂ * (1 + s) ≤ |r| → C₀ 0 * (1 + s) ≤ |w| ∧ (0 < r → 0 ≤ w) ∧ (r < 0 → w ≤ 0) := by
      intro r w hw hr
      have h1 := (hD1.X_dist hm hs0 w 0).2
      rw [hX1, hX1, hw, sub_zero] at h1
      have h2 : |r| ≤ |r - X s 0| + |X s 0| := by
        have := abs_add_le (r - X s 0) (X s 0)
        rwa [sub_add_cancel] at this
      have h3 : B * (C₀ 0 * (1 + s)) ≤ B * |w| := by
        have : K₂ * (1 + s) = B * (C₀ 0 * (1 + s)) + B * s + B := by rw [hK₂]; ring
        linarith
      have h4 : C₀ 0 * (1 + s) ≤ |w| := le_of_mul_le_mul_left h3 (by linarith)
      have hmono := (hD1.X_mono hm hs0).monotone
      have hr' : B * s + B ≤ |r| := by
        have : K₂ * (1 + s) = B * (C₀ 0 * (1 + s)) + B * s + B := by rw [hK₂]; ring
        have h5 : 0 ≤ B * (C₀ 0 * (1 + s)) := by positivity
        linarith
      refine ⟨h4, fun hr0 => ?_, fun hr0 => ?_⟩
      · by_contra hneg
        push Not at hneg
        have h5 := hmono hneg.le
        rw [hX1, hX1, hw] at h5
        rw [abs_of_pos hr0] at hr'
        linarith [le_abs_self (X s 0)]
      · by_contra hneg
        push Not at hneg
        have h5 := hmono hneg.le
        rw [hX1, hX1, hw] at h5
        rw [abs_of_neg hr0] at hr'
        linarith [neg_abs_le (X s 0)]
    have hx1 : 2 * (K₂ * (1 + s)) ≤ |ε * x| := by
      rw [abs_div, abs_of_pos hs1, le_div_iff₀ hs1] at hfar
      refine le_trans ?_ hfar
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 4 * B + K₁) hs1.le]
    have hx2 : 2 * |ε * z - ε * x| ≤ |ε * x| := by
      rw [← sub_div, abs_div, abs_div, abs_of_pos hs1, ← mul_div_assoc] at hnear
      exact (div_le_div_iff_of_pos_right hs1).1 hnear
    have hK₂s : 0 ≤ K₂ * (1 + s) := by positivity
    have hKB : 0 < K₂ * (1 + s) := by
      have : 0 < K₂ := by rw [hK₂]; have := mul_nonneg (by linarith : (0 : ℝ) ≤ B) hC0; linarith
      positivity
    have hconst : G.state s y = G.state s y' := by
      -- the reference is constant between the two points
      have hflat : ∀ c d : ℝ, (∀ w ∈ Icc c d, G.a s w = 0) → c ≤ d → G.state s c = G.state s d := by
        intro c d h0 hcd
        have hline : ∀ y : ℝ, ContDiffAt ℝ 2 (fun y : ℝ => (s, y)) y := fun y => by fun_prop
        have flat : ∀ k : ℝ → ℝ → ℝ, (∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (s, y)) → (∀ w ∈ Icc c d, |deriv (k s) w| ≤ 0) →
            k s c = k s d := by
          intro k hk hk'
          have hd : ∀ y, DifferentiableAt ℝ (k s) y := fun y => ((hk y).comp y (hline y)).differentiableAt (by norm_num)
          have := Convex.norm_image_sub_le_of_norm_deriv_le (f := k s) (s := Icc c d) (C := 0) (fun y _ => hd y)
            (fun y hy => by rw [Real.norm_eq_abs]; exact hk' y hy) (convex_Icc _ _) (left_mem_Icc.2 hcd) (right_mem_Icc.2 hcd)
          rw [zero_mul, Real.norm_eq_abs] at this
          linarith [abs_nonpos_iff.1 this]
        have hz : ∀ w ∈ Icc c d, |deriv (G.τ s) w| + |G.b s w| ≤ 0 := fun w hw => by
          have := (hU.slope s hs0 w).2.2.1
          rwa [h0 w hw, mul_zero] at this
        have h1 := flat G.τ (hU.smooth_τ s hs0) fun w hw => by linarith [hz w hw, abs_nonneg (G.b s w)]
        have h2 := flat G.u (hU.smooth_u s hs0) fun w hw => by
          have h5 : deriv (G.u s) w = G.a s w := rfl
          rw [h5, h0 w hw, abs_zero]
        have h3 := flat G.θ (hU.smooth_θ s hs0) fun w hw => by
          have h5 : |deriv (G.θ s) w| = |G.b s w| := rfl
          linarith [hz w hw, abs_nonneg (deriv (G.τ s) w)]
        unfold Ref.state
        rw [h1, h2, h3]
      have hz0 : ∀ w, C₀ 0 * (1 + s) ≤ |w| → G.a s w = 0 := fun w hw => (hU.slope s hs0 w).2.2.2 hw
      have hz1 : K₂ * (1 + s) ≤ |ε * z| := by
        have h1 := abs_sub_abs_le_abs_sub (ε * x) (ε * z)
        rw [abs_sub_comm] at h1
        linarith
      obtain ⟨p1, p2, p3⟩ := hbig _ _ hy hz1
      obtain ⟨q1, q2, q3⟩ := hbig _ _ hy' (by linarith)
      have hCs : 0 ≤ C₀ 0 * (1 + s) := by positivity
      rcases lt_trichotomy (ε * x) 0 with hx0 | hx0 | hx0
      · have hzneg : ε * z < 0 := by
          rw [abs_of_neg hx0] at hx1 hx2
          have := le_abs_self (ε * z - ε * x)
          linarith
        have a1 := p3 hzneg
        have a2 := q3 hx0
        rw [abs_of_nonpos a1] at p1
        rw [abs_of_nonpos a2] at q1
        have hzero : ∀ w, w ≤ max y y' → G.a s w = 0 := fun w hw => hz0 w (by
          have : w ≤ -(C₀ 0 * (1 + s)) := hw.trans (max_le (by linarith) (by linarith))
          rw [abs_of_nonpos (by linarith)]; linarith)
        rcases le_total y y' with h | h
        · exact hflat y y' (fun w hw => hzero w (hw.2.trans (le_max_right _ _))) h
        · exact (hflat y' y (fun w hw => hzero w (hw.2.trans (le_max_left _ _))) h).symm
      · rw [hx0, abs_zero] at hx1; linarith
      · have hzpos : 0 < ε * z := by
          rw [abs_of_pos hx0] at hx1 hx2
          have := neg_abs_le (ε * z - ε * x)
          linarith
        have a1 := p2 hzpos
        have a2 := q2 hx0
        rw [abs_of_nonneg a1] at p1
        rw [abs_of_nonneg a2] at q1
        have hzero : ∀ w, min y y' ≤ w → G.a s w = 0 := fun w hw => hz0 w (by
          have : C₀ 0 * (1 + s) ≤ w := (le_min p1 q1).trans hw
          rw [abs_of_nonneg (by linarith)]; linarith)
        rcases le_total y y' with h | h
        · exact hflat y y' (fun w hw => hzero w ((min_le_left _ _).trans hw.1)) h
        · exact (hflat y' y (fun w hw => hzero w ((min_le_right _ _).trans hw.1)) h).symm
    rw [e1, e2, hconst, AgeStart.stateDist_self]

/-- A small displacement gives a small distance between the reference and the flow. -/
private lemma tl_dist_sq {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsExpandingFlow L₀ m B C₀ S U G X) {C : ℝ} (hC : 1 ≤ C) :
    ∃ D ≥ (1 : ℝ), ∀ ε > (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ e > (0 : ℝ), ∀ Y : ℝ → ℝ,
      (∀ x, |tl_pos ε X t (Y x) - x| ≤ C * (e + Real.sqrt (e * (t + |x|)))) →
        (∫⁻ x, ENNReal.ofReal (stateDist ((G.scale ε).state t (Y x)) (scaleFlow ε U t x) ^ 2)) ≤ ENNReal.ofReal (D * e) := by
  obtain ⟨K, hK, hd⟩ := tl_flow_dist hU
  obtain ⟨D, hD, hi⟩ := Disp.dist_int hK (by linarith : (1 : ℝ) ≤ C * 2)
  refine ⟨D, hD, fun ε hε t ht e he Y hY => ?_⟩
  have hT : 0 < t + ε⁻¹ := by positivity
  have h1 := hi e (t + ε⁻¹) (fun x => tl_pos ε X t (Y x))
    (fun x => stateDist (scaleFlow ε U t (tl_pos ε X t (Y x))) (scaleFlow ε U t x)) he hT
    (fun x => by
      refine (hY x).trans ?_
      have h2 := Disp.disp_form (x := x) he.le ht
      have h3 : Real.sqrt (e * (t + e + |x|)) ≤ Real.sqrt (e * (t + ε⁻¹ + e + |x|)) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul_of_nonneg_left (by linarith [inv_pos.2 hε]) he.le
      calc _ ≤ C * (2 * Real.sqrt (e * (t + ε⁻¹ + e + |x|))) := mul_le_mul_of_nonneg_left (h2.trans (by linarith)) (by linarith)
        _ = _ := by ring)
    (fun x => AgeStart.stateDist_nonneg _ _) (fun x => (hd ε hε t ht x _).1) (fun x => (hd ε hε t ht x _).2.1)
    (fun x => (hd ε hε t ht x _).2.2)
  simpa only [tl_scale_state hU hε ht] using h1

private lemma tl_flow_box {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hU : IsExpandingFlow L₀ m B C₀ S U G X) {ε t : ℝ} (hε : 0 < ε) (ht : 0 ≤ t) :
    SFlow.StateMeas (scaleFlow ε U t) ∧ ∀ x, (scaleFlow ε U t x).InBox (min m B⁻¹) (max B m⁻¹) := by
  have hs := mul_nonneg hε.le ht
  obtain ⟨c1, c2, c3⟩ := tl_flow_state_meas hU hs
  have hc : Continuous fun x : ℝ => ε * x := by fun_prop
  exact ⟨⟨(c1.comp hc).measurable, (c2.comp hc).measurable, (c3.comp hc).measurable⟩, fun x =>
    AgeStart.inBox_mono_two (min_le_left _ _) (le_max_left _ _) (hU.box _ hs _)⟩

private lemma tl_flow_start_rel {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C₀ S U G X) :
    ∃ A ≥ (1 : ℝ), ∀ (p ε h : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      6 < p → ε ∈ Ioc (0 : ℝ) 1 → 0 ≤ h → ε * h ≤ 1 / 2 →
      IsSolution 1 p 0 (Icc 0 (ε ^ 2)⁻¹) f f₀ →
      relEnt (f 0) (flowGas (scaleFlow ε U) 0) ≤ ENNReal.ofReal h →
        ∃ y : ℝ → ℝ → ℝ, IsMassCoord 0 0 (Icc 0 (ε ^ 2)⁻¹) f y ∧
          relEnt (f 0) (refGas (G.scale ε) y 0) ≤ ENNReal.ofReal (A * (h + 1)) := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  obtain ⟨C, hC, hstart⟩ := Disp.disp_start hm hB
  obtain ⟨D, hD, hdist⟩ := tl_dist_sq hU hC
  obtain ⟨A, hA, hch⟩ := SFlow.relEnt_change (Disp.box_pos hm hB) (Disp.box_one (m := m) hB)
  refine ⟨A + A * D, by nlinarith, ?_⟩
  intro p ε h f f₀ hp hε hh _ hf he
  have hT : (0 : ℝ) ≤ (ε ^ 2)⁻¹ := by positivity
  have h0 : (0 : ℝ) ∈ Icc 0 (ε ^ 2)⁻¹ := ⟨le_rfl, hT⟩
  obtain ⟨y, hy, hym⟩ := SFlow.exists_measCoord 0 hp hT hf
  refine ⟨y, hy, ?_⟩
  have he0 : 0 < h + 1 := by linarith
  have he1 : relEnt (f 0) (flowGas (scaleFlow ε U) 0) ≤ ENNReal.ofReal (h + 1) :=
    he.trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨W, hW⟩ := hf.bounded _ ⟨hT, le_rfl⟩
  have hF := tl_disp_ref hU hε.1
  have hfm : Measurable (f 0) := hf.meas.comp measurable_prodMk_left
  have hX0 : tl_pos ε X 0 0 = 0 := by unfold tl_pos; rw [mul_zero, hU.base, mul_zero]
  have h1 := hstart 0 p (max W 0) (h + 1) 0 (G.scale ε) (tl_pos ε X) (scaleFlow ε U 0) (f 0) (y 0) hF hp (le_max_right _ _) hX0
    he0 (tl_scale_state hU hε.1 le_rfl) hfm (hf.nonneg 0 h0) ((hW 0 h0).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
    hy.base (hy.space 0 h0) he1
  have h2 := hdist ε hε.1 0 le_rfl (h + 1) he0 (y 0) (fun x => by
    have := h1 x
    rwa [sub_zero, ← zero_add |x|] at this)
  obtain ⟨m1, b1⟩ := tl_flow_box hU hε.1 (t := 0) le_rfl
  have hyt : Measurable (y 0) := hym.comp measurable_prodMk_left
  have h3 := hch (scaleFlow ε U 0) (fun x => (G.scale ε).state 0 (y 0 x)) (f 0) m1 (hF.stateMeas le_rfl hyt) b1
    (fun x => hF.box hm le_rfl _) hfm (hf.nonneg 0 h0) (h + 1) (D * (h + 1)) he0.le (by positivity) he1 (by
      refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) h2
      rw [AgeStart.stateDist_comm])
  have e : (A + A * D) * (h + 1) = A * (h + 1) + A * (D * (h + 1)) := by ring
  rw [e]
  exact h3

private lemma tl_flow_start {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C₀ S U G X) :
    ∃ A ≥ (1 : ℝ), ∀ (p ε h : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      6 < p → ε ∈ Ioc (0 : ℝ) 1 → 0 ≤ h → ε * h ≤ 1 / 2 →
      IsSolution 1 p 0 (Icc 0 (ε ^ 2)⁻¹) f f₀ →
      relEnt (f 0) (flowGas (scaleFlow ε U) 0) ≤ ENNReal.ofReal h →
        ∃ y : ℝ → ℝ → ℝ, IsMassCoord 0 0 (Icc 0 (ε ^ 2)⁻¹) f y ∧
          weightedEnt (G.scale ε) y f 0 ≤ ENNReal.ofReal (A * (h + 1)) := by
  obtain ⟨A, hA, ha⟩ := tl_flow_start_rel hU
  have hB := hU.one_le_B
  have hB' : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B * A, one_le_mul_of_one_le_of_one_le hB hA, ?_⟩
  intro p ε h f f₀ hp hε hh hsmall hf he
  obtain ⟨y, hy, hb⟩ := ha p ε h f f₀ hp hε hh hsmall hf he
  refine ⟨y, hy, ?_⟩
  apply (tl_weight_comparison hU hε.1 le_rfl f y).1.trans
  rw [mul_assoc B A, ENNReal.ofReal_mul hB']
  exact mul_le_mul_of_nonneg_left hb bot_le

private lemma tl_flow_displacement_rel {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C₀ S U G X) (K : ℝ) (hK : 1 ≤ K) :
    ∃ D ≥ (1 : ℝ), ∀ (p ε E : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      6 < p → ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ E → ε * E ≤ K →
      IsSolution 1 p 0 (Icc 0 (ε ^ 2)⁻¹) f f₀ →
      IsMassCoord 0 0 (Icc 0 (ε ^ 2)⁻¹) f y →
      (∀ t ∈ Icc 0 (ε ^ 2)⁻¹, relEnt (f t) (refGas (G.scale ε) y t) ≤ ENNReal.ofReal E) →
        ∀ t ∈ Icc 0 (ε ^ 2)⁻¹,
          relEnt (f t) (flowGas (scaleFlow ε U) t) ≤ ENNReal.ofReal (D * E) := by
  have hm := hU.m_pos
  have hB := hU.one_le_B
  obtain ⟨C, hC, hmain⟩ := Disp.disp_main hm hB
  obtain ⟨D, hD, hdist⟩ := tl_dist_sq hU hC
  obtain ⟨A, hA, hch⟩ := SFlow.relEnt_change (Disp.box_pos hm hB) (Disp.box_one (m := m) hB)
  refine ⟨A + A * D, by nlinarith, ?_⟩
  intro p ε E f f₀ y hp hε hE _ hf hy hent t ht
  have hE0 : 0 < E := by linarith
  have hT : (0 : ℝ) ≤ (ε ^ 2)⁻¹ := by positivity
  have hF := tl_disp_ref hU hε.1
  have hX0 : tl_pos ε X 0 0 = 0 := by unfold tl_pos; rw [mul_zero, hU.base, mul_zero]
  have h1 := hmain 0 (ε ^ 2)⁻¹ p 0 E (G.scale ε) (tl_pos ε X) f f₀ y hF hp hX0 hE0 hf hy hent t ht
  have h2 := hdist ε hε.1 t ht.1 E hE0 (y t) (fun x => by
    have := h1 x
    rwa [sub_zero, sub_zero] at this)
  obtain ⟨m1, b1⟩ := tl_flow_box hU hε.1 ht.1
  obtain ⟨y', hyc, hye, -⟩ := Disp.massCoord_clamp hT hy
  have hyt : Measurable (y t) := by
    rw [← hye t ht]
    exact hyc.measurable.comp measurable_prodMk_left
  have hfm : Measurable (f t) := hf.meas.comp measurable_prodMk_left
  have h3 := hch (fun x => (G.scale ε).state t (y t x)) (scaleFlow ε U t) (f t) (hF.stateMeas ht.1 hyt) m1
    (fun x => hF.box hm ht.1 _) b1 hfm (hf.nonneg t ht) E (D * E) hE0.le (by positivity) (hent t ht) h2
  have e : (A + A * D) * E = A * E + A * (D * E) := by ring
  rw [e]
  exact h3

private lemma tl_flow_displacement {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C₀ S U G X) (K : ℝ) (hK : 1 ≤ K) :
    ∃ D ≥ (1 : ℝ), ∀ (p ε E : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      6 < p → ε ∈ Ioc (0 : ℝ) 1 → 1 ≤ E → ε * E ≤ K →
      IsSolution 1 p 0 (Icc 0 (ε ^ 2)⁻¹) f f₀ →
      IsMassCoord 0 0 (Icc 0 (ε ^ 2)⁻¹) f y →
      (∀ t ∈ Icc 0 (ε ^ 2)⁻¹, weightedEnt (G.scale ε) y f t ≤ ENNReal.ofReal E) →
        ∀ t ∈ Icc 0 (ε ^ 2)⁻¹,
          relEnt (f t) (flowGas (scaleFlow ε U) t) ≤ ENNReal.ofReal (D * E) := by
  let b := max 1 m⁻¹
  have hb : 1 ≤ b := le_max_left _ _
  have hb' : 0 ≤ b := zero_le_one.trans hb
  obtain ⟨D, hD, hd⟩ := tl_flow_displacement_rel hU (b * K)
    (one_le_mul_of_one_le_of_one_le hb hK)
  refine ⟨D * b, one_le_mul_of_one_le_of_one_le hD hb, ?_⟩
  intro p ε E f f₀ y hp hε hE hsmall hf hy hw t ht
  have hsmall' : ε * (b * E) ≤ b * K := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hsmall hb'
  have he : ∀ q ∈ Icc 0 (ε ^ 2)⁻¹,
      relEnt (f q) (refGas (G.scale ε) y q) ≤ ENNReal.ofReal (b * E) := by
    intro q hq
    apply (tl_weight_comparison hU hε.1 hq.1 f y).2.trans
    rw [ENNReal.ofReal_mul hb']
    exact mul_le_mul_of_nonneg_left (hw q hq) bot_le
  rw [mul_assoc D b]
  exact hd p ε (b * E) f f₀ y hp hε (one_le_mul_of_one_le_of_one_le hb hE)
    hsmall' hf hy he t ht

private lemma tl_scaled_first (H : CitedInputs)
    {L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hU : IsExpandingFlow L₀ m B C₀ S U G X) {c : RefList} (hc : c.Good)
    (hadm : ∀ ε ∈ Ioc (0 : ℝ) 1,
      (∀ δ₁ ≥ (0 : ℝ), IsAdmRef c δ₁ ε (Icc 0 (ε ^ 2)⁻¹) (G.scale ε)) ∧
      RefH2 c.C c.ϖ ε (Icc 0 (ε ^ 2)⁻¹) (G.scale ε) ∧ ∀ t ≥ 0, ∀ y, (G.scale ε).r₀ t y = 0) :
    ∃ c₄ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ (p ε h : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      6 < p → ε ∈ Ioc (0 : ℝ) c₄ → 0 ≤ h → ε * h ≤ 1 / 2 →
      IsSolution 1 p 0 (Icc 0 (ε ^ 2)⁻¹) f f₀ →
      relEnt (f 0) (flowGas (scaleFlow ε U) 0) ≤ ENNReal.ofReal h →
        ∀ t ∈ Icc 0 (ε ^ 2)⁻¹,
          relEnt (f t) (flowGas (scaleFlow ε U) t) ≤ ENNReal.ofReal (C * (h + 1)) := by
  obtain ⟨A, hA, ha⟩ := tl_flow_start hU
  obtain ⟨δ, hδ, hbal⟩ := entropy_balance_uniform H hc
  obtain ⟨c₄, hc₄, W, hW, hw⟩ := hbal (2 * A) (by linarith)
  let M := W * (A + 1)
  have hA' : 0 < A := by linarith
  have hW' : 0 < W := by linarith
  have hM : 1 ≤ M := by
    unfold M
    nlinarith
  have hM' : 0 < M := by linarith
  obtain ⟨D, hD, hd⟩ := tl_flow_displacement hU (2 * M) (by linarith)
  refine ⟨c₄, hc₄, D * M, one_le_mul_of_one_le_of_one_le hD hM, ?_⟩
  intro p ε h f f₀ hp hε hh hsmall hf he t ht
  have hε' : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans hc₄.2⟩
  have hεp := hε.1
  have hε1 := hε'.2
  have hsum : ε * (h + 1) ≤ 2 := by nlinarith
  obtain ⟨y, hy, hstart⟩ := ha p ε h f f₀ hp hε' hh hsmall hf he
  obtain ⟨hr, _, hz⟩ := hadm ε hε'
  have hR := hr δ hδ.le
  have hsmall' : ε * (A * (h + 1)) ≤ 2 * A := by
    calc
      ε * (A * (h + 1)) = ε * (h + 1) * A := by ring
      _ ≤ 2 * A := mul_le_mul_of_nonneg_right hsum hA'.le
  have hzero : (0 : ℝ) ∈ Icc 0 (ε ^ 2)⁻¹ := ⟨le_rfl, by positivity⟩
  obtain ⟨d, _, _, _, hstrong⟩ :=
    hw ε (A * (h + 1)) p 0 0 (Icc 0 (ε ^ 2)⁻¹) (Icc 0 (ε ^ 2)⁻¹)
      (G.scale ε) f f₀ y hR hε.2 (by positivity) hsmall' hp hR.conn hzero
      (Set.Subset.refl _) (fun _ hs => hs.1) hf hy hstart
  have hweight : ∀ q ∈ Icc 0 (ε ^ 2)⁻¹,
      weightedEnt (G.scale ε) y f q ≤ ENNReal.ofReal (M * (h + 1)) := by
    intro q hq
    have hb := hstrong (fun r hr' => hz r hr'.1) q hq
    calc
      weightedEnt (G.scale ε) y f q ≤
          weightedEnt (G.scale ε) y f q + (∫⁻ s in Icc 0 q, d s) :=
        le_add_of_nonneg_right bot_le
      _ ≤ ENNReal.ofReal (W * (A * (h + 1) + 1)) := hb
      _ ≤ ENNReal.ofReal (M * (h + 1)) := by
        apply ENNReal.ofReal_le_ofReal
        unfold M
        nlinarith [mul_nonneg hW'.le hh]
  have hE : 1 ≤ M * (h + 1) :=
    one_le_mul_of_one_le_of_one_le hM (by linarith)
  have hEK : ε * (M * (h + 1)) ≤ 2 * M := by
    calc
      ε * (M * (h + 1)) = ε * (h + 1) * M := by ring
      _ ≤ 2 * M := mul_le_mul_of_nonneg_right hsum hM'.le
  have hb := hd p ε (M * (h + 1)) f f₀ y hp hε' hE hEK hf hy hweight t ht
  rw [mul_assoc D M]
  exact hb

/-- The first part of Case 2 in Section 11.3: `H ≤ 1/2` and `ε` is small. Up to the time `ε⁻¹` (in the units of the mean free path
`ε⁻²`) the entropy relative to the flow is at most `C (H + ε)`. The reference is the flow in its mass coordinate. -/
theorem limit_flow_first (H : CitedInputs) {L₀ : ℝ} {S : ℝ → State} (hS : IsExpandingDatum L₀ S) :
    ∃ (m B : ℝ) (C₀ : ℕ → ℝ) (U : ℝ → ℝ → State) (G : Ref) (X : ℝ → ℝ → ℝ), IsExpandingFlow L₀ m B C₀ S U G X ∧
      ∃ c₄ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ (p ε : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), 6 < p → ε ∈ Ioc (0 : ℝ) c₄ →
        relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (1 / 2) → IsSolution ε p 0 (Ici 0) f f₀ → ∀ t ∈ Icc 0 ε⁻¹,
          relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal C * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal ε) := by
  obtain ⟨m, B, C₀, U, G, X, hU, c, hc, _, hadm⟩ := expanding_admissible hS
  obtain ⟨c₄, hc₄, C, hC, hb⟩ := tl_scaled_first H hU hc hadm
  refine ⟨m, B, C₀, U, G, X, hU, c₄, hc₄, C, hC, ?_⟩
  intro p ε f f₀ hp hε he hf t ht
  have hεp := hε.1
  have hC' : 0 ≤ C := by linarith
  obtain ⟨h, hh, heq⟩ := tl_ent_real (he.trans_lt ENNReal.ofReal_lt_top)
  have hhalf : h ≤ 1 / 2 := by
    rw [heq] at he
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp he
  have hF := (isSolution_mfp_Ici hεp).mp hf
  have hF' := tl_restart hp (s := 0) (T := (ε ^ 2)⁻¹) le_rfl (by positivity) hF
  have hi : relEnt (f 0) (flowGas U 0) ≤ ENNReal.ofReal h := by
    rw [tl_ent_zero hf, heq]
  have hi' := tl_ent_units_le hεp hi
  rw [← tl_units_time hεp, tl_flow_time hεp, zero_div] at hi'
  have hsmall : ε * (h / ε) ≤ 1 / 2 := by
    rw [mul_div_cancel₀ _ hεp.ne']
    exact hhalf
  have ht' : t / ε ∈ Icc 0 (ε ^ 2)⁻¹ := by
    refine ⟨div_nonneg ht.1 hεp.le, ?_⟩
    calc
      t / ε ≤ ε⁻¹ / ε := div_le_div_of_nonneg_right ht.2 hεp.le
      _ = (ε ^ 2)⁻¹ := by
        field_simp
  have hscaled := hb p ε (h / ε) (mfp ε f) (mfp ε f 0) hp hε
    (div_nonneg hh hεp.le) hsmall hF' hi' (t / ε) ht'
  rw [heq, tl_factor hC' hh hεp.le]
  apply tl_ent_back hεp
  rw [← tl_units_time hεp, tl_flow_time hεp]
  exact hscaled

private lemma tl_smooth_identify (H : CitedInputs) {U V : ℝ → ℝ → State}
    (hu : ∀ T > 0, ∃ L : ℝ, IsSmoothFlow T L U)
    (hv : ∀ T > 0, ∃ L : ℝ, IsSmoothFlow T L V)
    (h0 : V 0 = U 0) :
    ∀ t ≥ 0, flowGas V t = flowGas U t := by
  intro t ht
  have hT : 0 < t + 1 := by linarith
  obtain ⟨L, hL⟩ := hu (t + 1) hT
  obtain ⟨M, hM⟩ := hv (t + 1) hT
  have heq : V t = U t := smooth_flow_unique H hM hL h0 t ⟨ht, by linarith⟩
  funext z
  simp only [flowGas, heq]

private lemma tl_flow_exists (H : CitedInputs) {L₀ m B : ℝ} {C₀ : ℕ → ℝ}
    {S : ℝ → State} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hS : IsExpandingDatum L₀ S) (hU : IsExpandingFlow L₀ m B C₀ S U G X)
    {p ε : ℝ} (hp : 6 < p) (hε : ε ∈ Ioc (0 : ℝ) 1)
    {f₀ : Phase → ℝ} (hf₀ : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z)
    (hn : phaseNorm p f₀ < ⊤) (he : relEnt f₀ (flowGas U 0) < ⊤) :
    ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) f f₀ ∧
      ∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t := by
  obtain ⟨D, _, hd⟩ := tl_change hS hU
  obtain ⟨K, hK, hk⟩ := tl_profile_bound hS hU
  obtain ⟨h, hh, heq⟩ := tl_ent_real he
  have hdist := hk 0 le_rfl 1 (by norm_num)
  have hcomp := (hd 0 le_rfl (K * 1) (by linarith) hdist f₀ hf₀ h0 h hh).1 heq.le
  have hwave := hcomp.trans_lt ENNReal.ofReal_lt_top
  have hL : (S (-L₀)).InBox m B := by
    simpa only [hU.init] using hU.box 0 le_rfl (-L₀)
  have hR : (S L₀).InBox m B := by
    simpa only [hU.init] using hU.box 0 le_rfl L₀
  obtain ⟨_, hw⟩ := limit_waves H (B := B) hU.m_pos
  obtain ⟨f, hf, hu, _⟩ :=
    hw (S (-L₀)) (S L₀) hU.conn hL hR hU.boxM p hp ε hε f₀ hf₀ h0 hn hwave
  exact ⟨f, hf, hu⟩

private lemma tl_flow_all (H : CitedInputs) {L₀ m B : ℝ} {C₀ : ℕ → ℝ}
    {S : ℝ → State} {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ}
    (hS : IsExpandingDatum L₀ S) (hU : IsExpandingFlow L₀ m B C₀ S U G X)
    {c₄ A : ℝ} (hc₄ : c₄ ∈ Ioc (0 : ℝ) 1) (hA : 1 ≤ A)
    (hfirst : ∀ (p ε : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), 6 < p →
      ε ∈ Ioc (0 : ℝ) c₄ → relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (1 / 2) →
      IsSolution ε p 0 (Ici 0) f f₀ → ∀ t ∈ Icc 0 ε⁻¹,
        relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal A *
          (relEnt f₀ (flowGas U 0) + ENNReal.ofReal ε)) :
    ∃ C : ℝ, ∀ (p ε : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ),
      6 < p → ε ∈ Ioc (0 : ℝ) 1 → relEnt f₀ (flowGas U 0) < ⊤ →
      IsSolution ε p 0 (Ici 0) f f₀ → ∀ t ≥ 0,
        relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal C *
          (relEnt f₀ (flowGas U 0) + ENNReal.ofReal ε) := by
  obtain ⟨L, hL, hl⟩ := limit_flow_large H hS hU
  obtain ⟨W, hW, hw⟩ := tl_transfer H hS hU
  let δ := min (1 / 2 : ℝ) c₄
  have hδ : 0 < δ := lt_min (by norm_num) hc₄.1
  have hA' : 0 < A := by linarith
  have hL' : 0 < L := by linarith
  have hW' : 0 < W := by linarith
  let C := max A (max (W * (A + 1)) (L * (1 + δ⁻¹)))
  have hCA : A ≤ C := le_max_left _ _
  have hCW : W * (A + 1) ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCL : L * (1 + δ⁻¹) ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC : 0 < C := hA'.trans_le hCA
  refine ⟨C, ?_⟩
  intro p ε f f₀ hp hε he hf t ht
  have hεp := hε.1
  obtain ⟨h, hh, heq⟩ := tl_ent_real he
  rw [heq, tl_factor hC.le hh hεp.le]
  by_cases hsmall : h + ε ≤ δ
  · have hh' : h ≤ 1 / 2 :=
      (le_add_of_nonneg_right hεp.le).trans (hsmall.trans (min_le_left _ _))
    have hε' : ε ∈ Ioc (0 : ℝ) c₄ :=
      ⟨hεp, (le_add_of_nonneg_left hh).trans (hsmall.trans (min_le_right _ _))⟩
    have he' : relEnt f₀ (flowGas U 0) ≤ ENNReal.ofReal (1 / 2) := by
      rw [heq]
      exact ENNReal.ofReal_le_ofReal hh'
    have hb : ∀ q ∈ Icc 0 ε⁻¹,
        relEnt (f q) (flowGas U q) ≤ ENNReal.ofReal (A * (h + ε)) := by
      intro q hq
      have hq' := hfirst p ε f f₀ hp hε' he' hf q hq
      rw [heq, tl_factor hA'.le hh hεp.le] at hq'
      exact hq'
    rcases le_total t ε⁻¹ with ht' | ht'
    · apply (hb t ⟨ht, ht'⟩).trans
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hCA (by positivity))
    · have hs : 0 ≤ ε⁻¹ := by positivity
      have hdecay : 1 / max 1 ε⁻¹ ≤ ε := by
        calc
          1 / max 1 ε⁻¹ ≤ 1 / ε⁻¹ :=
            one_div_le_one_div_of_le (by positivity) (le_max_right _ _)
          _ = ε := by simp
      have hlate := hw p ε ε⁻¹ t (A * (h + ε)) ε f f₀ hp hεp hs ht'
        (by positivity) le_rfl hdecay hf (hb ε⁻¹ ⟨hs, le_rfl⟩)
      apply hlate.trans
      apply ENNReal.ofReal_le_ofReal
      calc
        W * (A * (h + ε) + ε) ≤ W * (A * (h + ε) + (h + ε)) := by
          gcongr
          linarith
        _ = W * (A + 1) * (h + ε) := by ring
        _ ≤ C * (h + ε) := mul_le_mul_of_nonneg_right hCW (by positivity)
  · have hbig : δ ≤ h + ε := (lt_of_not_ge hsmall).le
    have h₁ : 1 ≤ δ⁻¹ * (h + ε) := by
      calc
        (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
        _ ≤ δ⁻¹ * (h + ε) := mul_le_mul_of_nonneg_left hbig (by positivity)
    have hb := hl p ε f f₀ hp hε hf t ht
    rw [heq, ← ENNReal.ofReal_one, tl_factor hL'.le hh zero_le_one] at hb
    apply hb.trans
    apply ENNReal.ofReal_le_ofReal
    calc
      L * (h + 1) ≤ L * ((h + ε) + δ⁻¹ * (h + ε)) := by
        apply mul_le_mul_of_nonneg_left _ hL'.le
        linarith
      _ = L * (1 + δ⁻¹) * (h + ε) := by ring
      _ ≤ C * (h + ε) := mul_le_mul_of_nonneg_right hCL (by positivity)

/-- **Theorem 1.11** for an expanding flow, `theorem_1_11_flow` in Theorems.lean. -/
theorem limit_flow (H : CitedInputs) {L₀ : ℝ} {U : ℝ → ℝ → State} (hS : IsExpandingDatum L₀ (U 0))
    (hU : ∀ T > 0, ∃ L : ℝ, IsSmoothFlow T L U) :
    ∃ C : ℝ, ∀ p > (6 : ℝ), ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      phaseNorm p f₀ < ⊤ → relEnt f₀ (flowGas U 0) < ⊤ →
        ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) f f₀ ∧
          (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) g f₀ → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
          ∀ t ≥ 0, relEnt (f t) (flowGas U t) ≤
            ENNReal.ofReal C * (relEnt f₀ (flowGas U 0) + ENNReal.ofReal ε) := by
  obtain ⟨m, B, C₀, V, G, X, hV, c₄, hc₄, A, hA, hfirst⟩ :=
    limit_flow_first H hS
  have heq := tl_smooth_identify H hU hV.flow hV.init
  obtain ⟨C, hc⟩ := tl_flow_all H hS hV hc₄ hA hfirst
  refine ⟨C, ?_⟩
  intro p hp ε hε f₀ hf₀ h0 hn he
  have heV : relEnt f₀ (flowGas V 0) < ⊤ := by
    rw [heq 0 le_rfl]
    exact he
  obtain ⟨f, hf, hu⟩ := tl_flow_exists H hS hV hp hε hf₀ h0 hn heV
  refine ⟨f, hf, hu, ?_⟩
  intro t ht
  have hb := hc p ε f f₀ hp hε heV hf t ht
  rw [heq t ht, heq 0 le_rfl] at hb
  exact hb

end GasFollowsEuler
