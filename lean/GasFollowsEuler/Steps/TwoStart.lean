-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoFan

public import GasFollowsEuler.Steps.TwoDefs

public import GasFollowsEuler.Steps.Start

public import GasFollowsEuler.Steps.TwoStartAux

import GasFollowsEuler.Steps.StartAux

import GasFollowsEuler.Steps.ExpandingRefAux

import Mathlib.Tactic

@[expose] public section

/-!
# The entropy at the initial time (Lemma 9.3)
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The state of the rarefaction wave of the age `t` at the point `x`; for `t = 0` it is the jump. -/
noncomputable def agedState (L R : State) (t x : ℝ) : State :=
  if t = 0 then (if x < 0 then L else R) else centeredWave L R (x / t)

theorem agedGas_eq (L R : State) (t : ℝ) (z : Phase) : agedGas L R t z = (agedState L R t z.1).gas z.2 := by
  unfold agedGas agedState jumpGas waveGas
  split_ifs <;> rfl

open AgeStart in
/-- The states of the wave of any age, in both coordinates, lie in a box and are measurable. -/
private lemma aged_props {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ K₀ ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B → ∀ t₀ ≥ 0,
      (∀ x, (agedState L R t₀ x).InBox (m / K₀) (K₀ * B)) ∧ (∀ y, (agedMass L R t₀ y).InBox (m / K₀) (K₀ * B)) ∧
      (Measurable (fun x => (agedState L R t₀ x).ρ) ∧ Measurable (fun x => (agedState L R t₀ x).u) ∧
        Measurable fun x => (agedState L R t₀ x).θ) ∧
      (Measurable (fun x => (agedMass L R t₀ x).ρ) ∧ Measurable (fun x => (agedMass L R t₀ x).u) ∧
        Measurable fun x => (agedMass L R t₀ x).θ) := by
  obtain ⟨K₀, hK₀, hwave⟩ := centered_wave_props hm hB
  have hK₀p : 0 < K₀ := by linarith
  refine ⟨K₀, hK₀, fun L R hLR hL hR hM t₀ ht₀ => ?_⟩
  obtain ⟨-, w2, w3, w4, w5, -, -, -, -⟩ := hwave L R hLR hL hR hM
  have a1 : m / K₀ ≤ m := div_le_self hm.le hK₀
  have a2 : B ≤ K₀ * B := le_mul_of_one_le_left (by linarith) hK₀
  rcases eq_or_ne t₀ 0 with rfl | h0
  · have e1 : ∀ x, agedState L R 0 x = if x < 0 then L else R := fun x => ite_eq_left rfl
    have e2 : ∀ x, agedMass L R 0 x = if x < 0 then L else R := fun x => ite_eq_left rfl
    have hb : ∀ x : ℝ, (if x < 0 then L else R).InBox (m / K₀) (K₀ * B) := fun x => by
      split_ifs
      · exact inBox_mono_two a1 a2 hL
      · exact inBox_mono_two a1 a2 hR
    have hms : ∀ φ : State → ℝ, Measurable fun x : ℝ => φ (if x < 0 then L else R) := fun φ => by
      have : (fun x : ℝ => φ (if x < 0 then L else R)) = fun x => if x < 0 then φ L else φ R := by
        funext x; split_ifs <;> rfl
      rw [this]
      exact Measurable.ite measurableSet_Iio measurable_const measurable_const
    simp only [e1, e2]
    exact ⟨hb, hb, ⟨hms State.ρ, hms State.u, hms State.θ⟩, ⟨hms State.ρ, hms State.u, hms State.θ⟩⟩
  · have e1 : ∀ x, agedState L R t₀ x = centeredWave L R (x / t₀) := fun x => ite_eq_right h0
    have e2 : ∀ x, agedMass L R t₀ x = massWave L R (x / t₀) := fun x => ite_eq_right h0
    obtain ⟨c1, c2, c3⟩ := continuous_states hK₀p.le w4
    obtain ⟨d1, d2, d3⟩ := continuous_states hK₀p.le w5
    have hdiv : Continuous (fun x : ℝ => x / t₀) := continuous_id.div_const t₀
    simp only [e1, e2]
    exact ⟨fun x => w3 _, fun x => w2 _, ⟨(d1.comp hdiv).measurable, (d2.comp hdiv).measurable, (d3.comp hdiv).measurable⟩,
      ⟨(c1.comp hdiv).measurable, (c2.comp hdiv).measurable, (c3.comp hdiv).measurable⟩⟩

/-- The entropy of the datum relative to the wave, as a function of `x`. -/
private noncomputable def entX (L R : State) (t₀ : ℝ) (f₀ : Phase → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ v, ENNReal.ofReal (relDensity (f₀ (x, v)) ((agedState L R t₀ x).gas v))

open AgeStart in
/-- The data on the line. -/
private lemma exists_dat {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C r₀ : ℝ, 1 ≤ C ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧ ∀ (h t₀ : ℝ) (L R : State) (f₀ : Phase → ℝ) (y₀ : ℝ → ℝ), 0 ≤ h → 0 ≤ t₀ →
      RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B → Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      y₀ (t₀ * (massWave L R 0).u) = 0 → (∀ x x', y₀ x' - y₀ x = ∫ r in x..x', dens (fun v => f₀ (r, v))) →
      relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h →
        AgeDat C r₀ h (t₀ * (massWave L R 0).u) (fun x => dens fun v => f₀ (x, v)) (fun x => (agedState L R t₀ x).ρ)
          (entX L R t₀ f₀) y₀ := by
  obtain ⟨K₀, hK₀, hprops⟩ := aged_props hm hB
  have hK₀p : 0 < K₀ := by linarith
  have hmK : 0 < m / K₀ := by positivity
  have hB' : 1 ≤ K₀ * B := one_le_mul_of_one_le_of_one_le hK₀ hB
  obtain ⟨C, hC, hchange⟩ := change_reference hmK hB'
  refine ⟨C, min (m / K₀) 1, hC, lt_min hmK one_pos, min_le_right _ _, ?_⟩
  intro h t₀ L R f₀ y₀ h0 ht₀ hLR hL hR hM hfm hf0 hy0 hysp hent
  obtain ⟨b1, -, ⟨m1, m2, m3⟩, -⟩ := hprops L R hLR hL hR hM t₀ ht₀
  have hwm : Measurable (agedGas L R t₀) := by
    rw [show agedGas L R t₀ = fun z : Phase => (agedState L R t₀ z.1).gas z.2 from funext (agedGas_eq L R t₀)]
    exact gas_meas (S := agedState L R t₀) m1 m2 m3
  have hrelm : Measurable (fun z : Phase => ENNReal.ofReal (relDensity (f₀ z) (agedGas L R t₀ z))) := by
    unfold relDensity
    exact (((hfm.mul (Real.measurable_log.comp (hfm.div hwm))).sub hfm).add hwm).ennreal_ofReal
  have hrelm' : Measurable (fun z : Phase => ENNReal.ofReal (relDensity (f₀ z) ((agedState L R t₀ z.1).gas z.2))) := by
    simpa only [agedGas_eq] using hrelm
  have hEm : Measurable (entX L R t₀ f₀) :=
    Measurable.lintegral_prod_right' (f := fun z : Phase => ENNReal.ofReal (relDensity (f₀ z) ((agedState L R t₀ z.1).gas z.2))) hrelm'
  exact
    { C1 := hC
      r0 := lt_min hmK one_pos
      r1 := min_le_right _ _
      h0 := h0
      ρm := (hfm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3))).measurable
      ρ0 := fun x => integral_nonneg fun v => hf0 _
      mR := m1
      iR := fun a b => by
        refine (intervalIntegrable_const (c := K₀ * B) (μ := volume)).mono_fun m1.aestronglyMeasurable
          (Eventually.of_forall fun x => ?_)
        change |(agedState L R t₀ x).ρ| ≤ |K₀ * B|
        rw [abs_of_nonneg (hmK.le.trans (b1 x).1), abs_of_nonneg (by linarith)]
        exact (b1 x).2.1
      Rge := fun x => (min_le_left _ _).trans (b1 x).1
      Em := hEm
      Eint := by
        refine le_trans (le_of_eq ?_) hent
        unfold relEnt entX
        rw [Measure.volume_eq_prod, lintegral_prod _ hrelm.aemeasurable]
        simp only [agedGas_eq]
      young := fun x s hs => by
        have hb := b1 x
        have hfx : Measurable fun v => f₀ (x, v) := hfm.comp measurable_prodMk_left
        exact young_dens hC (hmK.trans_le hb.1) (hmK.trans_le hb.2.2.2.1) hfx (hchange _ _ _ hb hb hfx fun v => hf0 _).2 hs
      y0 := hy0
      ysp := hysp }

open AgeStart in
/-- The part of the proof that compares the centered wave at the point `x` with the centered wave at the mass coordinate of the gas:
`∫ ς₁² dx ≤ C (h + 1)`, for every age `t₀ ≥ 0`. The constant depends only on the box. -/
theorem start_wave_part {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ (h t₀ : ℝ) (L R : State) (f₀ : Phase → ℝ) (y₀ : ℝ → ℝ), 0 ≤ h → 0 ≤ t₀ →
      RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B → Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
      y₀ (t₀ * (massWave L R 0).u) = 0 → (∀ x x', y₀ x' - y₀ x = ∫ r in x..x', dens (fun v => f₀ (r, v))) →
      relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h →
        ∫⁻ x, ENNReal.ofReal (stateDist (agedState L R t₀ x) (agedMass L R t₀ (y₀ x)) ^ 2) ≤ ENNReal.ofReal (C * (h + 1)) := by
  obtain ⟨C, r₀, hC, hr0, hr1, hdat⟩ := exists_dat hm hB
  obtain ⟨K₀, hK₀, hwave⟩ := centered_wave_props hm hB
  obtain ⟨K₁, hK₁, hprops⟩ := aged_props hm hB
  have hC0 : 0 < C := by linarith
  have hK₀p : 0 < K₀ := by linarith
  have hK₁p : 0 < K₁ := by linarith
  have hB0 : 0 < B := by linarith
  set A := 2 / r₀ * (K₀ + 2 * C / r₀) with hA
  have hA0 : 0 < A := by positivity
  refine ⟨2 * A * K₀ ^ 2 * (C + A) ^ 2 + (4 * (K₁ * B)) ^ 2 * (2 * A) + 1, ?_, ?_⟩
  · have : 0 ≤ 2 * A * K₀ ^ 2 * (C + A) ^ 2 + (4 * (K₁ * B)) ^ 2 * (2 * A) := by positivity
    linarith
  intro h t₀ L R f₀ y₀ h0 ht₀ hLR hL hR hM hfm hf0 hy0 hysp hent
  have H := hdat h t₀ L R f₀ y₀ h0 ht₀ hLR hL hR hM hfm hf0 hy0 hysp hent
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, -, -⟩ := hwave L R hLR hL hR hM
  obtain ⟨b1, b2, -, -⟩ := hprops L R hLR hL hR hM t₀ ht₀
  have hmK : 0 < m / K₀ := by positivity
  have hmK₁ : 0 < m / K₁ := by positivity
  obtain ⟨cρ, -, -⟩ := continuous_states hK₀p.le w4
  obtain ⟨dρ, -, -⟩ := continuous_states hK₀p.le w5
  -- the wave at `x` is the wave at its own mass coordinate
  have hWN : 0 < t₀ → ∀ x, agedState L R t₀ x =
      massWave L R ((∫ r in (t₀ * (massWave L R 0).u)..x, (agedState L R t₀ r).ρ) / t₀) := by
    intro hpos x
    have e1 : ∀ x, agedState L R t₀ x = centeredWave L R (x / t₀) := fun x => ite_eq_right hpos.ne'
    simp only [e1]
    exact wave_eq hpos w1 cρ (fun η => hmK.trans_le (w2 η).1) (fun η => (w2 η).2.1) dρ x
  have hMW : 0 < t₀ → ∀ y, agedMass L R t₀ y = massWave L R (y / t₀) := fun hpos y => ite_eq_right hpos.ne'
  rcases le_or_gt (h + 1) t₀ with ht | ht
  · have hpos : 0 < t₀ := by linarith
    have H' : StartDat C r₀ h t₀ (t₀ * (massWave L R 0).u) (fun x => dens fun v => f₀ (x, v)) (fun x => (agedState L R t₀ x).ρ)
        (entX L R t₀ f₀) y₀ :=
      { C1 := H.C1, r0 := H.r0, r1 := H.r1, h0 := H.h0, ht := ht, ρm := H.ρm, ρ0 := H.ρ0
        cR := by
          have e1 : ∀ x, agedState L R t₀ x = centeredWave L R (x / t₀) := fun x => ite_eq_right hpos.ne'
          simp only [e1]
          exact dρ.comp (continuous_id.div_const t₀)
        Rge := H.Rge, Em := H.Em, Eint := H.Eint, young := H.young, y0 := H.y0, ysp := H.ysp }
    have P1 := H'.wave_part hK₀p.le hA w4 w6 w7
    refine le_trans (le_of_eq (lintegral_congr fun x => ?_)) (P1.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [hWN hpos x, hMW hpos]
    · refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have : 0 ≤ (4 * (K₁ * B)) ^ 2 * (2 * A) := by positivity
      linarith
  · set x₀ := t₀ * (massWave L R 0).u with hx₀
    have hh : 0 < h + 1 := by linarith
    have hpt : ∀ x, ENNReal.ofReal (stateDist (agedState L R t₀ x) (agedMass L R t₀ (y₀ x)) ^ 2) ≤
        (Icc (x₀ - A * (h + 1)) (x₀ + A * (h + 1))).indicator (fun _ => ENNReal.ofReal ((4 * (K₁ * B)) ^ 2)) x := by
      intro x
      by_cases hx : x ∈ Icc (x₀ - A * (h + 1)) (x₀ + A * (h + 1))
      · rw [indicator_of_mem hx]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (stateDist_nonneg _ _) (stateDist_box hmK₁ (b1 x) (b2 _)) 2)
      · rw [indicator_of_notMem hx]
        obtain ⟨f1, f2⟩ := H.far hK₀p hA x
        have hKh : K₀ * t₀ ≤ K₀ * (h + 1) := by gcongr
        have hKh0 : 0 < K₀ * (h + 1) := by positivity
        have : agedState L R t₀ x = agedMass L R t₀ (y₀ x) := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hx
          rcases ht₀.eq_or_lt with h00 | hpos
          · have e0 : t₀ = 0 := h00.symm
            have ex : x₀ = 0 := by rw [hx₀, e0, zero_mul]
            have hAh : 0 < A * (h + 1) := by positivity
            unfold agedState agedMass
            rw [ite_eq_left e0, ite_eq_left e0]
            rcases hx with hx | hx
            · have := (f2 hx.le).2
              rw [ite_eq_left (by linarith), ite_eq_left (by linarith)]
            · have := (f1 hx.le).2
              rw [ite_eq_right (by linarith), ite_eq_right (by linarith)]
          · rw [hWN hpos x, hMW hpos]
            rcases hx with hx | hx
            · obtain ⟨g1, g2⟩ := f2 hx.le
              rw [w6 _ (by rw [div_le_iff₀ hpos]; linarith), w6 _ (by rw [div_le_iff₀ hpos]; linarith)]
            · obtain ⟨g1, g2⟩ := f1 hx.le
              rw [w7 _ (by rw [ge_iff_le, le_div_iff₀ hpos]; linarith), w7 _ (by rw [ge_iff_le, le_div_iff₀ hpos]; linarith)]
        rw [this, stateDist_self]
        simp
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (4 * (K₁ * B)) ^ 2 * (x₀ + A * (h + 1) - (x₀ - A * (h + 1))) = (4 * (K₁ * B)) ^ 2 * (2 * A) * (h + 1) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ hh.le
    have : 0 ≤ 2 * A * K₀ ^ 2 * (C + A) ^ 2 := by positivity
    linarith

open AgeStart in
/-- **Lemma 9.3.** If `H(f₀ | M^R(· / t₀, ·)) ≤ h`, then `𝓔(t₀) ≤ C(K₂) (h + ε⁻¹)`, for all `t₀ ≥ 0`. For `t₀ = 0` the wave is the jump. The
mass coordinate is zero at `x₀ = t₀ u^R(0)`. -/
theorem start_entropy {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ Ks ≥ (1 : ℝ), ∀ K₂ ≥ Ks, ∃ C ≥ (1 : ℝ), ∀ (p h t₀ ε : ℝ) (I : Set ℝ) (L R : State) (y : ℝ → ℝ → ℝ)
      (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), 6 < p → 0 ≤ h → 0 ≤ t₀ → ε ∈ Ioc (0 : ℝ) 1 → t₀ ∈ I →
      RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      IsSolution 1 p t₀ I f f₀ → IsMassCoord t₀ (t₀ * (massWave L R 0).u) I f y →
      relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h →
        weightedEnt (smoothWave L R K₂ ε) y f t₀ ≤ ENNReal.ofReal (C * (h + ε⁻¹)) := by
  obtain ⟨c, hc, Ks, hKs, Cδ, hCδ, hadm⟩ := smooth_wave_admissible hm hB
  obtain ⟨Ks', hKs', hfan⟩ := fan_distance hm hB
  obtain ⟨C, r₀, hC, hr0, hr1, hdat⟩ := exists_dat hm hB
  obtain ⟨Cw, hCw, hwp⟩ := start_wave_part hm hB
  obtain ⟨K₁, hK₁, hprops⟩ := aged_props hm hB
  refine ⟨max Ks Ks', le_max_of_le_left hKs, fun K₂ hK₂ => ?_⟩
  obtain ⟨Cf, hCf, hfan'⟩ := hfan K₂ ((le_max_right _ _).trans hK₂)
  have hC0 : 0 < C := by linarith
  have hK₁p : 0 < K₁ := by linarith
  have hB0 : 0 < B := by linarith
  have hcm := hc.m_pos
  have hcB : 0 < c.B := by linarith [hc.one_le_B]
  -- a box for all states
  set m' := min (m / K₁) (min c.m c.B⁻¹) with hm'
  set B' := max (K₁ * B) (max c.B c.m⁻¹) with hB'
  have hm'0 : 0 < m' := by rw [hm']; positivity
  have hB'1 : 1 ≤ B' := le_max_of_le_left (one_le_mul_of_one_le_of_one_le hK₁ hB)
  have a1 : m' ≤ m / K₁ := min_le_left _ _
  have a2 : m' ≤ c.m := (min_le_right _ _).trans (min_le_left _ _)
  have a3 : m' ≤ c.B⁻¹ := (min_le_right _ _).trans (min_le_right _ _)
  have a4 : K₁ * B ≤ B' := le_max_left _ _
  have a5 : c.B ≤ B' := (le_max_left _ _).trans (le_max_right _ _)
  have a6 : c.m⁻¹ ≤ B' := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨Cc, hCc, hchange⟩ := change_reference hm'0 hB'1
  have hCc0 : 0 < Cc := by linarith
  set K := 4 * B' with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith
  set C₁ := 2 * Cw + 2 * (2 / r₀ * Cf + 16 * C * K ^ 2 / r₀ ^ 2) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hCB : 0 ≤ c.B * (Cc + Cc * C₁) := by positivity
  refine ⟨c.B * (Cc + Cc * C₁) + 1, by linarith, ?_⟩
  intro p h t₀ ε I L R y f f₀ hp h0 ht₀ hε htI hLR hL hR hM hf hy hent
  have hε0 := hε.1
  have hεi : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε.2
  set F := smoothWave L R K₂ ε with hF
  have hA := (hadm L R hLR hL hR hM K₂ ((le_max_left _ _).trans hK₂) ε hε).1
  have hfm : Measurable (f t₀) := hf.meas.comp measurable_prodMk_left
  have hf0 : ∀ z, 0 ≤ f t₀ z := hf.nonneg t₀ htI
  have hent' : relEnt (f t₀) (agedGas L R t₀) ≤ ENNReal.ofReal h := by
    refine le_trans (le_of_eq ?_) hent
    unfold relEnt
    refine lintegral_congr_ae ?_
    filter_upwards [hf.init] with z hz
    rw [hz]
  have hy0 : y t₀ (t₀ * (massWave L R 0).u) = 0 := hy.base
  have H := hdat h t₀ L R (f t₀) (y t₀) h0 ht₀ hLR hL hR hM hfm hf0 hy0 (hy.space t₀ htI) hent'
  have P1 := hwp h t₀ L R (f t₀) (y t₀) h0 ht₀ hLR hL hR hM hfm hf0 hy0 (hy.space t₀ htI) hent'
  obtain ⟨b1, b2, ⟨m1, m2, m3⟩, ⟨n1, n2, n3⟩⟩ := hprops L R hLR hL hR hM t₀ ht₀
  have hbox1 : ∀ x, (agedState L R t₀ x).InBox m' B' := fun x => inBox_mono_two a1 a4 (b1 x)
  have hbox2 : ∀ x, (agedMass L R t₀ x).InBox m' B' := fun x => inBox_mono_two a1 a4 (b2 x)
  have ht' : t₀ ∈ Ici (0 : ℝ) := ht₀
  have hboxF : ∀ y', (F.state t₀ y').InBox m' B' := by
    intro y'
    obtain ⟨t1, t2⟩ := hA.box_τ t₀ ht' y'
    obtain ⟨t3, t4⟩ := hA.box_θ t₀ ht' y'
    refine ⟨a3.trans ?_, le_trans ?_ a6, (hA.box_u t₀ ht' y').trans a5, a2.trans t3, t4.trans a5⟩
    · exact inv_anti₀ (hcm.trans_le t1) t2
    · exact inv_anti₀ hcm t1
  -- the distance of the smooth wave from the centered wave
  set D : ℝ → ℝ := fun y' => stateDist (F.state t₀ y') (agedMass L R t₀ y') with hD
  have hD0 : ∀ y', 0 ≤ D y' := fun y' => stateDist_nonneg _ _
  have hDK : ∀ y', D y' ≤ K := fun y' => stateDist_box hm'0 (hboxF y') (hbox2 y')
  have hDi : (∫⁻ y', ENNReal.ofReal (D y' ^ 2)) ≤ ENNReal.ofReal (Cf / ε) := hfan' L R hLR hL hR hM ε hε t₀ ht₀
  have P2 := H.ref_part hK1 (by positivity) hD0 hDK hDi
  have hslice : ∀ {k : ℝ → ℝ → ℝ}, (∀ y', ContDiffAt ℝ 2 (Function.uncurry k) (t₀, y')) → Measurable (k t₀) := by
    intro k hk
    refine (continuous_iff_continuousAt.2 fun y' => ?_).measurable
    exact ContinuousAt.comp (g := Function.uncurry k) (f := fun y' => (t₀, y')) (hk y').continuousAt (by fun_prop)
  have hDm : Measurable D := by
    have e1 := hslice (hA.smooth_τ t₀ ht')
    have e2 := hslice (hA.smooth_u t₀ ht')
    have e3 := hslice (hA.smooth_θ t₀ ht')
    exact ((e1.inv.sub n1).abs.add (e2.sub n2).abs).add (e3.sub n3).abs
  have hymeas : Measurable (y t₀) := H.y_mono.measurable
  have P3 : (∫⁻ x, ENNReal.ofReal (stateDist (agedState L R t₀ x) (F.state t₀ (y t₀ x)) ^ 2)) ≤
      ENNReal.ofReal (C₁ * (h + ε⁻¹)) := by
    calc (∫⁻ x, ENNReal.ofReal (stateDist (agedState L R t₀ x) (F.state t₀ (y t₀ x)) ^ 2))
        ≤ ∫⁻ x, (ENNReal.ofReal 2 * ENNReal.ofReal (stateDist (agedState L R t₀ x) (agedMass L R t₀ (y t₀ x)) ^ 2)
            + ENNReal.ofReal 2 * ENNReal.ofReal (D (y t₀ x) ^ 2)) := by
          refine lintegral_mono fun x => ?_
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := stateDist_triangle (agedState L R t₀ x) (agedMass L R t₀ (y t₀ x)) (F.state t₀ (y t₀ x))
          rw [stateDist_comm (agedMass L R t₀ (y t₀ x))] at h1
          have h3 := stateDist_nonneg (agedState L R t₀ x) (F.state t₀ (y t₀ x))
          calc _ ≤ (stateDist (agedState L R t₀ x) (agedMass L R t₀ (y t₀ x)) + D (y t₀ x)) ^ 2 := pow_le_pow_left₀ h3 h1 2
            _ ≤ _ := by
              nlinarith [sq_nonneg (stateDist (agedState L R t₀ x) (agedMass L R t₀ (y t₀ x)) - D (y t₀ x))]
      _ = ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (stateDist (agedState L R t₀ x) (agedMass L R t₀ (y t₀ x)) ^ 2))
            + ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (D (y t₀ x) ^ 2)) := by
          have hq : Measurable (fun x => ENNReal.ofReal 2 * ENNReal.ofReal (D (y t₀ x) ^ 2)) :=
            ((hDm.comp hymeas).pow_const 2).ennreal_ofReal.const_mul _
          rw [lintegral_add_right _ hq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Cw * (h + 1))
            + ENNReal.ofReal 2 * ENNReal.ofReal (2 / r₀ * (Cf / ε) + 16 * C * K ^ 2 / r₀ ^ 2 * h) := by
          gcongr
      _ ≤ ENNReal.ofReal (C₁ * (h + ε⁻¹)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have q1 : 0 ≤ 2 / r₀ * Cf := by positivity
          have q2 : 0 ≤ 16 * C * K ^ 2 / r₀ ^ 2 := by positivity
          have e1 : 2 / r₀ * (Cf / ε) = 2 / r₀ * Cf * ε⁻¹ := by rw [div_eq_mul_inv Cf ε]; ring
          rw [hC₁, e1]
          have r1 := mul_nonneg q1 h0
          have r2 := mul_nonneg q2 (by linarith : 0 ≤ ε⁻¹)
          have r3 : Cw * (h + 1) ≤ Cw * (h + ε⁻¹) := by gcongr
          nlinarith
  -- the change of the reference at each point
  have P4 : ∀ x, (∫⁻ v, ENNReal.ofReal (relDensity (f t₀ (x, v)) ((F.state t₀ (y t₀ x)).gas v))) ≤
      ENNReal.ofReal Cc * entX L R t₀ (f t₀) x + ENNReal.ofReal Cc *
        ENNReal.ofReal (stateDist (agedState L R t₀ x) (F.state t₀ (y t₀ x)) ^ 2) := by
    intro x
    rw [← ENNReal.ofReal_mul hCc0.le]
    exact (hchange _ _ _ (hbox1 x) (hboxF (y t₀ x)) (hfm.comp measurable_prodMk_left) fun v => hf0 _).1
  calc weightedEnt F y f t₀
      ≤ ∫⁻ z : Phase, ENNReal.ofReal c.B * ENNReal.ofReal (relDensity (f t₀ z) (refGas F y t₀ z)) := by
        refine lintegral_mono fun z => ?_
        obtain ⟨t3, t4⟩ := hA.box_θ t₀ ht' (y t₀ z.1)
        rw [ENNReal.ofReal_mul (hcm.le.trans t3)]
        gcongr
    _ = ENNReal.ofReal c.B * ∫⁻ z : Phase, ENNReal.ofReal (relDensity (f t₀ z) (refGas F y t₀ z)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c.B * ∫⁻ x, ∫⁻ v, ENNReal.ofReal (relDensity (f t₀ (x, v)) (refGas F y t₀ (x, v))) := by
        gcongr
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_le _
    _ ≤ ENNReal.ofReal c.B * ∫⁻ x, (ENNReal.ofReal Cc * entX L R t₀ (f t₀) x + ENNReal.ofReal Cc *
          ENNReal.ofReal (stateDist (agedState L R t₀ x) (F.state t₀ (y t₀ x)) ^ 2)) := by
        gcongr with x
        exact P4 x
    _ = ENNReal.ofReal c.B * (ENNReal.ofReal Cc * (∫⁻ x, entX L R t₀ (f t₀) x) + ENNReal.ofReal Cc *
          ∫⁻ x, ENNReal.ofReal (stateDist (agedState L R t₀ x) (F.state t₀ (y t₀ x)) ^ 2)) := by
        rw [lintegral_add_left (H.Em.const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal c.B * (ENNReal.ofReal Cc * ENNReal.ofReal h + ENNReal.ofReal Cc * ENNReal.ofReal (C₁ * (h + ε⁻¹))) := by
        gcongr
        exact H.Eint
    _ = ENNReal.ofReal (c.B * (Cc * h + Cc * (C₁ * (h + ε⁻¹)))) := by
        rw [← ENNReal.ofReal_mul hCc0.le, ← ENNReal.ofReal_mul hCc0.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hcB.le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have q : 0 ≤ c.B * Cc * ε⁻¹ := by positivity
        have q' : 0 ≤ h + ε⁻¹ := by positivity
        nlinarith

end GasFollowsEuler
