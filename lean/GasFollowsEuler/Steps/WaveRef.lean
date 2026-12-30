-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Burgers

public import GasFollowsEuler.Steps.WaveRefAux

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The centered wave in the mass coordinate, as a function of `η = y / t`: `(τ, u, θ)` is constant for `η ≤ -𝖼(L)` and for
`η ≥ 𝖼(R)`, and `η = -𝖼` in the first and `η = 𝖼` in the third wave, where `𝖼 = ρ c` is the speed of sound in this
coordinate. On an isentrope `ρ` is a multiple of `c³`, so that `𝖼` is a multiple of `c⁴`. -/
noncomputable def massWave (L R : State) (η : ℝ) : State :=
  let k := L.ρ / L.sound ^ 3
  let c₁ := max (midSound L R) (min L.sound ((max 0 (-η) / k) ^ (1 / 4 : ℝ)))
  let c₃ := max (midSound L R) (min R.sound ((max 0 η / k) ^ (1 / 4 : ℝ)))
  isentropic L (c₁ + c₃ - midSound L R) (L.u + 3 * (L.sound - c₁) + 3 * (c₃ - midSound L R))

/-- **Lemmas 2.2 and 4.1.** For all rarefaction waves whose states, also the one in the middle, lie in a box, there is
for every late time `t₀` a smooth reference with the bounds of Lemma 2.2 (the bound for `r` is a constant), with constants that depend only on the box and
on `l₀`, and it is close to the centered wave. For two waves the point `y = 0` lies between them, and there the velocity
of the reference is close to the one of the centered wave. -/
theorem exists_reference {m B l₀ : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hB : 1 ≤ B) (hl₀ : 1 < l₀) :
    ∃ c : RefConst, c.Good ∧ c.l₀ ≤ l₀ ∧ ∃ K ≥ (1 : ℝ), ∃ tm ≥ (1 : ℝ),
      ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
        ∀ t₀ ≥ tm, ∃ (F : Ref) (r : ℝ → ℝ → ℝ), (∀ T ≥ t₀, IsRef c t₀ T F F.a r) ∧
          ∃ d : ℝ → ℝ → ℝ, Measurable (Function.uncurry d) ∧
            (∀ t ≥ t₀, ∀ y, stateDist (F.state t y) (massWave L R (y / t)) ≤ d t y) ∧
            (∀ t ≥ t₀, ∀ y, d t y ≤ K * t ^ (-(1 / 3) : ℝ)) ∧
            (∀ t ≥ t₀, (∫⁻ y, ENNReal.ofReal (d t y ^ 2)) ≤ ENNReal.ofReal K) ∧
            (∀ t ≥ t₀, |F.u t 0 - (massWave L R 0).u| ≤ K * t₀ ^ (1 / 3 : ℝ) / t) := by
  obtain ⟨a, b, ha, ha1, hb1, hbounds⟩ := WaveAux.state_bounds hm hB
  have hab : a ≤ b := ha1.trans hb1
  obtain ⟨a', b', N, ha', ha'1, hb'1, hN, hFB⟩ := WaveAux.exists_FB ha hab
  obtain ⟨C, M, hC, hM, hW⟩ := WaveAux.exists_wv b (by linarith)
  have hN0 : 0 < N := by linarith
  have hM0 : 0 < M := by linarith
  have hl : 0 < 1 - 1 / l₀ := by
    have : 1 / l₀ < 1 := by rw [div_lt_one (by linarith)]; exact hl₀
    linarith
  set a0 : ℝ := min (1 / 3) ((1 - 1 / l₀) / 2) with ha0
  have a0_pos : 0 < a0 := lt_min (by norm_num) (by linarith)
  set K₁ := WaveAux.KK a' N with hK₁
  have hK₁0 : 0 < K₁ := by rw [hK₁]; unfold WaveAux.KK; positivity
  set Λ := N * M / (a * a') with hΛ
  have hΛ0 : 0 < Λ := by positivity
  have k1 : 0 < 2 * K₁ * M := by positivity
  have k2 : 0 < 4 * K₁ ^ 2 * M := by positivity
  have k3 : 0 < 6 * N * M / a := by positivity
  refine ⟨WaveAux.mkConst C M a b a' b' N (B + 6 * N) (a0 * (1 - 1 / l₀)) l₀,
    WaveAux.mkConst_good hC ha hb1 hM hN ha' ha'1 hb'1 (by linarith) (by positivity) hl₀, le_rfl,
    1 + 2 * K₁ * M + 4 * K₁ ^ 2 * M + 6 * N * M / a, by linarith, max 1 ((2 * Λ) ^ 2), le_max_left _ _, ?_⟩
  intro L R hLR hL hR hMid t₀ ht₀
  have ht₀1 : 1 ≤ t₀ := (le_max_left _ _).trans ht₀
  have ht₀0 : 0 < t₀ := by linarith
  obtain ⟨hk, hxm, hxL, hxR⟩ := hbounds L R hLR hL hR hMid
  have X : WaveAux.Expo a0 l₀ (a0 * (1 - 1 / l₀)) (t₀ ^ (-a0)) t₀ :=
    ⟨a0_pos, min_le_left _ _, hl₀, min_le_right _ _, rfl, rfl, ht₀1⟩
  set ε := t₀ ^ (-a0) with hε
  set k := L.ρ / L.sound ^ 3 with hkd
  set xm := k * midSound L R ^ 4 with hxmd
  set xL := k * L.sound ^ 4 with hxLd
  set xR := k * R.sound ^ 4 with hxRd
  have k0 : 0 < k := lt_of_lt_of_le ha hk.1
  have cm0 := hLR.noVacuum
  have mL : xm ≤ xL := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cm0.le hLR.first 4) k0.le
  have mR : xm ≤ xR := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ cm0.le hLR.third 4) k0.le
  obtain ⟨w₁, p₁, q₁, W1⟩ := hW (-xL) (-xm) ε (by linarith) (by linarith) X.ε0 X.ε1
  obtain ⟨w₃, p₃, q₃, W3⟩ := hW xm xR ε mR (by linarith) X.ε0 X.ε1
  have hs : 0 < t₀ / 2 := by linarith
  have hlate : ∀ t > t₀ / 2, N * M / (a * a') ≤ ε * t := by
    intro t ht
    have h1 : 2 * Λ ≤ ε * t₀ := by
      have e1 : ε * t₀ = t₀ ^ (1 - a0) := by
        rw [hε, sub_eq_neg_add, Real.rpow_add_one ht₀0.ne']
      have e2 : t₀ ^ (1 / 2 : ℝ) ≤ t₀ ^ (1 - a0) := by
        refine Real.rpow_le_rpow_of_exponent_le ht₀1 ?_
        have := X.a0_le
        linarith
      have e3 : 2 * Λ ≤ t₀ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.le_sqrt_of_sq_le ((le_max_right _ _).trans ht₀)
      rw [e1]; exact e3.trans e2
    have h2 : ε * (t₀ / 2) ≤ ε * t := mul_le_mul_of_nonneg_left (le_of_lt ht) X.ε0.le
    show Λ ≤ _
    linarith
  have H : WaveAux.Par C M ε a b a' b' N k xL xm xR (t₀ / 2) w₁ p₁ q₁ w₃ p₃ q₃ :=
    { ha := ha, ha1 := ha1, hb := hb1, hM := hM, hε := X.ε0, ha' := ha', hb' := hb'1, hN := hN, hk := hk
      hL := hxL, hR := hxR, hm := hxm, mL := mL, mR := mR, fb := hFB k hk, W1 := W1, W3 := W3, hs := hs
      box := WaveAux.box_of ha X.ε0 hM ha' hN hxL hxR hxm mL mR (hFB k hk) W1 W3 hs hlate }
  set u0 := L.u + 3 * L.sound - 3 * midSound L R with hu0
  have hst : t₀ / 2 < t₀ := by linarith
  have cL0 : 0 < L.sound := lt_of_lt_of_le cm0 hLR.first
  have hu : |u0| ≤ B + 6 * N := by
    have s1 := (hFB k hk).S_hi xL ⟨hxm.trans mL, hxL⟩
    have s3 := (hFB k hk).S_hi xm ⟨hxm, mL.trans hxL⟩
    rw [hxLd, WaveAux.fS_mass k0 cL0] at s1
    rw [hxmd, WaveAux.fS_mass k0 cm0] at s3
    have s2 := hL.2.2.1
    rw [abs_le] at s1 s2 s3 ⊢
    constructor <;> linarith [s1.1, s1.2, s2.1, s2.2, s3.1, s3.2]
  have hmW : ∀ η, massWave L R η = WaveAux.mW L R η := fun η => rfl
  refine ⟨WaveAux.mkRef k xm u0 (t₀ / 2) w₁ w₃, _, fun T _ => WaveAux.isRef_mkRef hC H X hst hu T,
    WaveAux.cut (t₀ / 2) (WaveAux.dd a' N xL xm xR w₁ w₃), WaveAux.cut_meas (WaveAux.dd_cont H), ?_, ?_, ?_, ?_⟩
  · intro t ht y
    have ht' : t₀ / 2 < t := lt_of_lt_of_le hst ht
    rw [WaveAux.cut_of ht', hmW]
    exact WaveAux.dist_le H hLR rfl rfl rfl rfl rfl ht' y
  · intro t ht y
    rw [WaveAux.cut_of (lt_of_lt_of_le hst ht)]
    refine (WaveAux.dd_sup H X ht y).trans ?_
    have ht0 : 0 < t := lt_of_lt_of_le ht₀0 ht
    gcongr
    linarith
  · intro t ht
    simp_rw [WaveAux.cut_of (lt_of_lt_of_le hst ht)]
    exact (WaveAux.dd_int H X ht).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le ht₀0 ht
    have e0 : (massWave L R 0).u = u0 := by
      obtain ⟨h1, -⟩ := WaveAux.massWave_eq hLR (k := k) (xm := xm) (xL := xL) (xR := xR) rfl rfl rfl rfl 0
      have xm0 : 0 < xm := lt_of_lt_of_le ha hxm
      rw [hmW, h1, WaveAux.neg_clamp mL, neg_zero, WaveAux.clamp_left xm0.le, WaveAux.clamp_left xm0.le]
      show -3 * WaveAux.fS k xm + 3 * WaveAux.fS k xm + u0 = u0
      ring
    rw [e0]
    refine (WaveAux.u_mid H X hst ht).trans ?_
    gcongr
    linarith

end GasFollowsEuler
