-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.DiagonalAuxB

public import GasFollowsEuler.Steps.DiagonalAuxC

@[expose] public section

/-!
# Helpers for the diagonal system before `t = 0`

The solution of the Volterra system stays positive on a slightly larger half plane `a ≤ b + η`, and there the change from the
characteristic coordinates `(a, b)` to `(t, y)` is still a diffeomorphism onto its image, which contains `t > -(δ η / 2)`.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter

open scoped Topology ContDiff BoundedContinuousFunction

/-- The Volterra system has a continuous solution, which stays above the data on the side `a ≤ b` and has a bounded
integrand near the diagonal. -/
theorem volterra_existsX {K M : ℝ} {κ κ' : ℝ × ℝ → ℝ} {p₀ q₀ : ℝ → ℝ} (hκ : Continuous κ) (hκ' : Continuous κ')
    (hκb : ∀ z, |κ z| ≤ K) (hκb' : ∀ z, |κ' z| ≤ K) (hp₀ : Continuous p₀) (hq₀ : Continuous q₀)
    (hp₀b : ∀ x, |p₀ x| ≤ M) (hq₀b : ∀ x, |q₀ x| ≤ M) (hκn : ∀ z, 0 ≤ κ z) (hκn' : ∀ z, κ' z ≤ 0)
    (hp₀n : ∀ x, 0 ≤ p₀ x) (hq₀n : ∀ x, 0 ≤ q₀ x) :
    ∃ p q : ℝ × ℝ → ℝ, Continuous p ∧ Continuous q ∧
      (∀ z, p z = p₀ z.2 + segInt (fun z => κ z * q z.swap) z) ∧
      (∀ z, q z = q₀ z.2 + segInt (fun z => κ' z * p z.swap) z) ∧
      (∀ a b, a ≤ b → p₀ b ≤ p (a, b) ∧ q₀ a ≤ q (b, a)) ∧
      ∃ C, ∀ z : ℝ × ℝ, |z.1 - z.2| ≤ 1 → |κ z * q z.swap| ≤ C ∧ |κ' z * p z.swap| ≤ C := by
  have hK : 0 ≤ K := (abs_nonneg _).trans (hκb 0)
  set lam : ℝ := 2 * K + 1 with hlamdef
  have hlam : 0 < lam := by positivity
  obtain ⟨G, hG, hGL⟩ := exists_volOp hlam hK hκ hκb hp₀ hp₀b
  obtain ⟨G', hG', hGL'⟩ := exists_volOp hlam hK hκ' hκb' hq₀ hq₀b
  let T : (ℝ × ℝ →ᵇ ℝ) × (ℝ × ℝ →ᵇ ℝ) → (ℝ × ℝ →ᵇ ℝ) × (ℝ × ℝ →ᵇ ℝ) := fun u => (G u.2, G' u.1)
  have hT : ContractingWith (Real.toNNReal (K / lam)) T := by
    constructor
    · rw [Real.toNNReal_lt_one, div_lt_one hlam]; linarith
    · have h1 := (hGL.comp LipschitzWith.prod_snd).prodMk (hGL'.comp LipschitzWith.prod_fst)
      simpa [T, Function.comp_def] using! h1
  let S : Set ((ℝ × ℝ →ᵇ ℝ) × (ℝ × ℝ →ᵇ ℝ)) := {u | ∀ a b, a ≤ b → 0 ≤ u.1 (a, b) ∧ 0 ≤ u.2 (b, a)}
  have hS : IsClosed S := by
    have : S = ⋂ (a : ℝ) (b : ℝ) (_ : a ≤ b), {u | 0 ≤ u.1 (a, b) ∧ 0 ≤ u.2 (b, a)} := by
      ext u; simp [S]
    rw [this]
    refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
    exact (isClosed_le continuous_const ((BoundedContinuousFunction.lipschitz_eval_const _).continuous.comp continuous_fst)).inter
      (isClosed_le continuous_const ((BoundedContinuousFunction.lipschitz_eval_const _).continuous.comp continuous_snd))
  have hTS : ∀ u ∈ S, T u ∈ S := by
    intro u hu a b hab
    change 0 ≤ G u.2 (a, b) ∧ 0 ≤ G' u.1 (b, a)
    rw [hG, hG']
    unfold volFun
    constructor
    · refine mul_nonneg (Real.exp_pos _).le (add_nonneg (hp₀n _) (segInt_nonneg hab fun x hx => ?_))
      exact mul_nonneg (hκn _) (mul_nonneg (Real.exp_pos _).le (hu x b hx.2).2)
    · refine mul_nonneg (Real.exp_pos _).le (add_nonneg (hq₀n _) (segInt_nonneg' hab fun x hx => ?_))
      exact mul_nonpos_of_nonpos_of_nonneg (hκn' _) (mul_nonneg (Real.exp_pos _).le (hu a x hx.1).1)
  have hS0 : (0 : (ℝ × ℝ →ᵇ ℝ) × (ℝ × ℝ →ᵇ ℝ)) ∈ S := fun a b _ => ⟨le_rfl, le_rfl⟩
  have hit : ∀ n : ℕ, T^[n] 0 ∈ S := by
    intro n
    induction n with
    | zero => exact hS0
    | succ n ih => rw [Function.iterate_succ_apply']; exact hTS _ ih
  set u := ContractingWith.fixedPoint T hT with hu
  have huS : u ∈ S := hS.mem_of_tendsto (hT.tendsto_iterate_fixedPoint 0) (Eventually.of_forall hit)
  have hfix : T u = u := hT.fixedPoint_isFixedPt
  have h1 : ∀ z, u.1 z = volFun lam κ p₀ u.2 z := fun z => by
    rw [← hG]; exact congrArg (fun w => w.1 z) hfix.symm
  have h2 : ∀ z, u.2 z = volFun lam κ' q₀ u.1 z := fun z => by
    rw [← hG']; exact congrArg (fun w => w.2 z) hfix.symm
  have hexp : ∀ z : ℝ × ℝ, Real.exp (lam * |z.1 - z.2|) * Real.exp (-(lam * |z.1 - z.2|)) = 1 := fun z => by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hker : ∀ (k v : ℝ × ℝ → ℝ),
      (fun z : ℝ × ℝ => k z * (Real.exp (lam * |z.swap.1 - z.swap.2|) * v z.swap)) = volKer lam k v := by
    intro k v
    funext z
    simp only [volKer, Prod.fst_swap, Prod.snd_swap, abs_sub_comm z.2 z.1]
  have e1 : ∀ z : ℝ × ℝ, Real.exp (lam * |z.1 - z.2|) * u.1 z =
      p₀ z.2 + segInt (fun z => κ z * (Real.exp (lam * |z.swap.1 - z.swap.2|) * u.2 z.swap)) z := by
    intro z
    rw [hker, h1, volFun, ← mul_assoc, hexp, one_mul]
  have e2 : ∀ z : ℝ × ℝ, Real.exp (lam * |z.1 - z.2|) * u.2 z =
      q₀ z.2 + segInt (fun z => κ' z * (Real.exp (lam * |z.swap.1 - z.swap.2|) * u.1 z.swap)) z := by
    intro z
    rw [hker, h2, volFun, ← mul_assoc, hexp, one_mul]
  refine ⟨fun z => Real.exp (lam * |z.1 - z.2|) * u.1 z, fun z => Real.exp (lam * |z.1 - z.2|) * u.2 z,
    Continuous.mul (by fun_prop) u.1.continuous, Continuous.mul (by fun_prop) u.2.continuous, e1, e2,
    fun a b hab => ⟨?_, ?_⟩, K * (Real.exp lam * (‖u.1‖ + ‖u.2‖)), fun z hz => ?_⟩
  · refine (le_of_le_of_eq ?_ (e1 (a, b)).symm)
    refine le_add_of_nonneg_right (segInt_nonneg hab fun x hx => ?_)
    exact mul_nonneg (hκn _) (mul_nonneg (Real.exp_pos _).le (huS x b hx.2).2)
  · refine (le_of_le_of_eq ?_ (e2 (b, a)).symm)
    refine le_add_of_nonneg_right (segInt_nonneg' hab fun x hx => ?_)
    exact mul_nonpos_of_nonpos_of_nonneg (hκn' _) (mul_nonneg (Real.exp_pos _).le (huS a x hx.1).1)
  · have he : Real.exp (lam * |z.swap.1 - z.swap.2|) ≤ Real.exp lam := by
      rw [Prod.fst_swap, Prod.snd_swap, abs_sub_comm]
      exact Real.exp_le_exp.2 (mul_le_of_le_one_right hlam.le hz)
    have b1 : |u.1 z.swap| ≤ ‖u.1‖ + ‖u.2‖ :=
      (u.1.norm_coe_le_norm z.swap).trans (le_add_of_nonneg_right (norm_nonneg _))
    have b2 : |u.2 z.swap| ≤ ‖u.1‖ + ‖u.2‖ :=
      (u.2.norm_coe_le_norm z.swap).trans (le_add_of_nonneg_left (norm_nonneg _))
    constructor
    · rw [abs_mul, abs_mul, Real.abs_exp]
      exact mul_le_mul (hκb z) (mul_le_mul he b2 (abs_nonneg _) (Real.exp_pos _).le) (by positivity) hK
    · rw [abs_mul, abs_mul, Real.abs_exp]
      exact mul_le_mul (hκb' z) (mul_le_mul he b1 (abs_nonneg _) (Real.exp_pos _).le) (by positivity) hK

theorem abs_segInt_le {g : ℝ × ℝ → ℝ} {C a b : ℝ} (hg : ∀ x ∈ uIcc a b, |g (x, b)| ≤ C) :
    |segInt g (a, b)| ≤ C * |b - a| :=
  intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => g (x, b)) fun x hx => hg x (uIoc_subset_uIcc hx)

/-- Just beyond the diagonal the solution is almost as large as the data. -/
theorem volterra_low {κ κ' p q : ℝ × ℝ → ℝ} {p₀ q₀ : ℝ → ℝ} {C ε : ℝ}
    (hpe : ∀ z, p z = p₀ z.2 + segInt (fun z => κ z * q z.swap) z)
    (hqe : ∀ z, q z = q₀ z.2 + segInt (fun z => κ' z * p z.swap) z)
    (hC : ∀ z : ℝ × ℝ, |z.1 - z.2| ≤ 1 → |κ z * q z.swap| ≤ C ∧ |κ' z * p z.swap| ≤ C) (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ a b, b ≤ a → a ≤ b + η → p₀ b - ε ≤ p (a, b) ∧ q₀ a - ε ≤ q (b, a) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by simp)).1
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨min 1 (ε / (C + 1)), lt_min one_pos (div_pos hε hC1), fun a b hba hab => ?_⟩
  have h1 : a - b ≤ 1 := by linarith [min_le_left 1 (ε / (C + 1))]
  have h2 : a - b ≤ ε / (C + 1) := by linarith [min_le_right 1 (ε / (C + 1))]
  have h3 : C * (a - b) ≤ ε := by
    rw [le_div_iff₀ hC1] at h2
    nlinarith
  constructor
  · have h4 := abs_segInt_le (g := fun z => κ z * q z.swap) (C := C) (a := a) (b := b) fun x hx => by
      rw [uIcc_of_ge hba] at hx
      exact (hC (x, b) (by simp only; rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])).1
    rw [abs_of_nonpos (by linarith : b - a ≤ 0)] at h4
    rw [hpe]
    have h5 := (abs_le.1 h4).1
    simp only at h5 ⊢
    linarith
  · have h4 := abs_segInt_le (g := fun z => κ' z * p z.swap) (C := C) (a := b) (b := a) fun x hx => by
      rw [uIcc_of_le hba] at hx
      exact (hC (x, a) (by simp only; rw [abs_of_nonpos (by linarith [hx.2])]; linarith [hx.1])).2
    rw [abs_of_nonneg (by linarith : 0 ≤ a - b)] at h4
    rw [hqe]
    have h5 := (abs_le.1 h4).1
    simp only at h5 ⊢
    linarith

/-- The time `T` and the place `Y` as functions of the two characteristic labels, with speed `c`, where the bounds of the
derivatives hold on the larger half plane `a ≤ b + η`. -/
structure CharCoordX (c T Y P N : ℝ × ℝ → ℝ) (δ V η : ℝ) : Prop where
  smoothT : ContDiff ℝ ∞ T
  smoothY : ContDiff ℝ ∞ Y
  contP : Continuous P
  contN : Continuous N
  contc : Continuous c
  Ta : ∀ a b, HasDerivAt (fun x => T (x, b)) (-N (a, b)) a
  Tb : ∀ a b, HasDerivAt (fun x => T (a, x)) (P (a, b)) b
  Ya : ∀ a b, HasDerivAt (fun x => Y (x, b)) (c (a, b) * N (a, b)) a
  Yb : ∀ a b, HasDerivAt (fun x => Y (a, x)) (c (a, b) * P (a, b)) b
  T0 : ∀ a, T (a, a) = 0
  Y0 : ∀ a, Y (a, a) = a
  δpos : 0 < δ
  cpos : ∀ z, 0 < c z
  cV : ∀ z, c z ≤ V
  ηpos : 0 < η
  Pδ : ∀ a b, a ≤ b + η → δ ≤ P (a, b)
  Nδ : ∀ a b, a ≤ b + η → δ ≤ N (a, b)

namespace CharCoordX

variable {c T Y P N : ℝ × ℝ → ℝ} {δ V η : ℝ}

theorem toCharCoord (h : CharCoordX c T Y P N δ V η) : CharCoord c T Y P N δ V :=
  { smoothT := h.smoothT
    smoothY := h.smoothY
    contP := h.contP
    contN := h.contN
    contc := h.contc
    Ta := h.Ta
    Tb := h.Tb
    Ya := h.Ya
    Yb := h.Yb
    T0 := h.T0
    Y0 := h.Y0
    δpos := h.δpos
    cpos := h.cpos
    cV := h.cV
    Pδ := fun a b hab => h.Pδ a b (by linarith [h.ηpos])
    Nδ := fun a b hab => h.Nδ a b (by linarith [h.ηpos]) }

theorem T_mono (h : CharCoordX c T Y P N δ V η) {a b b' : ℝ} (hab : a ≤ b + η) (hb : b ≤ b') :
    δ * (b' - b) ≤ T (a, b') - T (a, b) :=
  mul_sub_le_of_hasDerivAt (f := fun x => T (a, x)) hb (h.Tb a) fun x hx => h.Pδ a x (by linarith [hx.1])

theorem T_anti (h : CharCoordX c T Y P N δ V η) {a a' b : ℝ} (ha : a ≤ a') (hab : a' ≤ b + η) :
    δ * (a' - a) ≤ T (a, b) - T (a', b) := by
  have h1 := mul_sub_le_of_hasDerivAt (f := fun x => -T (x, b)) (f' := fun x => N (x, b)) (C := δ) ha
    (fun x => by simpa using! (h.Ta x b).neg) fun x hx => h.Nδ x b (hx.2.trans hab)
  linarith

theorem Y_lt_right (h : CharCoordX c T Y P N δ V η) {a b b' : ℝ} (hab : a ≤ b + η) (hb : b < b') :
    Y (a, b) < Y (a, b') :=
  lt_of_hasDerivAt_pos (f := fun x => Y (a, x)) hb (h.Yb a) fun x hx =>
    mul_pos (h.cpos _) (h.δpos.trans_le (h.Pδ a x (by linarith [hx.1])))

theorem Y_lt_left (h : CharCoordX c T Y P N δ V η) {a a' b : ℝ} (ha : a < a') (hab : a' ≤ b + η) :
    Y (a, b) < Y (a', b) :=
  lt_of_hasDerivAt_pos (f := fun x => Y (x, b)) ha (fun x => h.Ya x b) fun x hx =>
    mul_pos (h.cpos _) (h.δpos.trans_le (h.Nδ x b (hx.2.trans hab)))

theorem inj_aux (h : CharCoordX c T Y P N δ V η) {a b a' b' : ℝ} (hab : a ≤ b + η) (hab' : a' ≤ b' + η) (ha : a < a')
    (hT : T (a, b) = T (a', b')) : Y (a, b) < Y (a', b') := by
  have h1 := h.T_anti ha.le hab'
  have h2 : 0 < δ * (a' - a) := mul_pos h.δpos (sub_pos.2 ha)
  have hb : b < b' := by
    by_contra hcon
    have h3 := h.T_mono (ha.le.trans hab') (not_lt.1 hcon)
    have h4 : 0 ≤ δ * (b - b') := mul_nonneg h.δpos.le (sub_nonneg.2 (not_lt.1 hcon))
    linarith
  exact (h.Y_lt_right hab hb).trans (h.Y_lt_left ha hab')

theorem inj (h : CharCoordX c T Y P N δ V η) {z z' : ℝ × ℝ} (hz : z.1 ≤ z.2 + η) (hz' : z'.1 ≤ z'.2 + η)
    (hT : T z = T z') (hY : Y z = Y z') : z = z' := by
  obtain ⟨a, b⟩ := z
  obtain ⟨a', b'⟩ := z'
  simp only at hz hz'
  rcases lt_trichotomy a a' with ha | ha | ha
  · exact absurd hY (h.inj_aux hz hz' ha hT).ne
  · subst ha
    rcases lt_trichotomy b b' with hb | hb | hb
    · exact absurd hY (h.Y_lt_right hz hb).ne
    · rw [hb]
    · exact absurd hY.symm (h.Y_lt_right hz' hb).ne
  · exact absurd hY.symm (h.inj_aux hz' hz ha hT.symm).ne

/-- Beyond the diagonal the time is negative. -/
theorem T_le (h : CharCoordX c T Y P N δ V η) {a b : ℝ} (hba : b ≤ a) (hab : a ≤ b + η) : δ * (a - b) ≤ -T (a, b) := by
  have h1 := h.T_anti hba hab
  rw [h.T0] at h1
  linarith

/-- Beyond the diagonal the place is controlled by the time. -/
theorem Y_bounds_neg (h : CharCoordX c T Y P N δ V η) {a b : ℝ} (hba : b ≤ a) (hab : a ≤ b + η) :
    a + V * T (a, b) ≤ Y (a, b) ∧ Y (a, b) ≤ a := by
  have hP : ∀ x ∈ Icc b a, 0 ≤ P (a, x) := fun x hx => h.δpos.le.trans (h.Pδ a x (by linarith [hx.1]))
  have h1 := mul_sub_le_of_hasDerivAt (f := fun x => Y (a, x)) (C := 0) hba (h.Yb a) fun x hx =>
    mul_nonneg (h.cpos _).le (hP x hx)
  have h2 := mul_sub_le_of_hasDerivAt (f := fun x => V * T (a, x) - Y (a, x)) (C := 0) hba
    (fun x => ((h.Tb a x).const_mul V).sub (h.Yb a x)) fun x hx => by
      have := mul_le_mul_of_nonneg_right (h.cV (a, x)) (hP x hx)
      linarith
  simp only [h.T0, h.Y0] at h1 h2
  constructor <;> linarith

/-- A point of the half plane with a time that is not too negative is an interior point. -/
theorem interior_of_lt (h : CharCoordX c T Y P N δ V η) {z : ℝ × ℝ} (hz : z.1 ≤ z.2 + η) (hT : -(δ * η) < T z) :
    z.1 < z.2 + η := by
  refine lt_of_le_of_ne hz fun he => ?_
  have h1 := h.T_le (a := z.1) (b := z.2) (by linarith [h.ηpos]) hz
  have h2 : z.1 - z.2 = η := by linarith
  rw [h2] at h1
  change δ * η ≤ -T z at h1
  linarith

/-- The local smooth inverse. -/
theorem exists_local (h : CharCoordX c T Y P N δ V η) {z₀ : ℝ × ℝ} (hz₀ : z₀.1 < z₀.2 + η) :
    ∃ ψ : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ ψ (T z₀, Y z₀) ∧
      HasFDerivAt ψ ((lin2 (-(1 / (2 * N z₀))) (1 / (2 * c z₀ * N z₀))).prod
        (lin2 (1 / (2 * P z₀)) (1 / (2 * c z₀ * P z₀)))) (T z₀, Y z₀) ∧
      ∀ᶠ w in 𝓝 (T z₀, Y z₀), (ψ w).1 ≤ (ψ w).2 + η ∧ T (ψ w) = w.1 ∧ Y (ψ w) = w.2 := by
  have hP : 0 < P z₀ := h.δpos.trans_le (h.Pδ z₀.1 z₀.2 hz₀.le)
  have hN : 0 < N z₀ := h.δpos.trans_le (h.Nδ z₀.1 z₀.2 hz₀.le)
  have hTd := diag_strict h.Ta h.Tb h.contN.neg h.contP z₀
  have hYd := diag_strict h.Ya h.Yb (h.contc.mul h.contN) (h.contc.mul h.contP) z₀
  have hd : HasStrictFDerivAt (fun z => (T z, Y z)) (charCLE (c z₀) (P z₀) (N z₀) (h.cpos z₀) hP hN : _ →L[ℝ] _) z₀ :=
    hTd.prodMk hYd
  have hsm : ContDiffAt ℝ ∞ (fun z => (T z, Y z)) z₀ := (h.smoothT.prodMk h.smoothY).contDiffAt
  have hside : ∀ᶠ z : ℝ × ℝ in 𝓝 z₀, z.1 < z.2 + η :=
    (isOpen_lt continuous_fst (continuous_snd.add continuous_const)).mem_nhds hz₀
  refine ⟨hd.localInverse, hsm.to_localInverse hd.hasFDerivAt (by simp), hd.to_localInverse.hasFDerivAt, ?_⟩
  filter_upwards [hd.eventually_right_inverse, hd.localInverse_tendsto.eventually hside] with w hw1 hw2
  exact ⟨hw2.le, congrArg Prod.fst hw1, congrArg Prod.snd hw1⟩

/-- The part of the half plane where `(T, Y)` is near `w` is bounded. -/
theorem sublevel_bdd (h : CharCoordX c T Y P N δ V η) (w : ℝ × ℝ) (R : ℝ) :
    ∃ A B : ℝ, ∀ z : ℝ × ℝ, z.1 ≤ z.2 + η → dist (T z, Y z) w ≤ R → z ∈ Icc A B ×ˢ Icc A B := by
  have hV : 0 < V := (h.cpos 0).trans_le (h.cV 0)
  have hδ := h.δpos
  have hη := h.ηpos
  set S : ℝ := |w.1| + |w.2| + |R| with hS
  have hS0 : 0 ≤ S := by positivity
  have hVS : 0 ≤ V * S := mul_nonneg hV.le hS0
  have hSδ : 0 ≤ S / δ := div_nonneg hS0 hδ.le
  refine ⟨-(S + V * S + η), S + V * S + S / δ, fun z hz hzR => ?_⟩
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq, abs_le, abs_le] at hzR
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hzR
  simp only at h1 h2 h3 h4
  have w1 := abs_le.1 (le_refl |w.1|)
  have w2 := abs_le.1 (le_refl |w.2|)
  have hR := le_abs_self R
  have hw1 := abs_nonneg w.1
  have hw2 := abs_nonneg w.2
  have hT1 : T z ≤ S := by linarith [w1.2]
  have hT2 : -S ≤ T z := by linarith [w1.1]
  have hY1 : Y z ≤ S := by linarith [w2.2]
  have hY2 : -S ≤ Y z := by linarith [w2.1]
  have hVT1 : V * T z ≤ V * S := mul_le_mul_of_nonneg_left hT1 hV.le
  have hVT2 : -(V * S) ≤ V * T z := by
    have := mul_le_mul_of_nonneg_left hT2 hV.le
    linarith
  rcases le_total z.1 z.2 with hle | hle
  · obtain ⟨h5, h6⟩ := h.toCharCoord.Y_bounds (a := z.1) (b := z.2) hle
    have h7 : z.2 - z.1 ≤ S / δ := by
      rw [le_div_iff₀ hδ]
      have h8 : δ * (z.2 - z.1) ≤ T z := h.toCharCoord.T_ge hle
      linarith
    change z.1 ≤ Y z at h5
    change Y z ≤ z.1 + V * T z at h6
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨h5, h6⟩ := h.Y_bounds_neg (a := z.1) (b := z.2) hle hz
    change z.1 + V * T z ≤ Y z at h5
    change Y z ≤ z.1 at h6
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Every point `(t, y)` with `t > -(δ η / 2)` is the meeting point of two characteristics. -/
theorem surj (h : CharCoordX c T Y P N δ V η) {w : ℝ × ℝ} (hw : -(δ * η / 2) < w.1) :
    ∃ z : ℝ × ℝ, z.1 < z.2 + η ∧ T z = w.1 ∧ Y z = w.2 := by
  let Φ : ℝ × ℝ → ℝ × ℝ := fun z => (T z, Y z)
  have hΦ : Continuous Φ := h.smoothT.continuous.prodMk h.smoothY.continuous
  let D : Set (ℝ × ℝ) := {z | z.1 ≤ z.2 + η}
  have hD : IsClosed D := isClosed_le continuous_fst (continuous_snd.add continuous_const)
  have hδη : 0 < δ * η := mul_pos h.δpos h.ηpos
  have hstart : dist (Φ (w.2, w.2)) w = |w.1| := by
    rw [Prod.dist_eq]
    simp only [Φ, h.T0, h.Y0, dist_self, Real.dist_eq, zero_sub, abs_neg]
    exact max_eq_left (abs_nonneg _)
  obtain ⟨A, B, hbd⟩ := h.sublevel_bdd w |w.1|
  have hcont : ContinuousOn (fun z => dist (Φ z) w) D := (hΦ.dist continuous_const).continuousOn
  have hyD : ((w.2, w.2) : ℝ × ℝ) ∈ D := le_add_of_nonneg_right h.ηpos.le
  obtain ⟨z₀, hz₀, hmin⟩ := hcont.exists_isMinOn' hD (x₀ := ((w.2, w.2) : ℝ × ℝ)) hyD (by
    rw [eventually_inf_principal]
    filter_upwards [(isCompact_Icc.prod isCompact_Icc).compl_mem_cocompact (s := Icc A B ×ˢ Icc A B)] with z hz hzD
    by_contra hcon
    exact hz (hbd z hzD ((not_le.1 hcon).le.trans hstart.le)))
  have hzR : dist (Φ z₀) w ≤ |w.1| := (hmin hyD).trans hstart.le
  have hint : z₀.1 < z₀.2 + η := by
    refine h.interior_of_lt hz₀ ?_
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, abs_le] at hzR
    have h1 : -|w.1| ≤ T z₀ - w.1 := hzR.1.1
    rcases abs_cases w.1 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> rw [h2] at h1 <;> linarith
  by_cases heq : Φ z₀ = w
  · exact ⟨z₀, hint, congrArg Prod.fst heq, congrArg Prod.snd heq⟩
  exfalso
  have hpos : 0 < dist (Φ z₀) w := dist_pos.2 heq
  obtain ⟨ψ, _, _, hψ⟩ := h.exists_local hint
  let γ : ℝ → ℝ × ℝ := fun e => (T z₀ + e * (w.1 - T z₀), Y z₀ + e * (w.2 - Y z₀))
  have hγ : Tendsto γ (𝓝[>] 0) (𝓝 (T z₀, Y z₀)) := by
    have h1 : Continuous γ := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [γ] using! h2
  have hlt1 : ∀ᶠ e : ℝ in 𝓝[>] 0, e < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  obtain ⟨e, ⟨h1, h2, h3⟩, he2, he0⟩ := ((hγ.eventually hψ).and (hlt1.and self_mem_nhdsWithin)).exists
  have he0' : 0 < e := he0
  have hle : dist (Φ z₀) w ≤ dist (Φ (ψ (γ e))) w := hmin h1
  have hval : dist (Φ (ψ (γ e))) w = (1 - e) * dist (Φ z₀) w := by
    rw [Prod.dist_eq, Prod.dist_eq]
    simp only [Φ, h2, h3, γ, Real.dist_eq]
    rw [mul_max_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ 1 - e)]
    congr 1
    · rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - e), ← abs_mul]
      congr 1; ring
    · rw [← abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - e), ← abs_mul]
      congr 1; ring
  rw [hval] at hle
  nlinarith

/-- The inverse of the coordinate change on `t > -(δ η / 2)`. -/
theorem exists_inverse (h : CharCoordX c T Y P N δ V η) :
    ∃ Ψ : ℝ × ℝ → ℝ × ℝ, (∀ y, Ψ (0, y) = (y, y)) ∧
      ∀ w : ℝ × ℝ, -(δ * η / 2) < w.1 → 0 < P (Ψ w) ∧ 0 < N (Ψ w) ∧ ContDiffAt ℝ ∞ Ψ w ∧
        HasFDerivAt Ψ ((lin2 (-(1 / (2 * N (Ψ w)))) (1 / (2 * c (Ψ w) * N (Ψ w)))).prod
          (lin2 (1 / (2 * P (Ψ w))) (1 / (2 * c (Ψ w) * P (Ψ w))))) w := by
  have hδη : 0 < δ * η := mul_pos h.δpos h.ηpos
  have hex : ∀ w : ℝ × ℝ, ∃ z : ℝ × ℝ, -(δ * η / 2) < w.1 → z.1 < z.2 + η ∧ T z = w.1 ∧ Y z = w.2 := by
    intro w
    by_cases hw : -(δ * η / 2) < w.1
    · obtain ⟨z, hz⟩ := h.surj hw
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun hw' => absurd hw' hw⟩
  choose Ψ hΨ using hex
  refine ⟨Ψ, fun y => ?_, fun w hw => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hΨ (0, y) (by simp only; linarith)
    exact h.inj (z' := (y, y)) h1.le (le_add_of_nonneg_right h.ηpos.le) (h2.trans (h.T0 y).symm) (h3.trans (h.Y0 y).symm)
  · obtain ⟨h1, h2, h3⟩ := hΨ w hw
    obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := h.exists_local h1
    have hw' : (T (Ψ w), Y (Ψ w)) = w := by rw [h2, h3]
    rw [hw'] at hψ1 hψ2 hψ3
    have hev : Ψ =ᶠ[𝓝 w] ψ := by
      filter_upwards [hψ3, (isOpen_lt continuous_const continuous_fst).mem_nhds hw] with w' hw1 hw2
      obtain ⟨k1, k2, k3⟩ := hw1
      obtain ⟨l1, l2, l3⟩ := hΨ w' hw2
      exact h.inj l1.le k1 (l2.trans k2.symm) (l3.trans k3.symm)
    exact ⟨h.δpos.trans_le (h.Pδ _ _ h1.le), h.δpos.trans_le (h.Nδ _ _ h1.le), hψ1.congr_of_eventuallyEq hev,
      hψ2.congr_of_eventuallyEq hev⟩

end CharCoordX

end GasFollowsEuler
