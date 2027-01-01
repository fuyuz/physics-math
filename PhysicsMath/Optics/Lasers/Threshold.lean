module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.MonotoneConvergence
public import PhysicsMath.Mathematics.Barbalat
public import PhysicsMath.Mathematics.QuadraticRoots
public import PhysicsMath.Optics.Lasers.RateEquations

/-!
# The laser threshold and the relaxation oscillations

For the rate equations `N' = P - Γ N - G N n`, `n' = (G N - κ) n` the threshold pump is `P_th = Γ κ
/ G`. For nonnegative initial values, up to it **every solution** tends to `n = 0`, `N = P/Γ`: the
laser is dark and the inversion grows with the pump. Above it every solution with `n₀ > 0` tends to
`N* = κ/G`, `n* = (P - P_th)/κ`: the inversion stays at its value at threshold, and every further
pump quantum becomes a photon. The function of Lyapunov is `V = N - N̄ - N̄ log (N/N̄) + n - n̄ - n̄
log (n/n̄)`, with `V' = -(Γ + G n̄) (N - N̄)²/N - (κ - G N̄) n` for the limit `(N̄, n̄)`; Barbalat's
lemma then gives the limit of `N` and of `n`.

Near the state above threshold small deviations obey the linear equations with the
characteristic polynomial `λ² + (Γ + G n*) λ + G κ n*`: the state is stable, and it is approached
with oscillations exactly if `(Γ + G n*)² < 4 G κ n*` (relaxation oscillations).

## Physical assumptions
The rate equations (`RateEquations.lean`), an input. `Γ`, `G`, `κ` are positive, `P ≥ 0`.

## Main definitions
- `thresholdPump`: `P_th = Γκ/G`
- `rateJacobian`: the matrix of the linearized equations at a steady state

## Main results
- `IsRateSolution.tendsto_of_le_threshold`: the dark laser for `P ≤ P_th`
- `IsRateSolution.tendsto_of_threshold_lt`: **the laser above threshold**
- `hasFDerivAt_rateField`, `rate_det_eq`: the linearization and its characteristic polynomial
- `rate_eigenvalues_re_neg`, `rate_eigenvalues_oscillating_iff`: **relaxation oscillations**

## Not covered
The rate of the approach to the steady state, and the critical slowing down at threshold; the
spontaneous emission into the mode, which smooths the threshold (`PhotonBirthDeath.lean`).

## References
- H. Haken, *Cooperative phenomena in systems far from thermal equilibrium and in nonphysical
  systems*, Rev. Mod. Phys. 47, 67 (1975)
- V. DeGiorgio, M. O. Scully, *Analogy between the Laser Threshold Region and a Second-Order Phase
  Transition*, Phys. Rev. A 2, 1170 (1970)
-/

@[expose] public section

open Set Filter Real PhysicsMath.Mathematics
open scoped Topology NNReal

namespace PhysicsMath.Optics.Lasers

variable {P Γ G κ t : ℝ} {c : ℝ → Fin 2 → ℝ}

/-- The pump at threshold, `P_th = Γκ/G`. -/
noncomputable def thresholdPump (Γ G κ : ℝ) : ℝ := Γ * κ / G

/-! ### The function of Lyapunov -/

/-- The term `x - a - a log (x/a)` of the function of Lyapunov; for `a = 0` it is `x`. -/
private noncomputable def entropyTerm (a x : ℝ) : ℝ := x - a - a * log (x / a)

private theorem entropyTerm_nonneg {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (h : 0 < a → 0 < x) :
    0 ≤ entropyTerm a x := by
  rcases ha.eq_or_lt with rfl | ha'
  · simpa [entropyTerm] using hx
  have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (h ha') ha')) ha
  rw [mul_sub, mul_div_cancel₀ _ ha'.ne', mul_one] at h1
  exact sub_nonneg.2 h1

private theorem hasDerivWithinAt_entropyTerm {a x' s : ℝ} {x : ℝ → ℝ} {S : Set ℝ}
    (hx : HasDerivWithinAt x x' S s) (h : a ≠ 0 → x s ≠ 0) :
    HasDerivWithinAt (fun t => entropyTerm a (x t)) ((1 - a / x s) * x') S s := by
  rcases eq_or_ne a 0 with rfl | ha
  · simpa [entropyTerm] using hx
  have h0 := h ha
  refine ((hx.sub_const a).sub
    (((hx.div_const a).log (div_ne_zero h0 ha)).const_mul a)).congr_deriv ?_
  field_simp

/-- A bounded curve: a function that is continuous on a compact set is bounded along it. -/
private theorem exists_bound_along {K : Set (Fin 2 → ℝ)} (hK : IsCompact K)
    (hc : ∀ t, 1 ≤ t → c t ∈ K) {Φ : (Fin 2 → ℝ) → ℝ} (hΦ : ContinuousOn Φ K) :
    ∃ C : ℝ≥0, ∀ t, 1 ≤ t → ‖Φ (c t)‖₊ ≤ C := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ
  refine ⟨C.toNNReal, fun t ht => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hC _ (hc t ht)).trans (le_coe_toNNReal C)

/-- While the pump acts, the inversion is positive at all later times: it cannot touch zero. -/
private theorem inversion_pos (h : IsRateSolution P Γ G κ c) (hP : 0 < P)
    (h0 : ∀ i, 0 ≤ c 0 i) (ht : 0 < t) : 0 < c t 0 := by
  refine (h.nonneg hP.le h0 ht.le 0).lt_of_ne fun he => ?_
  have hmin : IsLocalMin (fun t => c t 0) t := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [← he]
    exact h.nonneg hP.le h0 (le_of_lt hs) 0
  have hd := (h.hasDerivWithinAt_inversion ht.le).hasDerivAt (Ici_mem_nhds ht)
  have := hmin.hasDerivAt_eq_zero hd
  simp [← he, hP.ne'] at this

/-- Photons that are there at the start do not die out. -/
private theorem photons_pos (h : IsRateSolution P Γ G κ c) (hP : 0 ≤ P) (h0 : ∀ i, 0 ≤ c 0 i)
    (hseed : 0 < c 0 1) (ht : 0 ≤ t) : 0 < c t 1 :=
  pos_of_quasipositive (contDiff_rateField P Γ G κ).locallyLipschitz
    (fun x _ s hs => by
      fin_cases s
      · change x 0 = 0 at hs
        simpa [rateField, hs] using hP
      · change x 1 = 0 at hs
        simp [rateField, hs])
    h h0 le_rfl ht hseed

/-- The derivative of the function of Lyapunov of the steady state `(N̄, n̄)`. -/
private theorem hasDerivWithinAt_lyapunov (h : IsRateSolution P Γ G κ c) {Nb nb : ℝ}
    (hbal : P = Γ * Nb + G * Nb * nb) (hcomp : nb * (G * Nb - κ) = 0) (ht : 0 ≤ t)
    (hN : c t 0 ≠ 0) (hn : nb ≠ 0 → c t 1 ≠ 0) :
    HasDerivWithinAt (fun t => entropyTerm Nb (c t 0) + entropyTerm nb (c t 1))
      (-(Γ + G * nb) * ((c t 0 - Nb) ^ 2 / c t 0) - (κ - G * Nb) * c t 1) (Ici 0) t := by
  refine ((hasDerivWithinAt_entropyTerm (h.hasDerivWithinAt_inversion ht)
    (a := Nb) fun _ => hN).add
    (hasDerivWithinAt_entropyTerm (h.hasDerivWithinAt_photons ht) (a := nb) hn)).congr_deriv ?_
  rcases eq_or_ne nb 0 with hz | hz
  · have e : P = Γ * Nb := by rw [hbal, hz, mul_zero, add_zero]
    rw [hz, e]
    field_simp
    ring
  · have e : κ = G * Nb := (sub_eq_zero.1 ((mul_eq_zero.1 hcomp).resolve_left hz)).symm
    have hn' := hn hz
    rw [hbal, e]
    field_simp
    ring

/-- If the inversion tends to `N̄ > 0`, then its equation gives the limit of the photon number. -/
private theorem tendsto_photons_of_tendsto_inversion (h : IsRateSolution P Γ G κ c) (hP : 0 ≤ P)
    (hΓ : 0 < Γ) (hG : G ≠ 0) (hκ : 0 < κ) (h0 : ∀ i, 0 ≤ c 0 i) {Nb : ℝ} (hNb : 0 < Nb)
    (hN : Tendsto (fun t => c t 0) atTop (𝓝 Nb)) :
    Tendsto (fun t => c t 1) atTop (𝓝 ((P - Γ * Nb) / (G * Nb))) := by
  set M := max (c 0 0 + c 0 1) (P / min Γ κ) with hM
  set F₀ : (Fin 2 → ℝ) → ℝ := fun x => P - Γ * x 0 - G * x 0 * x 1 with hF0
  set F₁ : (Fin 2 → ℝ) → ℝ := fun x => (G * x 0 - κ) * x 1 with hF1
  have hcK : ∀ t, 1 ≤ t → c t ∈ Icc ![0, 0] ![M, M] := fun t ht => by
    have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans ht
    have hs := h.add_le hP hΓ hκ h0 ht0
    rw [← hM] at hs
    have n0 := h.nonneg hP h0 ht0 0
    have n1 := h.nonneg hP h0 ht0 1
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · exact n0
      · exact n1
    · fin_cases i
      · exact show c t 0 ≤ M by linarith
      · exact show c t 1 ≤ M by linarith
  have hN' : ∀ t, 1 ≤ t → HasDerivWithinAt (fun t => c t 0) (F₀ (c t)) (Ici 1) t :=
    fun t ht => (h.hasDerivWithinAt_inversion (zero_le_one.trans ht)).mono
      (Ici_subset_Ici.2 zero_le_one)
  -- the derivative of the inversion is Lipschitz continuous, so it tends to zero
  have hF₀L : ∃ L, LipschitzOnWith L (fun t => F₀ (c t)) (Ici 1) := by
    set Φ : (Fin 2 → ℝ) → ℝ := fun x => -(Γ * F₀ x) - G * (F₀ x * x 1 + x 0 * F₁ x) with hΦ
    have hΦc : Continuous Φ := by fun_prop
    obtain ⟨L, hL⟩ := exists_bound_along isCompact_Icc hcK hΦc.continuousOn
    refine ⟨L, (convex_Ici 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (f' := fun t => Φ (c t)) (fun t ht => ?_) hL⟩
    have hn' := (h.hasDerivWithinAt_photons (t := t) (zero_le_one.trans ht)).mono
      (Ici_subset_Ici.2 zero_le_one)
    refine ((((hN' t ht).const_mul Γ).const_sub P).sub
      (((hN' t ht).const_mul G).mul hn')).congr_deriv ?_
    simp only [hΦ, hF1]
    ring
  obtain ⟨L, hF₀L⟩ := hF₀L
  have hF₀lim := tendsto_zero_of_tendsto_of_lipschitzOnWith hN hN' hF₀L
  have hlim := ((tendsto_const_nhds (x := P)).sub (hN.const_mul Γ)).sub hF₀lim
    |>.div (hN.const_mul G) (mul_ne_zero hG hNb.ne')
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hN.eventually_const_lt hNb] with t ht
  have := ht.ne'
  simp only [hF0, Pi.div_apply]
  field_simp
  ring

/-- A bound on the term `x - a - a log (x/a)` keeps `x > 0` away from zero. -/
private theorem le_of_entropyTerm_le {a x C : ℝ} (ha : 0 < a) (hx : 0 < x)
    (h : entropyTerm a x ≤ C) : a * exp (-(C + a) / a) ≤ x := by
  have h2 : -(C + a) / a ≤ log (x / a) := by
    rw [div_le_iff₀ ha]
    unfold entropyTerm at h
    linarith [mul_comm a (log (x / a))]
  have h3 := exp_le_exp.2 h2
  rw [exp_log (div_pos hx ha), le_div_iff₀ ha, mul_comm] at h3
  exact h3

/-- While the solution stays in a box away from `N = 0`, the derivative of the function of
Lyapunov is Lipschitz continuous. -/
private theorem exists_lipschitzOnWith_lyapunovRate (h : IsRateSolution P Γ G κ c) {Nb nb m M : ℝ}
    (hm0 : 0 < m) (hcK : ∀ t, 1 ≤ t → c t ∈ Icc ![m, 0] ![M, M]) :
    ∃ L, LipschitzOnWith L
      (fun t => -(Γ + G * nb) * ((c t 0 - Nb) ^ 2 / c t 0) - (κ - G * Nb) * c t 1) (Ici 1) := by
  set K : Set (Fin 2 → ℝ) := Icc ![m, 0] ![M, M] with hK
  have hK0 : ∀ x ∈ K, x 0 ≠ 0 := fun x hx => (hm0.trans_le (hx.1 0)).ne'
  set F₀ : (Fin 2 → ℝ) → ℝ := fun x => P - Γ * x 0 - G * x 0 * x 1 with hF0
  set F₁ : (Fin 2 → ℝ) → ℝ := fun x => (G * x 0 - κ) * x 1 with hF1
  have hN' : ∀ t, 1 ≤ t → HasDerivWithinAt (fun t => c t 0) (F₀ (c t)) (Ici 1) t :=
    fun t ht => (h.hasDerivWithinAt_inversion (zero_le_one.trans ht)).mono
      (Ici_subset_Ici.2 zero_le_one)
  have hn' : ∀ t, 1 ≤ t → HasDerivWithinAt (fun t => c t 1) (F₁ (c t)) (Ici 1) t :=
    fun t ht => (h.hasDerivWithinAt_photons (zero_le_one.trans ht)).mono
      (Ici_subset_Ici.2 zero_le_one)
  set Φ : (Fin 2 → ℝ) → ℝ := fun x =>
    -(Γ + G * nb) * (F₀ x - Nb ^ 2 / x 0 ^ 2 * F₀ x) - (κ - G * Nb) * F₁ x with hΦ
  have hΦc : ContinuousOn Φ K := by
    have hdiv : ContinuousOn (fun x : Fin 2 → ℝ => Nb ^ 2 / x 0 ^ 2) K :=
      continuousOn_const.div (by fun_prop) fun x hx => pow_ne_zero _ (hK0 x hx)
    have h0c : Continuous F₀ := by fun_prop
    have h1c : Continuous F₁ := by fun_prop
    exact (continuousOn_const.mul (h0c.continuousOn.sub (hdiv.mul h0c.continuousOn))).sub
      (continuousOn_const.mul h1c.continuousOn)
  obtain ⟨L, hL⟩ := exists_bound_along isCompact_Icc hcK hΦc
  refine ⟨L, (convex_Ici 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun t => Φ (c t)) (fun t ht => ?_) hL⟩
  have hN := hK0 _ (hcK t ht)
  have hsq := (((hN' t ht).sub_const Nb).pow 2).div (hN' t ht) hN
  refine ((hsq.const_mul (-(Γ + G * nb))).sub
    ((hn' t ht).const_mul (κ - G * Nb))).congr_deriv ?_
  simp only [hΦ, Pi.pow_apply]
  field_simp
  ring

/-- If `g → 0` and `-g` dominates `(N - N̄)²/N` while `N` stays bounded, then `N → N̄`. -/
private theorem tendsto_of_tendsto_zero_of_drop {N g : ℝ → ℝ} {Nb M k : ℝ} (hk : 0 < k)
    (hg : Tendsto g atTop (𝓝 0))
    (h : ∀ᶠ t in atTop, 0 < N t ∧ N t ≤ M ∧ k * ((N t - Nb) ^ 2 / N t) ≤ -g t) :
    Tendsto N atTop (𝓝 Nb) := by
  have hsqlim : Tendsto (fun t => (N t - Nb) ^ 2) atTop (𝓝 0) := by
    have hbig : Tendsto (fun t => M / k * -g t) atTop (𝓝 0) := by
      simpa using hg.neg.const_mul (M / k)
    refine squeeze_zero' (Eventually.of_forall fun t => sq_nonneg _) ?_ hbig
    filter_upwards [h] with t ⟨hN, hNM, hdrop⟩
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]
    calc (N t - Nb) ^ 2 * k
        = N t * (k * ((N t - Nb) ^ 2 / N t)) := by
          field_simp
      _ ≤ M * -g t := mul_le_mul hNM hdrop
          (mul_nonneg hk.le (div_nonneg (sq_nonneg _) hN.le)) (hN.le.trans hNM)
  have habs : Tendsto (fun t => |N t - Nb|) atTop (𝓝 0) := by
    have := hsqlim.sqrt
    simpa only [sqrt_sq_eq_abs, sqrt_zero] using this
  exact tendsto_sub_nhds_zero_iff.1 ((tendsto_zero_iff_abs_tendsto_zero _).2 habs)

/-- A solution tends to the steady state `(N̄, n̄)` with `N̄ > 0` that is stable: the common part
of the cases below and above threshold. -/
private theorem tendsto_steadyState (h : IsRateSolution P Γ G κ c) (hP : 0 < P) (hΓ : 0 < Γ)
    (hG : 0 < G) (hκ : 0 < κ) (h0 : ∀ i, 0 ≤ c 0 i) {Nb nb : ℝ} (hNb : 0 < Nb) (hnb : 0 ≤ nb)
    (hbal : P = Γ * Nb + G * Nb * nb) (hcomp : nb * (G * Nb - κ) = 0) (hstab : G * Nb ≤ κ)
    (hseed : 0 < nb → 0 < c 0 1) :
    Tendsto (fun t => c t 0) atTop (𝓝 Nb) ∧ Tendsto (fun t => c t 1) atTop (𝓝 nb) := by
  set M := max (c 0 0 + c 0 1) (P / min Γ κ) with hM
  have hbound : ∀ t, 0 ≤ t → c t 0 ≤ M ∧ c t 1 ≤ M := fun t ht => by
    have hs := h.add_le hP.le hΓ hκ h0 ht
    rw [← hM] at hs
    have n0 := h.nonneg hP.le h0 ht 0
    have n1 := h.nonneg hP.le h0 ht 1
    exact ⟨by linarith, by linarith⟩
  have hNpos : ∀ t, 0 < t → 0 < c t 0 := fun t ht => inversion_pos h hP h0 ht
  have hnpos : 0 < nb → ∀ t, 0 ≤ t → 0 < c t 1 := fun hn t ht =>
    photons_pos h hP.le h0 (hseed hn) ht
  -- the function of Lyapunov and its derivative
  set V : ℝ → ℝ := fun t => entropyTerm Nb (c t 0) + entropyTerm nb (c t 1) with hV
  set g : ℝ → ℝ := fun t =>
    -(Γ + G * nb) * ((c t 0 - Nb) ^ 2 / c t 0) - (κ - G * Nb) * c t 1 with hg
  have hVd : ∀ t, 1 ≤ t → HasDerivWithinAt V (g t) (Ici 1) t := fun t ht => by
    have ht0 : 0 < t := one_pos.trans_le ht
    have hN := (hNpos t ht0).ne'
    have hn : nb ≠ 0 → c t 1 ≠ 0 := fun hn => (hnpos (hnb.lt_of_ne' hn) t ht0.le).ne'
    exact (hasDerivWithinAt_lyapunov h hbal hcomp ht0.le hN hn).mono
      (Ici_subset_Ici.2 zero_le_one)
  have hsqnn : ∀ t, 1 ≤ t → 0 ≤ (c t 0 - Nb) ^ 2 / c t 0 := fun t ht =>
    div_nonneg (sq_nonneg _) (hNpos t (one_pos.trans_le ht)).le
  have hΓn : 0 < Γ + G * nb := by positivity
  have hdrop : ∀ t, 1 ≤ t → (Γ + G * nb) * ((c t 0 - Nb) ^ 2 / c t 0) ≤ -g t := fun t ht => by
    have := mul_nonneg (sub_nonneg.2 hstab) (h.nonneg hP.le h0 (zero_le_one.trans ht) 1)
    simp only [hg]
    linarith
  have hg0 : ∀ t, 1 ≤ t → g t ≤ 0 := fun t ht => by
    linarith [hdrop t ht, mul_nonneg hΓn.le (hsqnn t ht)]
  have hVnn : ∀ t, 1 ≤ t → 0 ≤ entropyTerm Nb (c t 0) ∧ 0 ≤ entropyTerm nb (c t 1) :=
    fun t ht => by
      have ht0 : 0 < t := one_pos.trans_le ht
      exact ⟨entropyTerm_nonneg hNb.le (hNpos t ht0).le fun _ => hNpos t ht0,
        entropyTerm_nonneg hnb (h.nonneg hP.le h0 ht0.le 1) fun hn => hnpos hn t ht0.le⟩
  have hVanti : AntitoneOn V (Ici 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 1)
      (fun t ht => (hVd t ht).continuousWithinAt) (f' := g) (fun t ht => ?_) (fun t ht => ?_)
    · exact (hVd t (interior_subset ht)).mono interior_subset
    · exact hg0 t (interior_subset ht)
  -- so the inversion stays away from zero
  set m := Nb * exp (-(V 1 + Nb) / Nb) with hm
  have hm0 : 0 < m := mul_pos hNb (exp_pos _)
  have hNm : ∀ t, 1 ≤ t → m ≤ c t 0 := fun t ht =>
    le_of_entropyTerm_le hNb (hNpos t (one_pos.trans_le ht))
      ((le_add_of_nonneg_right (hVnn t ht).2).trans (hVanti self_mem_Ici ht ht))
  set K : Set (Fin 2 → ℝ) := Icc ![m, 0] ![M, M] with hK
  have hcK : ∀ t, 1 ≤ t → c t ∈ K := fun t ht => by
    have ht0 : (0 : ℝ) ≤ t := zero_le_one.trans ht
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · exact hNm t ht
      · exact h.nonneg hP.le h0 ht0 1
    · fin_cases i
      · exact (hbound t ht0).1
      · exact (hbound t ht0).2
  have hK0 : ∀ x ∈ K, x 0 ≠ 0 := fun x hx => (hm0.trans_le (hx.1 0)).ne'
  obtain ⟨L, hgL⟩ := exists_lipschitzOnWith_lyapunovRate h (nb := nb) (Nb := Nb) hm0 hcK
  -- `V` decreases and is bounded below, so it converges and its derivative tends to zero
  have hVlim : ∃ l, Tendsto V atTop (𝓝 l) := by
    have hanti : Antitone fun t => V (max t 1) := fun a b hab =>
      hVanti (le_max_right _ _) (le_max_right _ _) (max_le_max_right 1 hab)
    have hbdd : BddBelow (range fun t => V (max t 1)) := ⟨0, by
      rintro _ ⟨t, rfl⟩
      have := hVnn (max t 1) (le_max_right _ _)
      exact add_nonneg this.1 this.2⟩
    refine ⟨_, (tendsto_atTop_ciInf hanti hbdd).congr' ?_⟩
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  obtain ⟨l, hl⟩ := hVlim
  have hglim := tendsto_zero_of_tendsto_of_lipschitzOnWith hl hVd hgL
  have hNlim : Tendsto (fun t => c t 0) atTop (𝓝 Nb) := by
    refine tendsto_of_tendsto_zero_of_drop (M := M) (g := g) hΓn hglim ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    exact ⟨hNpos t (one_pos.trans_le ht), (hbound t (zero_le_one.trans ht)).1, hdrop t ht⟩
  refine ⟨hNlim, ?_⟩
  have hlim := tendsto_photons_of_tendsto_inversion h hP.le hΓ hG.ne' hκ h0 hNb hNlim
  have e : (P - Γ * Nb) / (G * Nb) = nb := by
    rw [div_eq_iff (mul_pos hG hNb).ne', hbal]
    ring
  rwa [e] at hlim

/-! ### Below and above threshold -/

/-- **Up to the threshold the laser stays dark**: for `P ≤ P_th` every solution tends to
`N = P/Γ`, `n = 0`. -/
theorem IsRateSolution.tendsto_of_le_threshold (h : IsRateSolution P Γ G κ c) (hP : 0 ≤ P)
    (hΓ : 0 < Γ) (hG : 0 < G) (hκ : 0 < κ) (h0 : ∀ i, 0 ≤ c 0 i)
    (hth : P ≤ thresholdPump Γ G κ) :
    Tendsto (fun t => c t 0) atTop (𝓝 (P / Γ)) ∧ Tendsto (fun t => c t 1) atTop (𝓝 0) := by
  rcases hP.eq_or_lt with hz | hP'
  swap
  · have hNb : 0 < P / Γ := div_pos hP' hΓ
    refine tendsto_steadyState h hP' hΓ hG hκ h0 hNb le_rfl ?_ (zero_mul _) ?_
      (fun h => absurd h (lt_irrefl 0))
    · rw [mul_zero, add_zero, mul_div_cancel₀ _ hΓ.ne']
    · rw [thresholdPump, le_div_iff₀ hG] at hth
      rw [mul_div_assoc', div_le_iff₀ hΓ]
      linarith
  · -- without pump `N + n` decays exponentially
    have hm : 0 < min Γ κ := lt_min hΓ hκ
    set S : ℝ → ℝ := fun t => (c t 0 + c t 1) * exp (min Γ κ * t) with hS
    have hSd : ∀ t, 0 ≤ t → HasDerivWithinAt S
        (((P - Γ * c t 0 - κ * c t 1) + min Γ κ * (c t 0 + c t 1)) * exp (min Γ κ * t))
        (Ici 0) t := fun t ht => by
      have he : HasDerivWithinAt (fun t => exp (min Γ κ * t))
          (exp (min Γ κ * t) * min Γ κ) (Ici 0) t := by
        simpa using ((hasDerivWithinAt_id t (Ici 0)).const_mul (min Γ κ)).exp
      refine (((h.hasDerivWithinAt_inversion ht).add
        (h.hasDerivWithinAt_photons ht)).mul he).congr_deriv ?_
      simp only [Pi.add_apply]
      ring
    have hanti : AntitoneOn S (Ici 0) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
        (fun t ht => (hSd t ht).continuousWithinAt)
        (f' := fun t => ((P - Γ * c t 0 - κ * c t 1) + min Γ κ * (c t 0 + c t 1))
          * exp (min Γ κ * t))
        (fun t ht => (hSd t (interior_subset ht)).mono interior_subset) (fun t ht => ?_)
      have ht0 : (0 : ℝ) ≤ t := interior_subset ht
      have h1 := mul_le_mul_of_nonneg_right (min_le_left Γ κ) (h.nonneg hP h0 ht0 0)
      have h2 := mul_le_mul_of_nonneg_right (min_le_right Γ κ) (h.nonneg hP h0 ht0 1)
      refine mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
      rw [← hz, mul_add]
      linarith
    have hSlim : Tendsto (fun t => S 0 * exp (-(min Γ κ * t))) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hm)).const_mul (S 0)
    have hle : ∀ t, 0 ≤ t → c t 0 + c t 1 ≤ S 0 * exp (-(min Γ κ * t)) := fun t ht => by
      rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
      exact hanti self_mem_Ici ht ht
    have key : ∀ i : Fin 2, Tendsto (fun t => c t i) atTop (𝓝 0) := fun i => by
      refine squeeze_zero' ?_ ?_ hSlim
      · filter_upwards [eventually_ge_atTop 0] with t ht
        exact h.nonneg hP h0 ht i
      · filter_upwards [eventually_ge_atTop 0] with t ht
        have n0 := h.nonneg hP h0 ht 0
        have n1 := h.nonneg hP h0 ht 1
        refine le_trans ?_ (hle t ht)
        fin_cases i
        · exact le_add_of_nonneg_right n1
        · exact le_add_of_nonneg_left n0
    rw [← hz, zero_div]
    exact ⟨key 0, key 1⟩

/-- **The laser above threshold**: for `P > P_th` every solution with photons at the start tends
to `N* = κ/G`, `n* = (P - P_th)/κ`. The inversion stays at its value at threshold, and every
further pump quantum becomes a photon. -/
theorem IsRateSolution.tendsto_of_threshold_lt (h : IsRateSolution P Γ G κ c) (hΓ : 0 < Γ)
    (hG : 0 < G) (hκ : 0 < κ) (h0 : ∀ i, 0 ≤ c 0 i) (hn : 0 < c 0 1)
    (hth : thresholdPump Γ G κ < P) :
    Tendsto (fun t => c t 0) atTop (𝓝 (κ / G)) ∧
      Tendsto (fun t => c t 1) atTop (𝓝 ((P - thresholdPump Γ G κ) / κ)) := by
  have hP : 0 < P := lt_trans (div_pos (mul_pos hΓ hκ) hG) hth
  have hG' := hG.ne'
  have hκ' := hκ.ne'
  refine tendsto_steadyState h hP hΓ hG hκ h0 (div_pos hκ hG)
    (div_nonneg (sub_nonneg.2 hth.le) hκ.le) ?_ ?_ (mul_div_cancel₀ _ hG').le fun _ => hn
  · rw [thresholdPump]
    field_simp
    ring
  · rw [mul_div_cancel₀ _ hG', sub_self, mul_zero]

/-! ### Relaxation oscillations -/

/-- The matrix of the linearized rate equations at the state `(N, n)`. -/
def rateJacobian (Γ G κ N n : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-(Γ + G * n), -(G * N); G * n, G * N - κ]

/-- `rateJacobian` is the derivative of the right-hand side of the rate equations. -/
theorem hasFDerivAt_rateField (P Γ G κ : ℝ) (x : Fin 2 → ℝ) :
    HasFDerivAt (rateField P Γ G κ)
      (Matrix.toLin' (rateJacobian Γ G κ (x 0) (x 1))).toContinuousLinearMap x := by
  have h : ∀ i : Fin 2, HasFDerivAt (fun x : Fin 2 → ℝ => x i)
      (ContinuousLinearMap.proj (R := ℝ) i) x := fun i => hasFDerivAt_apply i x
  refine hasFDerivAt_pi'.2 fun i => ?_
  fin_cases i
  · refine ((((h 0).const_mul Γ).const_sub P).sub
      (((h 0).const_mul G).mul (h 1))).congr_fderiv ?_
    ext v
    simp [rateJacobian, dotProduct, Fin.sum_univ_two]
    ring
  · refine ((((h 0).const_mul G).sub_const κ).mul (h 1)).congr_fderiv ?_
    ext v
    simp [rateJacobian, dotProduct, Fin.sum_univ_two]
    ring

/-- The characteristic polynomial at the state above threshold, `N = κ/G` and `n = n*`:
`λ² + (Γ + G n*) λ + G κ n*`. -/
theorem rate_det_eq (Γ κ n : ℝ) (hG : G ≠ 0) (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        - (rateJacobian Γ G κ (κ / G) n).map (algebraMap ℝ ℂ)).det
      = z ^ 2 + ((Γ + G * n : ℝ) : ℂ) * z + ((G * κ * n : ℝ) : ℂ) := by
  have e : G * (κ / G) = κ := mul_div_cancel₀ _ hG
  rw [rateJacobian, e, sub_self]
  simp only [Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply,
    Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Complex.coe_algebraMap,
    Matrix.one_apply_ne (zero_ne_one' (Fin 2)), Matrix.one_apply_ne (one_ne_zero' (Fin 2))]
  push_cast
  ring

/-- **The state above threshold is linearly stable**: all eigenvalues have a negative real
part. -/
theorem rate_eigenvalues_re_neg {n : ℝ} (hΓ : 0 < Γ) (hG : 0 < G) (hκ : 0 < κ) (hn : 0 < n)
    {z : ℂ} (hz : (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)
      - (rateJacobian Γ G κ (κ / G) n).map (algebraMap ℝ ℂ)).det = 0) : z.re < 0 := by
  rw [rate_det_eq Γ κ n hG.ne'] at hz
  have h1 : -(Γ + G * n) < 0 := neg_neg_of_pos (by positivity)
  have h2 : 0 < G * κ * n := by positivity
  refine forall_root_re_neg_iff.2 ⟨h1, h2⟩ z ?_
  rw [Complex.ofReal_neg, neg_mul, sub_neg_eq_add]
  exact hz

/-- **Relaxation oscillations**: there is an eigenvalue that is not real exactly if
`(Γ + G n*)² < 4 G κ n*`. -/
theorem rate_eigenvalues_oscillating_iff (Γ κ n : ℝ) (hG : G ≠ 0) :
    (∃ z : ℂ, (z • (1 : Matrix (Fin 2) (Fin 2) ℂ)
        - (rateJacobian Γ G κ (κ / G) n).map (algebraMap ℝ ℂ)).det = 0 ∧ z.im ≠ 0)
      ↔ (Γ + G * n) ^ 2 < 4 * (G * κ * n) := by
  simp only [rate_det_eq Γ κ n hG]
  set τ := Γ + G * n
  set δ := G * κ * n
  constructor
  · rintro ⟨z, hz, him⟩
    have h1 := congrArg Complex.re hz
    have h2 := congrArg Complex.im hz
    simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_re, zero_mul, sub_zero] at h1
    simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.zero_im, zero_mul, add_zero] at h2
    have h3 : z.im * (2 * z.re + τ) = 0 := by linear_combination h2
    have h4 : z.re = -τ / 2 := by linarith [(mul_eq_zero.1 h3).resolve_left him]
    rw [h4] at h1
    nlinarith [mul_self_pos.2 him]
  · intro h
    set s := √(4 * δ - τ ^ 2) with hs
    have hs0 : 0 < s := sqrt_pos.2 (sub_pos.2 h)
    have hs2 : (s : ℂ) ^ 2 = 4 * δ - τ ^ 2 := by
      exact_mod_cast sq_sqrt (sub_pos.2 h).le
    refine ⟨((-τ / 2 : ℝ) : ℂ) + ((s / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
    · push_cast
      linear_combination (s : ℂ) ^ 2 / 4 * Complex.I_sq - hs2 / 4
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact (half_pos hs0).ne'

end PhysicsMath.Optics.Lasers
