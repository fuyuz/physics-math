module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.NumberTheory.Harmonic.Bounds
public import PhysicsMath.Mathematics.DecayChain
public import PhysicsMath.Mathematics.Tanhc
public import PhysicsMath.QuantumMechanics.AngularMomentum.Representations

/-!
# Superradiance (Dicke)

`N` atoms with two levels in a region much smaller than the wavelength couple to the field only
through the sum of their lowering operators: they form a collective spin `J = N/2`, and light is
emitted at the rate `Γ ⟨S₊ S₋⟩`, in the state `|J, M⟩` at `Γ (J + M)(J - M + 1)`. With all atoms
excited, `M = J`, this is `Γ N`, as for independent atoms; half way down, `M = 0`, it is
`Γ (N/2)(N/2 + 1)`, more than `N²/4` times that of one atom. Without correlations the inversion
obeys `M' = -Γ (J + M)(J - M + 1)`: a pulse of the height `Γ (J + ½)²`, proportional to `N²`, and of
a duration proportional to `1/N`. For the exact chain of decays the mean time until all photons are
out is `2 H_N/(Γ (N + 1))`, of the order `(log N)/N`, against `H_N/Γ` for independent atoms.

## Physical assumptions
- The atoms stay in the states of the largest collective spin `J = N/2` (the symmetric states), and
  emit at the rate `Γ ‖S₋ψ‖²`, with `S₋` the lowering operator of `spinRep` at `ħ = 1`
  (the lowering operator without the factor `ħ`).
- The equation without correlations (`IsSuperradiantMeanField`, an approximation) and the chain of
  decays of the occupations of the levels `M` (`dickeRates`) are inputs.

## Main results
- `dickeEmission_eq`: **the rate of emission** of `|J, M⟩`
- `dickeEmission_zero_inversion`, `dickeEmission_le`, `dickeEmission_max`
- `IsSuperradiantMeanField.eq_tanh`, `superradiantPulse_le`, `superradiantPulse_delay`:
  **the pulse**
- `meanEmissionTime_superradiant`, `meanEmissionTime_independent`,
  `meanEmissionTime_superradiant_bounds`

## Not covered
Why the dipole interaction of the atoms does not destroy the symmetry; extended samples,
propagation and the direction of the emission; states of smaller collective spin, and the
fluctuations of the delay of the pulse.

## References
- R. H. Dicke, *Coherence in Spontaneous Radiation Processes*, Phys. Rev. 93, 99 (1954)
- M. Gross, S. Haroche, *Superradiance: An essay on the theory of collective spontaneous
  emission*, Phys. Rep. 93, 301 (1982)
-/

@[expose] public section

open Set Filter Real MeasureTheory Finset Matrix PhysicsMath.Mathematics
  PhysicsMath.QuantumMechanics.AngularMomentum
open scoped Topology InnerProductSpace

namespace PhysicsMath.Optics.Lasers

variable {N : ℕ} {Γ : ℝ}

/-! ### The rate of emission -/

/-- The collective spin of `N` atoms in the symmetric states, at `ħ = 1`. -/
noncomputable def dickeSpin (N : ℕ) : Triple 1 (EuclideanSpace ℂ (Fin (N + 1))) :=
  spinRep 1 N one_pos

/-- The state `|J, M⟩` with `J = N/2` and `M = N/2 - k`: `k` photons have been emitted. -/
noncomputable def dickeState (N : ℕ) (k : Fin (N + 1)) : EuclideanSpace ℂ (Fin (N + 1)) :=
  EuclideanSpace.single k 1

/-- The rate of emission `Γ ⟨ψ, S₊ S₋ ψ⟩` in the state `ψ`. -/
noncomputable def dickeEmission (Γ : ℝ) (N : ℕ) (ψ : EuclideanSpace ℂ (Fin (N + 1))) : ℝ :=
  Γ * (⟪ψ, (dickeSpin N).raise ((dickeSpin N).lower ψ)⟫_ℂ).re

/-- `S₊ S₋` is diagonal in the states `|J, M⟩`, with the entries `(N - k)(k + 1)`. -/
private theorem raise_lower_apply (v : EuclideanSpace ℂ (Fin (N + 1))) (k : Fin (N + 1)) :
    (dickeSpin N).raise ((dickeSpin N).lower v) k
      = ((((N : ℝ) - k) * (k + 1) : ℝ) : ℂ) * v k := by
  have h := DFunLike.congr_fun (dickeSpin N).raise_mul_lower v
  have h3 : ∀ u : EuclideanSpace ℂ (Fin (N + 1)), ∀ i : Fin (N + 1),
      (dickeSpin N).J 2 u i = ((1 * (N / 2 - (i : ℕ)) : ℝ) : ℂ) * u i := fun u i => by
    change (thirdMatrix 1 N *ᵥ u.ofLp) i = _
    rw [thirdMatrix, mulVec_diagonal]
  have hsq : (dickeSpin N).sq = casimir 1 N • 1 := spinRep_sq 1 N one_pos
  simp only [mul_apply_eq_comp, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply] at h
  rw [h, hsq]
  simp only [_root_.smul_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    PiLp.add_apply,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h3, casimir]
  push_cast
  ring

/-- The rate of emission of an arbitrary state: the average over the levels. -/
theorem dickeEmission_eq_sum (Γ : ℝ) (v : EuclideanSpace ℂ (Fin (N + 1))) :
    dickeEmission Γ N v = Γ * ∑ k : Fin (N + 1), ((N : ℝ) - k) * (k + 1) * ‖v k‖ ^ 2 := by
  rw [dickeEmission, PiLp.inner_apply, Complex.re_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [raise_lower_apply, RCLike.inner_apply, mul_assoc, Complex.re_ofReal_mul,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **The rate of emission** of the state `|J, M⟩` is `Γ (J + M)(J - M + 1)`. -/
theorem dickeEmission_eq (Γ : ℝ) (k : Fin (N + 1)) {J M : ℝ} (hJ : J = N / 2)
    (hM : M = N / 2 - k) :
    dickeEmission Γ N (dickeState N k) = Γ * ((J + M) * (J - M + 1)) := by
  rw [dickeEmission_eq_sum, sum_eq_single k]
  · rw [dickeState, PiLp.single_apply, ite_eq_left rfl, norm_one, hJ, hM]
    ring
  · intro j _ hj
    rw [dickeState, PiLp.single_apply, ite_eq_right hj, norm_zero]
    ring
  · simp

/-- With all atoms excited the rate is `Γ N`, as for independent atoms. -/
theorem dickeEmission_all_excited (Γ : ℝ) :
    dickeEmission Γ N (dickeState N 0) = Γ * N := by
  rw [dickeEmission_eq Γ 0 rfl rfl, Fin.val_zero, Nat.cast_zero]
  ring

/-- **Half way down** (`N` even, `M = 0`) the rate is `Γ (N/2)(N/2 + 1)`. -/
theorem dickeEmission_zero_inversion (Γ : ℝ) {n : ℕ} (hn : N = 2 * n) (k : Fin (N + 1))
    (hk : (k : ℕ) = n) :
    dickeEmission Γ N (dickeState N k) = Γ * ((N / 2) * (N / 2 + 1)) := by
  rw [dickeEmission_eq Γ k rfl rfl, hk, hn]
  push_cast
  ring

/-- For even `N` no state with norm one emits faster than `|J, 0⟩`. -/
theorem dickeEmission_le (hΓ : 0 ≤ Γ) {n : ℕ} (hn : N = 2 * n)
    (v : EuclideanSpace ℂ (Fin (N + 1))) (hv : ‖v‖ = 1) :
    dickeEmission Γ N v ≤ Γ * ((N / 2) * (N / 2 + 1)) := by
  rw [dickeEmission_eq_sum]
  refine mul_le_mul_of_nonneg_left ?_ hΓ
  have hsum : ∑ k, ‖v k‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
  refine (sum_le_sum (g := fun k => (N : ℝ) / 2 * (N / 2 + 1) * ‖v k‖ ^ 2) fun k _ =>
    mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)).trans_eq (by rw [← mul_sum, hsum, mul_one])
  -- `(N - k)(k + 1) = (n - d)(n + 1 + d)` with `d = k - n`, and `d (d + 1) ≥ 0`
  have hd : (0 : ℝ) ≤ ((k : ℕ) - (n : ℝ)) * ((k : ℕ) - n + 1) := by
    rcases le_or_gt n (k : ℕ) with h | h
    · have : (n : ℝ) ≤ (k : ℕ) := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
    · have : ((k : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have hN : (N : ℝ) = 2 * n := by exact_mod_cast hn
  rw [hN]
  linear_combination hd

/-- The largest rate is more than `Γ N²/4`: the atoms emit together. -/
theorem dickeEmission_max (hΓ : 0 < Γ) (hN : N ≠ 0) {n : ℕ} (hn : N = 2 * n)
    (k : Fin (N + 1)) (hk : (k : ℕ) = n) :
    Γ * N ^ 2 / 4 < dickeEmission Γ N (dickeState N k) := by
  rw [dickeEmission_zero_inversion Γ hn k hk]
  have : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have := mul_pos hΓ this
  linarith

/-! ### Without correlations: the pulse -/

/-- The inversion `M` of `N = 2J` atoms without correlations between them,
`M' = -Γ (J + M)(J - M + 1)` for `t ≥ 0`. -/
def IsSuperradiantMeanField (Γ J : ℝ) (M : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t → HasDerivWithinAt M (-(Γ * ((J + M t) * (J - M t + 1)))) (Ici 0) t

/-- The pulse: `M = ½ - (J + ½) tanh ((J + ½) Γ (t - t₀))`. -/
noncomputable def superradiantInversion (Γ J t₀ t : ℝ) : ℝ :=
  1 / 2 - (J + 1 / 2) * tanh ((J + 1 / 2) * Γ * (t - t₀))

variable {J t t₀ : ℝ} {M : ℝ → ℝ}

theorem hasDerivAt_superradiantInversion (Γ J t₀ t : ℝ) :
    HasDerivAt (superradiantInversion Γ J t₀)
      (-(Γ * ((J + superradiantInversion Γ J t₀ t)
        * (J - superradiantInversion Γ J t₀ t + 1)))) t := by
  have h := ((hasDerivAt_tanh_one_sub_sq ((J + 1 / 2) * Γ * (t - t₀))).comp t
    (((hasDerivAt_id t).sub_const t₀).const_mul ((J + 1 / 2) * Γ))).const_mul
      (J + 1 / 2) |>.const_sub (1 / 2)
  refine h.congr_deriv ?_
  rw [superradiantInversion]
  ring

/-- The pulse solves the equation. -/
theorem isSuperradiantMeanField_inversion (Γ J t₀ : ℝ) :
    IsSuperradiantMeanField Γ J (superradiantInversion Γ J t₀) := fun t _ =>
  (hasDerivAt_superradiantInversion Γ J t₀ t).hasDerivWithinAt

/-- **Every solution that starts between the two steady states is a pulse.** -/
theorem IsSuperradiantMeanField.eq_tanh (h : IsSuperradiantMeanField Γ J M) (hΓ : Γ ≠ 0)
    (h1 : -J < M 0) (h2 : M 0 < J + 1) :
    ∃ t₀, ∀ t, 0 ≤ t → M t = superradiantInversion Γ J t₀ t := by
  set a := J + 1 / 2 with ha
  have ha0 : 0 < a := by linarith
  set u := (1 / 2 - M 0) / a with hu
  have hu1 : u ∈ Set.Ioo (-1 : ℝ) 1 := by
    constructor
    · rw [hu, lt_div_iff₀ ha0]
      linarith
    · rw [hu, div_lt_one ha0]
      linarith
  set t₀ := -(artanh u / (a * Γ)) with ht₀
  set V := superradiantInversion Γ J t₀ with hV
  have hV0 : V 0 = M 0 := by
    have e : a * Γ * (0 - t₀) = artanh u := by
      rw [ht₀, zero_sub, neg_neg, mul_div_cancel₀ _ (mul_ne_zero ha0.ne' hΓ)]
    rw [hV, superradiantInversion, ← ha, e, tanh_artanh hu1, hu, mul_div_cancel₀ _ ha0.ne']
    ring
  refine ⟨t₀, fun T hT => ?_⟩
  -- the difference obeys a linear equation
  have hMc : ContinuousOn M (Icc 0 T) := fun s hs =>
    (h s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun s =>
    (hasDerivAt_superradiantInversion Γ J t₀ s).continuousAt
  set g : ℝ → ℝ := fun s => Γ * (M s + V s - 1) with hg
  have hgc : ContinuousOn g (Icc 0 T) :=
    continuousOn_const.mul ((hMc.add hVc.continuousOn).sub continuousOn_const)
  set G : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, Set.IccExtend hT (fun x => g x) r with hG
  have hgext : Continuous (Set.IccExtend hT fun x => g x) :=
    hgc.domRestrict.Icc_extend'
  have hGd : ∀ s, HasDerivAt G (Set.IccExtend hT (fun x => g x) s) s := fun s =>
    (hgext.integral_hasStrictDerivAt 0 s).hasDerivAt
  set D : ℝ → ℝ := fun s => (M s - V s) * exp (-G s) with hD
  have hDd : ∀ s ∈ Ico 0 T, HasDerivWithinAt D 0 (Ici s) s := by
    intro s hs
    have hMd := (h s hs.1).mono (Ici_subset_Ici.2 hs.1)
    have hVd := (hasDerivAt_superradiantInversion Γ J t₀ s).hasDerivWithinAt (s := Ici s)
    rw [← hV] at hVd
    refine ((hMd.sub hVd).mul (hGd s).neg.exp.hasDerivWithinAt).congr_deriv ?_
    rw [Set.IccExtend_of_mem hT _ (Ico_subset_Icc_self hs)]
    simp only [hg, Pi.sub_apply, Pi.neg_apply]
    ring
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun s => (hGd s).continuousAt
  have h0 := constant_of_has_deriv_right_zero (a := 0) (b := T) (f := D)
    ((hMc.sub hVc.continuousOn).mul hGc.neg.rexp.continuousOn) hDd T ⟨hT, le_rfl⟩
  simp only [hD, hV0, sub_self, zero_mul] at h0
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (exp_pos _).ne')

/-- The rate of emission along the pulse is `Γ a²/cosh² (a Γ (t - t₀))` with `a = J + ½`: a pulse
of one shape, of height `∝ a²` and of duration `∝ 1/a`. -/
theorem superradiantPulse_eq (Γ J t₀ t : ℝ) :
    Γ * ((J + superradiantInversion Γ J t₀ t) * (J - superradiantInversion Γ J t₀ t + 1))
      = Γ * (J + 1 / 2) ^ 2 / cosh ((J + 1 / 2) * Γ * (t - t₀)) ^ 2 := by
  have e := one_sub_tanh_sq ((J + 1 / 2) * Γ * (t - t₀))
  rw [superradiantInversion, div_eq_mul_one_div (Γ * (J + 1 / 2) ^ 2), ← e]
  ring

/-- **The height of the pulse** is `Γ (J + ½)²`, reached at `t = t₀`. -/
theorem superradiantPulse_le (hΓ : 0 ≤ Γ) (J t₀ t : ℝ) :
    Γ * ((J + superradiantInversion Γ J t₀ t) * (J - superradiantInversion Γ J t₀ t + 1))
        ≤ Γ * (J + 1 / 2) ^ 2
      ∧ Γ * ((J + superradiantInversion Γ J t₀ t₀) * (J - superradiantInversion Γ J t₀ t₀ + 1))
        = Γ * (J + 1 / 2) ^ 2 := by
  constructor
  · rw [superradiantPulse_eq]
    exact div_le_self (mul_nonneg hΓ (sq_nonneg _)) (one_le_pow₀ (one_le_cosh _))
  · rw [superradiantPulse_eq, sub_self, mul_zero, cosh_zero, one_pow, div_one]

/-- **The delay of the pulse**: with all `N` atoms excited at the start, `M(0) = N/2`, the maximum
comes at `t₀ = log N / (Γ (N + 1))`. -/
theorem superradiantPulse_delay (hΓ : Γ ≠ 0) (hN : N ≠ 0) (h : IsSuperradiantMeanField Γ (N / 2) M)
    (h0 : M 0 = N / 2) (ht : 0 ≤ t) :
    M t = superradiantInversion Γ (N / 2) (log N / (Γ * (N + 1))) t := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
  set V := superradiantInversion Γ (N / 2) (log N / (Γ * (N + 1))) with hV
  have hV0 : V 0 = N / 2 := by
    have e : ((N : ℝ) / 2 + 1 / 2) * Γ * (0 - log N / (Γ * (N + 1))) = -(log N / 2) := by
      field_simp
      ring
    have ht : tanh (log N / 2) = (N - 1) / (N + 1) := by
      have h2 : exp (log N / 2) * exp (log N / 2) = N := by
        rw [← exp_add, add_halves, exp_log hNr]
      rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
      have h3 := (exp_pos (log N / 2)).ne'
      have h4 : (N : ℝ) + 1 ≠ 0 := by positivity
      generalize exp (log N / 2) = y at h2 h3 ⊢
      rw [← h2] at h4 ⊢
      field_simp
    rw [hV, superradiantInversion, e, tanh_neg, ht]
    field_simp
    ring
  obtain ⟨s₀, hs⟩ := h.eq_tanh hΓ (by rw [h0]; linarith) (by rw [h0]; linarith)
  -- the two pulses agree at the start, so they are the same
  have hs0 : superradiantInversion Γ (N / 2) s₀ 0 = V 0 := by rw [← hs 0 le_rfl, h0, hV0]
  have hinj : s₀ = log N / (Γ * (N + 1)) := by
    have ha : (0 : ℝ) < N / 2 + 1 / 2 := by positivity
    rw [hV, superradiantInversion, superradiantInversion, sub_right_inj,
      mul_right_inj' ha.ne'] at hs0
    have h5 := tanh_injective hs0
    rw [mul_right_inj' (mul_ne_zero ha.ne' hΓ), sub_right_inj] at h5
    exact h5
  rw [hs t ht, hinj]

/-! ### The exact chain of decays -/

/-- The rates of the chain of the occupations of the levels `M = N/2 - k`:
`w_k = Γ (N - k)(k + 1)`. -/
def dickeRates (Γ : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ := Γ * (((N : ℝ) - k) * (k + 1))

/-- The rates of the chain are those of the states `|J, M⟩`. -/
theorem dickeRates_eq_emission (Γ : ℝ) (k : Fin (N + 1)) :
    dickeRates Γ N k = dickeEmission Γ N (dickeState N k) := by
  rw [dickeEmission_eq Γ k rfl rfl, dickeRates]
  ring

/-- The rates for independent atoms, of which `N - k` are still excited: `w_k = Γ (N - k)`. -/
def independentRates (Γ : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ := Γ * ((N : ℝ) - k)

private theorem sub_cast_pos {k : Fin (N + 1)} (hk : (k : ℕ) < N) : (0 : ℝ) < N - (k : ℕ) :=
  sub_pos.2 (Nat.cast_lt.2 hk)

/-- The chain of the superradiant decay has a solution with all atoms excited at the start. -/
theorem exists_isDecayChain_dicke (hΓ : 0 < Γ) (N : ℕ) :
    ∃ p, p 0 = Pi.single 0 1 ∧ IsDecayChain (dickeRates Γ N) p := by
  refine exists_isDecayChain (fun k hk => ?_) ?_ _
  · have := sub_cast_pos hk
    exact mul_pos hΓ (mul_pos this (by positivity))
  · rw [dickeRates, Fin.val_last, sub_self, zero_mul, mul_zero]

private theorem harmonic_real (N : ℕ) :
    (harmonic N : ℝ) = ∑ k : Fin N, (((k : ℕ) : ℝ) + 1)⁻¹ := by
  rw [harmonic, Rat.cast_sum, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun k _ => by push_cast; rfl

/-- The same sum from the other end. -/
private theorem sum_inv_sub (N : ℕ) :
    ∑ k : Fin N, ((N : ℝ) - (k : ℕ))⁻¹ = ∑ k : Fin N, (((k : ℕ) : ℝ) + 1)⁻¹ := by
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  have h : ((Fin.revPerm k : Fin N) : ℕ) + 1 + (k : ℕ) = N := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  have h' : (((Fin.revPerm k : Fin N) : ℕ) : ℝ) + 1 + (k : ℕ) = N := by exact_mod_cast h
  rw [← h']
  ring_nf

/-- **The mean time until all photons are emitted** is `2 H_N/(Γ (N + 1))`. -/
theorem meanEmissionTime_superradiant {p : ℝ → Fin (N + 1) → ℝ}
    (h : IsDecayChain (dickeRates Γ N) p) (h0 : p 0 = Pi.single 0 1) :
    ∫ t in Ioi (0 : ℝ), (1 - p t (Fin.last N)) = 2 * harmonic N / (Γ * (N + 1)) := by
  rw [h.integral_one_sub_last h0]
  have e : ∀ k : Fin N, (dickeRates Γ N k.castSucc)⁻¹
      = (Γ * (N + 1))⁻¹ * (((N : ℝ) - (k : ℕ))⁻¹ + (((k : ℕ) : ℝ) + 1)⁻¹) := fun k => by
    have h1 : (N : ℝ) - (k : ℕ) ≠ 0 := (sub_pos.2 (Nat.cast_lt.2 k.2)).ne'
    have h2 : ((k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (N : ℝ) + 1 ≠ 0 := by positivity
    have hΓ : Γ ≠ 0 := fun h' => by
      have := h.rate_pos k.castSucc k.2
      simp [dickeRates, h'] at this
    rw [dickeRates, Fin.val_castSucc]
    field_simp
    ring
  rw [sum_congr rfl fun k _ => e k, ← mul_sum, sum_add_distrib, sum_inv_sub, harmonic_real]
  ring

/-- **Independent atoms** need the time `H_N/Γ` until the last one has emitted. -/
theorem meanEmissionTime_independent {p : ℝ → Fin (N + 1) → ℝ}
    (h : IsDecayChain (independentRates Γ N) p) (h0 : p 0 = Pi.single 0 1) :
    ∫ t in Ioi (0 : ℝ), (1 - p t (Fin.last N)) = harmonic N / Γ := by
  rw [h.integral_one_sub_last h0, harmonic_real, ← sum_inv_sub, div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [independentRates, Fin.val_castSucc, mul_inv]

/-- **The superradiant decay takes a time of the order `(log N)/N`**. -/
theorem meanEmissionTime_superradiant_bounds (hΓ : 0 < Γ) {p : ℝ → Fin (N + 1) → ℝ}
    (h : IsDecayChain (dickeRates Γ N) p) (h0 : p 0 = Pi.single 0 1) :
    2 * log (N + 1) / (Γ * (N + 1)) ≤ ∫ t in Ioi (0 : ℝ), (1 - p t (Fin.last N))
      ∧ ∫ t in Ioi (0 : ℝ), (1 - p t (Fin.last N)) ≤ 2 * (1 + log N) / (Γ * (N + 1)) := by
  rw [meanEmissionTime_superradiant h h0]
  have hd : 0 ≤ Γ * ((N : ℝ) + 1) := by positivity
  have h1 := log_add_one_le_harmonic N
  have h2 := harmonic_le_one_add_log N
  rw [Nat.cast_add, Nat.cast_one] at h1
  exact ⟨div_le_div_of_nonneg_right (by linarith) hd,
    div_le_div_of_nonneg_right (by linarith) hd⟩

end PhysicsMath.Optics.Lasers
