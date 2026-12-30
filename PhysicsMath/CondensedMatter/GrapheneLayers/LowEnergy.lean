module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.Trigonometric
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.BerryPhase

/-!
# The two-band model of low energy of two and more layers

Near a valley the two bands of `J` layers with rhombohedral stacking that are closest to zero are
described by

`H(p) = c [[0, p̄^J], [p^J, 0]]`, `p = p_x + i p_y`

(`J = 1`: one layer; `J = 2`: two layers with Bernal stacking, `c = -v²/γ`). The energies are
`±|c| |p|^J`. The relative phase of the two components of a state turns `J` times when `p` goes once
around the origin, and **Berry's phase is `Jπ` modulo `2π`**.

## Physical assumptions
Non-interacting electrons near one valley; the two-band Hamiltonian of low energy is an input, it is
not derived from the model of `J` layers here (for two layers see `Bilayer.lean`,
`abs_bilayerLower_sub_sq_div_le`).

## Main definitions
- `chiralTwoBand c J p`
- `chiralSpinor J φ`: the eigenvector `(1, e^{iJφ})/√2`

## Main results
- `exists_chiralTwoBand_eigenvector_iff`: the energies are `E² = c² |p|^{2J}`
- `chiralTwoBand_mulVec_chiralSpinor`
- `exp_berryPhase_chiralTwoBand`: **Berry's phase around the valley is `(-1)^J`** for every
  choice of the eigenvectors

## Not covered
Trigonal warping, which splits the point of contact.

## References
- E. McCann, V. I. Fal'ko, *Landau-Level Degeneracy and Quantum Hall Effect in a Graphite Bilayer*,
  Phys. Rev. Lett. **96**, 086805 (2006)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.GrapheneLayers

open Matrix Complex
open PhysicsMath.QuantumMechanics.AdiabaticTheorem
open scoped Real ComplexConjugate InnerProductSpace

/-- The two-band Hamiltonian `c [[0, p̄^J], [p^J, 0]]`. -/
noncomputable def chiralTwoBand (c : ℝ) (J : ℕ) (p : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, c * conj p ^ J; c * p ^ J, 0]

theorem isHermitian_chiralTwoBand (c : ℝ) (J : ℕ) (p : ℂ) :
    (chiralTwoBand c J p).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [chiralTwoBand]

private theorem chiralTwoBand_mulVec (c : ℝ) (J : ℕ) (p : ℂ) (v : Fin 2 → ℂ) :
    chiralTwoBand c J p *ᵥ v = ![c * conj p ^ J * v 1, c * p ^ J * v 0] := by
  ext i
  fin_cases i <;> simp [chiralTwoBand, mulVec, dotProduct, Fin.sum_univ_two]

private theorem mul_conj_pow (c : ℝ) (J : ℕ) (p : ℂ) :
    (c * conj p ^ J) * (c * p ^ J) = ((c * ‖p‖ ^ J : ℝ) : ℂ) ^ 2 := by
  push_cast
  rw [mul_pow, ← pow_mul, mul_comm J, pow_mul, ← conj_mul', mul_pow]
  ring

/-- **The energies** are `±|c| |p|^J`. -/
theorem exists_chiralTwoBand_eigenvector_iff (c : ℝ) (J : ℕ) (p : ℂ) (E : ℝ) :
    (∃ v ≠ 0, chiralTwoBand c J p *ᵥ v = (E : ℂ) • v) ↔ E ^ 2 = (c * ‖p‖ ^ J) ^ 2 := by
  have key : (chiralTwoBand c J p - (E : ℂ) • 1).det
      = ((E ^ 2 - (c * ‖p‖ ^ J) ^ 2 : ℝ) : ℂ) := by
    have h := mul_conj_pow c J p
    rw [det_fin_two]
    have e : chiralTwoBand c J p - (E : ℂ) • 1
        = !![-(E : ℂ), c * conj p ^ J; c * p ^ J, -(E : ℂ)] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [chiralTwoBand]
    rw [e]
    simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one]
    push_cast at h ⊢
    linear_combination (-1 : ℂ) * h
  have h : (∃ v ≠ 0, chiralTwoBand c J p *ᵥ v = (E : ℂ) • v)
      ↔ ∃ v ≠ 0, (chiralTwoBand c J p - (E : ℂ) • 1) *ᵥ v = 0 := by
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  rw [h, exists_mulVec_eq_zero_iff, key, ofReal_eq_zero, sub_eq_zero]

/-- The state `(1, e^{iJφ})/√2`. -/
noncomputable def chiralSpinor (J : ℕ) (φ : ℝ) : EuclideanSpace ℂ (Fin 2) :=
  ((√2)⁻¹ : ℝ) • WithLp.toLp 2 ![1, exp ((J * φ : ℝ) * I)]

/-- `chiralSpinor J φ` has the energy `c ρ^J` at `p = ρ e^{iφ}`. -/
theorem chiralTwoBand_mulVec_chiralSpinor (c : ℝ) (J : ℕ) (ρ φ : ℝ) :
    chiralTwoBand c J (ρ * exp (φ * I)) *ᵥ (chiralSpinor J φ).ofLp
      = ((c * ρ ^ J : ℝ) : ℂ) • (chiralSpinor J φ).ofLp := by
  have e : (exp (φ * I)) ^ J = exp ((J * φ : ℝ) * I) := by
    rw [← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have u : conj (exp ((J * φ : ℝ) * I)) * exp ((J * φ : ℝ) * I) = 1 := by
    rw [conj_mul', norm_exp_ofReal_mul_I, ofReal_one, one_pow]
  have cp : conj ((ρ : ℂ) * exp (φ * I)) ^ J = (ρ : ℂ) ^ J * conj (exp ((J * φ : ℝ) * I)) := by
    rw [map_mul, conj_ofReal, mul_pow, ← map_pow, e]
  rw [chiralSpinor, WithLp.ofLp_smul, mulVec_smul, smul_comm]
  congr 1
  rw [chiralTwoBand_mulVec, cp, mul_pow, e]
  ext i
  fin_cases i
  · change (c : ℂ) * ((ρ : ℂ) ^ J * conj (exp ((J * φ : ℝ) * I))) * exp ((J * φ : ℝ) * I)
      = ((c * ρ ^ J : ℝ) : ℂ) * 1
    push_cast at u ⊢
    linear_combination (c : ℂ) * (ρ : ℂ) ^ J * u
  · change (c : ℂ) * ((ρ : ℂ) ^ J * exp ((J * φ : ℝ) * I)) * 1
      = ((c * ρ ^ J : ℝ) : ℂ) * exp ((J * φ : ℝ) * I)
    push_cast
    ring

/-! ### Berry's phase -/

private theorem norm_chiralSpinor (J : ℕ) (φ : ℝ) : ‖chiralSpinor J φ‖ = 1 := by
  have h : ‖WithLp.toLp 2 ![(1 : ℂ), exp ((J * φ : ℝ) * I)]‖ = √2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [cons_val_zero, cons_val_one, cons_val_fin_one, norm_one, norm_exp_ofReal_mul_I]
    norm_num
  rw [chiralSpinor, norm_smul, h, Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (by positivity)]

private theorem hasDerivAt_chiralSpinor (J : ℕ) (a s : ℝ) :
    HasDerivAt (fun s => chiralSpinor J (a * s))
      (((√2)⁻¹ : ℝ) • (exp ((J * (a * s) : ℝ) * I) * ((J * a : ℝ) * I))
        • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) s := by
  have split : ∀ s, chiralSpinor J (a * s) = ((√2)⁻¹ : ℝ) • (EuclideanSpace.single (0 : Fin 2)
      (1 : ℂ) + exp ((J * (a * s) : ℝ) * I) • EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) :=
    fun s => by
      rw [chiralSpinor]
      congr 1
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp
  have d : HasDerivAt (fun s : ℝ => ((J * (a * s) : ℝ) : ℂ) * I) (((J * a : ℝ) : ℂ) * I) s := by
    have h := (((hasDerivAt_id s).const_mul a).const_mul (J : ℝ)).ofReal_comp.mul_const I
    simpa using h
  rw [funext split]
  exact ((d.cexp.smul_const _).const_add _).const_smul ((√2)⁻¹ : ℝ)

private theorem contDiff_chiralSpinor (J : ℕ) (a : ℝ) :
    ContDiff ℝ 1 fun s => chiralSpinor J (a * s) := by
  refine contDiff_one_iff_deriv.2
    ⟨fun s => (hasDerivAt_chiralSpinor J a s).differentiableAt, ?_⟩
  rw [funext fun s => (hasDerivAt_chiralSpinor J a s).deriv]
  fun_prop

private theorem berryPhase_chiralSpinor (J : ℕ) :
    berryPhase (fun s => chiralSpinor J (2 * π * s)) 1 = -(J * π) := by
  have h : ∀ u : ℝ, (⟪chiralSpinor J (2 * π * u),
      deriv (fun s => chiralSpinor J (2 * π * s)) u⟫_ℂ).im = J * π := fun u => by
    have two : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
      norm_num
    have w : exp ((J * (2 * π * u) : ℝ) * I) * conj (exp ((J * (2 * π * u) : ℝ) * I)) = 1 := by
      rw [mul_conj', norm_exp_ofReal_mul_I, ofReal_one, one_pow]
    have e : ⟪chiralSpinor J (2 * π * u),
        deriv (fun s => chiralSpinor J (2 * π * s)) u⟫_ℂ = ((J * π : ℝ) : ℂ) * I := by
      rw [(hasDerivAt_chiralSpinor J (2 * π) u).deriv, chiralSpinor,
        ← Complex.coe_smul ((√2)⁻¹), ← Complex.coe_smul ((√2)⁻¹), inner_smul_left,
        inner_smul_right, inner_smul_right, EuclideanSpace.inner_single_right, conj_ofReal]
      simp only [cons_val_one, cons_val_fin_one, one_mul]
      rw [show ((J * (2 * π) : ℝ) : ℂ) = 2 * ((J * π : ℝ) : ℂ) by push_cast; ring]
      linear_combination
        (2 * ((J * π : ℝ) : ℂ) * I * (exp ((J * (2 * π * u) : ℝ) * I)
          * conj (exp ((J * (2 * π * u) : ℝ) * I)))) * two + ((J * π : ℝ) : ℂ) * I * w
    rw [e, im_ofReal_mul, I_im, mul_one]
  rw [berryPhase, intervalIntegral.integral_congr fun u _ => h u,
    intervalIntegral.integral_const, sub_zero, one_smul]

/-- **Berry's phase around the valley is `Jπ` modulo `2π`**: for every continuously
differentiable choice `m` of normalized states of energy `c ρ^J` along the circle `|p| = ρ` that
returns to its initial value, `e^{iγ} = (-1)^J`. -/
theorem exp_berryPhase_chiralTwoBand {c ρ : ℝ} (hc : c ≠ 0) (hρ : ρ ≠ 0) (J : ℕ)
    {m : ℝ → EuclideanSpace ℂ (Fin 2)} (hm : ContDiff ℝ 1 m) (hm1 : ∀ s, ‖m s‖ = 1)
    (heig : ∀ s, chiralTwoBand c J (ρ * exp ((2 * π * s : ℝ) * I)) *ᵥ (m s).ofLp
      = ((c * ρ ^ J : ℝ) : ℂ) • (m s).ofLp)
    (hloop : m 1 = m 0) : Complex.exp (I * berryPhase m 1) = (-1) ^ J := by
  set n : ℝ → EuclideanSpace ℂ (Fin 2) := fun s => chiralSpinor J (2 * π * s) with hn
  have n1 : ∀ s, ‖n s‖ = 1 := fun s => norm_chiralSpinor J _
  have loop : n 1 = n 0 := by
    have h : exp ((J * (2 * π * 1) : ℝ) * I) = 1 := by
      rw [← Complex.exp_nat_mul_two_pi_mul_I J]
      push_cast
      ring_nf
    simp only [hn, chiralSpinor, h, mul_zero, ofReal_zero, zero_mul, Complex.exp_zero]
  -- the eigenspace is a line
  have line : ∀ s, m s = ⟪n s, m s⟫_ℂ • n s := fun s => by
    set w := m s - ⟪n s, m s⟫_ℂ • n s with hw
    have orth : ⟪n s, w⟫_ℂ = 0 := by
      rw [hw, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, n1]
      simp
    have eig : chiralTwoBand c J (ρ * exp ((2 * π * s : ℝ) * I)) *ᵥ w.ofLp
        = ((c * ρ ^ J : ℝ) : ℂ) • w.ofLp := by
      have h := chiralTwoBand_mulVec_chiralSpinor c J ρ (2 * π * s)
      rw [hw, WithLp.ofLp_sub, WithLp.ofLp_smul, mulVec_sub, mulVec_smul, heig, h, smul_sub,
        smul_comm]
    have w0 : w.ofLp 0 = 0 := by
      have h1 := congrFun eig 1
      rw [chiralTwoBand_mulVec] at h1
      have e : ((ρ : ℂ) * exp ((2 * π * s : ℝ) * I)) ^ J
          = (ρ : ℂ) ^ J * exp ((J * (2 * π * s) : ℝ) * I) := by
        rw [mul_pow, ← Complex.exp_natCast_mul]
        push_cast
        ring_nf
      simp only [e, cons_val_one, cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h1
      have h2 : w.ofLp 1 = exp ((J * (2 * π * s) : ℝ) * I) * w.ofLp 0 := by
        refine mul_left_cancel₀ (mul_ne_zero (ofReal_ne_zero.2 hc)
          (pow_ne_zero J (ofReal_ne_zero.2 hρ))) ?_
        push_cast at h1 ⊢
        linear_combination (-1 : ℂ) * h1
      have h3 := orth
      have u : conj (exp ((J * (2 * π * s) : ℝ) * I)) * exp ((J * (2 * π * s) : ℝ) * I) = 1 := by
        rw [conj_mul', norm_exp_ofReal_mul_I, ofReal_one, one_pow]
      simp only [hn, chiralSpinor, ← Complex.coe_smul, inner_smul_left, conj_ofReal] at h3
      have h4 := (mul_eq_zero.1 h3).resolve_left
        (ofReal_ne_zero.2 (inv_ne_zero (by positivity)))
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h4
      simp only [RCLike.inner_apply, cons_val_zero, cons_val_one, cons_val_fin_one, map_one,
        mul_one] at h4
      rw [h2] at h4
      have : (2 : ℂ) * w.ofLp 0 = 0 := by linear_combination h4 - w.ofLp 0 * u
      exact (mul_eq_zero.1 this).resolve_left two_ne_zero
    have w1 : w.ofLp 1 = 0 := by
      have h1 := congrFun eig 0
      rw [chiralTwoBand_mulVec] at h1
      simp only [cons_val_zero, Pi.smul_apply, smul_eq_mul, w0, mul_zero] at h1
      have p0 : conj ((ρ : ℂ) * exp ((2 * π * s : ℝ) * I)) ≠ 0 :=
        (map_ne_zero _).2 (mul_ne_zero (ofReal_ne_zero.2 hρ) (Complex.exp_ne_zero _))
      exact (mul_eq_zero.1 h1).resolve_left
        (mul_ne_zero (ofReal_ne_zero.2 hc) (pow_ne_zero J p0))
    have : w = 0 := by
      refine PiLp.ext fun i => ?_
      fin_cases i
      exacts [w0, w1]
    exact sub_eq_zero.1 this
  rw [exp_berryPhase_eq_of_loop hm (contDiff_chiralSpinor J _) hm1 n1 line hloop loop,
    ← hn, berryPhase_chiralSpinor]
  have e : I * ((-(J * π) : ℝ) : ℂ) = J * (-(π * I)) := by
    push_cast
    ring
  rw [e, Complex.exp_natCast_mul, Complex.exp_neg, exp_pi_mul_I, inv_neg_one]

end PhysicsMath.CondensedMatter.GrapheneLayers
