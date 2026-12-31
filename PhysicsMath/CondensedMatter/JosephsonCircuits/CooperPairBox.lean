module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PhysicsMath.Mathematics.BilateralShift
public import PhysicsMath.Mathematics.BoundedPerturbation
public import PhysicsMath.QuantumMechanics.Unbounded.Diagonal

/-!
# The box of Cooper pairs

A small superconducting island joined to a reservoir by a Josephson junction, with `n` excess
Cooper pairs: `(Hψ)_n = 4E_C (n - n_g)² ψ_n - (E_J/2)(ψ_{n+1} + ψ_{n-1})` on `ℓ²(ℤ)`.

## Physical assumptions
- The only degree of freedom is the number `n` of excess Cooper pairs; quasiparticles are absent.
- The charging energy `4E_C (n - n_g)²` with the gate charge `n_g` (`E_C` is the charging energy
  of one electron, from the capacitances) and the coherent tunnelling of single pairs with the
  amplitude `-E_J/2`. `E_C`, `E_J` and `n_g` are inputs.

## Main results
- `boxHamiltonian`: self-adjoint
- `boxHamiltonian_add_one`, `boxHamiltonian_neg`: the operators for `n_g`, `n_g + 1` and `-n_g`
  are unitarily equivalent
- `neg_abs_mul_le_expectation_box`: `H ≥ -|E_J|`
- `det_twoStateMatrix_sub`, `twoStateSplitting`: the two states `n = 0, 1` alone
- `isLeast_splitting`, `hasDerivAt_twoStateSplitting`: the splitting is smallest at
  `n_g = 1/2`, where it does not respond to small changes of `n_g`
- `exists_expectation_eq_twoStateLower`: the variational upper bound for the lowest energy

## Not covered
The spectrum of `H` (Mathieu functions).

## References
- Y. Nakamura, Yu. A. Pashkin, J. S. Tsai, Nature **398**, 786 (1999), doi 10.1038/19718
- J. Koch and others, Phys. Rev. A **76**, 042319 (2007), doi 10.1103/PhysRevA.76.042319
-/

@[expose] public section

open scoped InnerProductSpace
open PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Unbounded

namespace PhysicsMath.CondensedMatter.JosephsonCircuits

/-- The charge basis `|n⟩` of `ℓ²(ℤ)`. -/
noncomputable def chargeBasis : HilbertBasis ℤ ℂ SeqSpace :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ SeqSpace)

theorem chargeBasis_apply (n : ℤ) : chargeBasis n = lp.single 2 n 1 := by
  rw [← HilbertBasis.repr_symm_single]
  rfl

/-- The charging energy `4E_C (n - n_g)²` of `n` Cooper pairs. -/
noncomputable def pairEnergy (EC ng : ℝ) (n : ℤ) : ℝ := 4 * EC * ((n : ℝ) - ng) ^ 2

/-- The tunnelling of pairs `-(E_J/2)(S + S†)`. -/
noncomputable def pairTunnelling (EJ : ℝ) : SeqSpace →L[ℂ] SeqSpace :=
  ((-(EJ / 2) : ℝ) : ℂ) • (shiftOp + star shiftOp)

/-- **The Hamiltonian of the box of Cooper pairs**, on the domain of the charging energy. -/
noncomputable def boxHamiltonian (EC EJ ng : ℝ) : SeqSpace →ₗ.[ℂ] SeqSpace :=
  (pairTunnelling EJ : SeqSpace →ₗ[ℂ] SeqSpace)
    +ᵥ (diagonal chargeBasis (pairEnergy EC ng)).1

/-- The box Hamiltonian is self-adjoint. -/
theorem isSelfAdjoint_boxHamiltonian (EC EJ ng : ℝ) :
    IsSelfAdjoint (boxHamiltonian EC EJ ng) := by
  refine isSelfAdjoint_vadd (diagonal chargeBasis (pairEnergy EC ng)).2 ?_
  refine IsSelfAdjoint.smul ?_ (IsSelfAdjoint.add_star_self _)
  exact Complex.conj_ofReal _

theorem pairTunnelling_apply (EJ : ℝ) (ψ : SeqSpace) (n : ℤ) :
    pairTunnelling EJ ψ n = -(EJ / 2) * (ψ (n + 1) + ψ (n - 1)) := by
  rw [add_comm (ψ (n + 1)), ← shiftOp_apply, ← star_shiftOp_apply]
  simp [pairTunnelling]
  ring

/-- The action of the Hamiltonian on the amplitudes. -/
theorem boxHamiltonian_apply (EC EJ ng : ℝ) (ψ : (boxHamiltonian EC EJ ng).domain) (n : ℤ) :
    boxHamiltonian EC EJ ng ψ n
      = pairEnergy EC ng n * (ψ : SeqSpace) n
        - EJ / 2 * ((ψ : SeqSpace) (n + 1) + (ψ : SeqSpace) (n - 1)) := by
  have h : (diagonal chargeBasis (pairEnergy EC ng)).1 ψ n
      = pairEnergy EC ng n * (ψ : SeqSpace) n :=
    repr_diagonalPMap chargeBasis (pairEnergy EC ng) ψ n
  change pairTunnelling EJ ψ n + (diagonal chargeBasis (pairEnergy EC ng)).1 ψ n = _
  rw [pairTunnelling_apply, h]
  ring

theorem mem_domain_boxHamiltonian_iff (EC EJ ng : ℝ) (ψ : SeqSpace) :
    ψ ∈ (boxHamiltonian EC EJ ng).domain
      ↔ Summable fun n => pairEnergy EC ng n ^ 2 * ‖ψ n‖ ^ 2 := by
  refine (mem_domain_diagonal_iff chargeBasis (pairEnergy EC ng) ψ).trans
    (summable_congr fun n => ?_)
  rw [← chargeBasis.repr_apply_apply]
  rfl

/-- A unitary `U` that intertwines the actions of two box Hamiltonians. -/
private theorem equivalence {EC EJ ng ng' : ℝ} (U : SeqSpace → SeqSpace) (e : ℤ ≃ ℤ)
    (hU : ∀ ψ n, U ψ n = ψ (e n)) (hE : ∀ n, pairEnergy EC ng' n = pairEnergy EC ng (e n))
    (hnb : ∀ (ψ : SeqSpace) n,
      ψ (e (n + 1)) + ψ (e (n - 1)) = ψ (e n + 1) + ψ (e n - 1))
    (ψ : (boxHamiltonian EC EJ ng).domain) :
    ∃ h : U ψ ∈ (boxHamiltonian EC EJ ng').domain,
      boxHamiltonian EC EJ ng' ⟨U ψ, h⟩ = U (boxHamiltonian EC EJ ng ψ) := by
  have h : U ψ ∈ (boxHamiltonian EC EJ ng').domain := by
    rw [mem_domain_boxHamiltonian_iff]
    have hψ := (mem_domain_boxHamiltonian_iff EC EJ ng (ψ : SeqSpace)).1 ψ.2
    refine ((e.summable_iff).2 hψ).congr fun n => ?_
    rw [Function.comp_apply, hE, hU]
  refine ⟨h, lp.ext (funext fun n => ?_)⟩
  rw [boxHamiltonian_apply, hU (boxHamiltonian EC EJ ng ψ), boxHamiltonian_apply, hE]
  simp only [hU, hnb]

/-- **Periodicity in the gate charge**: the shift by one pair maps the operator for `n_g` to the
operator for `n_g + 1`. -/
theorem boxHamiltonian_add_one (EC EJ ng : ℝ) (ψ : (boxHamiltonian EC EJ ng).domain) :
    ∃ h : shiftEquiv ψ ∈ (boxHamiltonian EC EJ (ng + 1)).domain,
      boxHamiltonian EC EJ (ng + 1) ⟨shiftEquiv ψ, h⟩
        = shiftEquiv (boxHamiltonian EC EJ ng ψ) := by
  refine equivalence shiftEquiv (Equiv.subRight 1) (fun _ _ => rfl) (fun n => ?_)
    (fun φ n => ?_) ψ
  · simp only [pairEnergy, Equiv.subRight_apply]
    push_cast
    ring
  · simp only [Equiv.subRight_apply]
    rw [add_sub_cancel_right, sub_add_cancel, sub_sub, add_comm]

/-- The reflection `n ↦ -n` of the number of pairs. -/
noncomputable def chargeReflection : SeqSpace ≃ₗᵢ[ℂ] SeqSpace where
  toFun v := ⟨fun n => v (-n), memℓp_comp_equiv v (Equiv.neg ℤ)⟩
  invFun v := ⟨fun n => v (-n), memℓp_comp_equiv v (Equiv.neg ℤ)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := lp.ext (funext fun n => congrArg v (neg_neg n))
  right_inv v := lp.ext (funext fun n => congrArg v (neg_neg n))
  norm_map' v := by
    have h2 : 0 < (2 : ENNReal).toReal := by norm_num
    rw [lp.norm_eq_tsum_rpow h2, lp.norm_eq_tsum_rpow h2]
    exact congrArg (· ^ (1 / (2 : ENNReal).toReal))
      ((Equiv.neg ℤ).tsum_eq fun n => ‖v n‖ ^ (2 : ENNReal).toReal)

/-- **The reflection** maps the operator for `n_g` to the operator for `-n_g`. -/
theorem boxHamiltonian_neg (EC EJ ng : ℝ) (ψ : (boxHamiltonian EC EJ ng).domain) :
    ∃ h : chargeReflection ψ ∈ (boxHamiltonian EC EJ (-ng)).domain,
      boxHamiltonian EC EJ (-ng) ⟨chargeReflection ψ, h⟩
        = chargeReflection (boxHamiltonian EC EJ ng ψ) := by
  refine equivalence chargeReflection (Equiv.neg ℤ) (fun _ _ => rfl) (fun n => ?_)
    (fun φ n => ?_) ψ
  · simp only [pairEnergy, Equiv.neg_apply]
    push_cast
    ring
  · simp only [Equiv.neg_apply]
    rw [neg_add', neg_sub, sub_eq_neg_add 1 n, add_comm]

/-- **The energy is at least `-|E_J|`.** -/
theorem neg_abs_mul_le_expectation_box {EC : ℝ} (hEC : 0 ≤ EC) (EJ ng : ℝ)
    (ψ : (boxHamiltonian EC EJ ng).domain) :
    -|EJ| * ‖(ψ : SeqSpace)‖ ^ 2 ≤ expectation (boxHamiltonian EC EJ ng) ψ := by
  have h1 : 0 ≤ expectation (diagonal chargeBasis (pairEnergy EC ng)).1 ψ := by
    have h := le_expectation_diagonal chargeBasis (pairEnergy EC ng) (c := 0)
      (fun n => by unfold pairEnergy; positivity) ψ
    rwa [zero_mul] at h
  have hS : ‖shiftOp (ψ : SeqSpace)‖ = ‖(ψ : SeqSpace)‖ := shiftEquiv.norm_map _
  have hS' : ‖star shiftOp (ψ : SeqSpace)‖ = ‖(ψ : SeqSpace)‖ := by
    have h : shiftOp (star shiftOp (ψ : SeqSpace)) = ψ := by
      rw [← mul_apply_eq_comp, shiftOp_mul_star, one_apply_eq_self]
    conv_rhs => rw [← h]
    exact (shiftEquiv.norm_map _).symm
  have h2 : ‖pairTunnelling EJ ψ‖ ≤ |EJ| * ‖(ψ : SeqSpace)‖ := by
    rw [pairTunnelling, FunLike.coe_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_div, abs_two, add_apply]
    calc |EJ| / 2 * ‖shiftOp (ψ : SeqSpace) + star shiftOp (ψ : SeqSpace)‖
        ≤ |EJ| / 2 * (‖(ψ : SeqSpace)‖ + ‖(ψ : SeqSpace)‖) := by
          gcongr
          exact (norm_add_le _ _).trans_eq (by rw [hS, hS'])
      _ = |EJ| * ‖(ψ : SeqSpace)‖ := by ring
  have h3 : |(⟪(ψ : SeqSpace), pairTunnelling EJ ψ⟫_ℂ).re| ≤ |EJ| * ‖(ψ : SeqSpace)‖ ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    calc ‖(ψ : SeqSpace)‖ * ‖pairTunnelling EJ ψ‖
        ≤ ‖(ψ : SeqSpace)‖ * (|EJ| * ‖(ψ : SeqSpace)‖) := by gcongr
      _ = |EJ| * ‖(ψ : SeqSpace)‖ ^ 2 := by ring
  have e : expectation (boxHamiltonian EC EJ ng) ψ
      = (⟪(ψ : SeqSpace), pairTunnelling EJ ψ⟫_ℂ).re
        + expectation (diagonal chargeBasis (pairEnergy EC ng)).1 ψ := by
    unfold expectation
    rw [← Complex.add_re, ← inner_add_right]
    rfl
  rw [e]
  linarith [neg_abs_le (⟪(ψ : SeqSpace), pairTunnelling EJ ψ⟫_ℂ).re]

/-! ### The two states `n = 0` and `n = 1` -/

/-- The matrix `⟨i|H|j⟩` for `i, j ∈ {0, 1}`. -/
noncomputable def twoStateMatrix (EC EJ ng : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 * EC * ng ^ 2, -(EJ / 2); -(EJ / 2), 4 * EC * (1 - ng) ^ 2]

/-- The splitting `√((4E_C (1 - 2n_g))² + E_J²)`. -/
noncomputable def twoStateSplitting (EC EJ ng : ℝ) : ℝ :=
  √((4 * EC * (1 - 2 * ng)) ^ 2 + EJ ^ 2)

/-- The lower energy of the two states. -/
noncomputable def twoStateLower (EC EJ ng : ℝ) : ℝ :=
  (4 * EC * ng ^ 2 + 4 * EC * (1 - ng) ^ 2 - twoStateSplitting EC EJ ng) / 2

/-- The upper energy of the two states. -/
noncomputable def twoStateUpper (EC EJ ng : ℝ) : ℝ :=
  (4 * EC * ng ^ 2 + 4 * EC * (1 - ng) ^ 2 + twoStateSplitting EC EJ ng) / 2

theorem twoStateUpper_sub_lower (EC EJ ng : ℝ) :
    twoStateUpper EC EJ ng - twoStateLower EC EJ ng = twoStateSplitting EC EJ ng := by
  unfold twoStateUpper twoStateLower
  ring

/-- **The energies of the two states**: the characteristic polynomial of the matrix vanishes at
the lower and the upper energy. -/
theorem det_twoStateMatrix_sub (EC EJ ng E : ℝ) :
    (twoStateMatrix EC EJ ng - E • 1).det
      = (E - twoStateLower EC EJ ng) * (E - twoStateUpper EC EJ ng) := by
  have h : twoStateSplitting EC EJ ng ^ 2 = (4 * EC * (1 - 2 * ng)) ^ 2 + EJ ^ 2 :=
    Real.sq_sqrt (by positivity)
  simp [Matrix.det_fin_two, twoStateMatrix, twoStateLower, twoStateUpper]
  linear_combination (1 / 4) * h

/-- **The splitting is at least `|E_J|`, with equality at `n_g = 1/2`** (only there if
`E_C ≠ 0`). -/
theorem isLeast_splitting (EC EJ : ℝ) :
    IsLeast (Set.range (twoStateSplitting EC EJ)) |EJ| := by
  refine ⟨⟨1 / 2, ?_⟩, ?_⟩
  · rw [twoStateSplitting, show (4 * EC * (1 - 2 * (1 / 2))) = 0 by ring, zero_pow two_ne_zero,
      zero_add, Real.sqrt_sq_eq_abs]
  · rintro _ ⟨ng, rfl⟩
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

theorem twoStateSplitting_eq_abs_iff {EC : ℝ} (hEC : EC ≠ 0) (EJ ng : ℝ) :
    twoStateSplitting EC EJ ng = |EJ| ↔ ng = 1 / 2 := by
  rw [twoStateSplitting, ← Real.sqrt_sq_eq_abs, Real.sqrt_inj (by positivity) (sq_nonneg _),
    add_eq_right, sq_eq_zero_iff, mul_eq_zero, or_iff_right (mul_ne_zero four_ne_zero hEC)]
  constructor <;> intro h <;> linarith

/-- **The sweet spot**: at `n_g = 1/2` the splitting does not respond to small changes of
`n_g`. -/
theorem hasDerivAt_twoStateSplitting {EJ : ℝ} (hEJ : EJ ≠ 0) (EC : ℝ) :
    HasDerivAt (twoStateSplitting EC EJ) 0 (1 / 2) := by
  have h : HasDerivAt (fun ng : ℝ => (4 * EC * (1 - 2 * ng)) ^ 2 + EJ ^ 2) 0 (1 / 2) := by
    refine (((((hasDerivAt_id' (1 / 2 : ℝ)).const_mul 2).const_sub 1).const_mul
      (4 * EC)).pow 2 |>.add_const (EJ ^ 2)).congr_deriv ?_
    ring
  refine (h.sqrt ?_).congr_deriv (zero_div _)
  positivity

/-- **The variational upper bound**: a normalised state of the box has the lower energy of the
two-state problem as its energy. So the lowest energy of the box is at most this. -/
theorem exists_expectation_eq_twoStateLower (EC EJ ng : ℝ) :
    ∃ ψ : (boxHamiltonian EC EJ ng).domain, ‖(ψ : SeqSpace)‖ = 1 ∧
      expectation (boxHamiltonian EC EJ ng) ψ = twoStateLower EC EJ ng := by
  obtain ⟨x, y, h1, h2⟩ : ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
      4 * EC * ng ^ 2 * x ^ 2 + 4 * EC * (1 - ng) ^ 2 * y ^ 2 - EJ * (x * y)
        = twoStateLower EC EJ ng := by
    have hdet : (twoStateMatrix EC EJ ng - twoStateLower EC EJ ng • 1).det = 0 := by
      rw [det_twoStateMatrix_sub, sub_self, zero_mul]
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have e0 := congrFun hv 0
    have e1 := congrFun hv 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, twoStateMatrix] at e0 e1
    have hs : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      refine lt_of_le_of_ne (by positivity) fun h => hv0 (funext fun i => ?_)
      have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
      fin_cases i
      exacts [h0, h1]
    set s := √(v 0 ^ 2 + v 1 ^ 2) with hs'
    have hss : s ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt hs.le
    have hs0 : s ≠ 0 := (Real.sqrt_pos.2 hs).ne'
    refine ⟨v 0 / s, v 1 / s, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, ← hss, div_self (pow_ne_zero 2 hs0)]
    · field_simp
      rw [hss]
      linear_combination v 0 * e0 + v 1 * e1
  set φ : SeqSpace := (x : ℂ) • chargeBasis 0 + (y : ℂ) • chargeBasis 1 with hφ
  have hmem : φ ∈ (boxHamiltonian EC EJ ng).domain :=
    add_mem (Submodule.smul_mem _ _ (basis_mem_domain _ _ 0))
      (Submodule.smul_mem _ _ (basis_mem_domain _ _ 1))
  have hinner : ∀ f : SeqSpace, ⟪φ, f⟫_ℂ = x * f 0 + y * f 1 := fun f => by
    rw [hφ, inner_add_left, inner_smul_left, inner_smul_left, ← chargeBasis.repr_apply_apply,
      ← chargeBasis.repr_apply_apply, Complex.conj_ofReal, Complex.conj_ofReal]
    rfl
  have hcoeff : ∀ n : ℤ, φ n
      = (x : ℂ) * (if n = 0 then 1 else 0) + (y : ℂ) * (if n = 1 then 1 else 0) := fun n => by
    simp only [hφ, chargeBasis_apply, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
      Pi.smul_apply,       lp.single_apply, Pi.single_apply, smul_eq_mul]
  refine ⟨⟨φ, hmem⟩, ?_, ?_⟩
  · have h : (‖φ‖ : ℂ) ^ 2 = 1 := by
      have e := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) φ
      rw [hinner, hcoeff, hcoeff] at e
      norm_num at e
      rw [← e]
      exact_mod_cast (by rw [← h1]; ring : x * x + y * y = 1)
    have h' : ‖φ‖ ^ 2 = 1 := by exact_mod_cast h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg φ) two_ne_zero).1 h'
  · have e : ⟪φ, boxHamiltonian EC EJ ng ⟨φ, hmem⟩⟫_ℂ = (twoStateLower EC EJ ng : ℂ) := by
      rw [hinner, boxHamiltonian_apply, boxHamiltonian_apply, ← h2]
      simp only [hcoeff]
      norm_num [pairEnergy]
      ring
    rw [expectation, e, Complex.ofReal_re]

end PhysicsMath.CondensedMatter.JosephsonCircuits
