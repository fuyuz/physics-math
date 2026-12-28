module

public import PhysicsMath.Mathematics.SingularValueDecomposition
public import PhysicsMath.ParticlePhysics.FlavourMixing.Rephasing

/-!
# Mixing from the mass matrices of the quarks

The quarks of `n` generations have the mass term `ū_L M_u u_R + d̄_L M_d d_R` (plus its conjugate)
with arbitrary complex matrices `M_u`, `M_d`, the Yukawa matrices times `v/√2`. Unitary changes of
the fields `u_L, u_R, d_L, d_R` make both matrices diagonal with entries `≥ 0`, the masses. The
neutral currents `ū_L u_L`, `d̄_L d_L`, summed over the generations, keep their form, while the
charged current `ū_L d_L` acquires the matrix `V = U_uᴴ U_d` of Cabibbo, Kobayashi and Maskawa.

## Physical assumptions
The form of the mass term and of the currents, with the mass matrices, are inputs that describe the
system. The fields are represented by their components in the space of generations; the Dirac
matrices act on other indices and do not enter.

## Main definitions
- `MassDiagonalization M`: unitary matrices and masses `≥ 0` with `M = U diag(m) Wᴴ`
- `massTerm`, `mixingMatrix`, `gimSum`

## Main results
- `nonempty_massDiagonalization`: every mass matrix can be diagonalized
- `massTerm_diagonalize`, `neutralCurrent_invariant`, `chargedCurrent_eq`
- `exists_mixingMatrix_eq`: every unitary matrix occurs as a mixing matrix
- `exists_mixingMatrix_eq_rephase`: for different masses `V` is determined up to phases
- `exists_mixingMatrix_eq_one_up`, `…_down`: no mixing if the masses of one kind are equal
- `gimSum_add_const`, `gimSum_eq_zero_of_const`, `norm_gimSum_le`: the mechanism of Glashow,
  Iliopoulos and Maiani

## Not covered
The origin of the mass matrices; loop integrals, of which only the sum over the intermediate
quarks is treated.

## References
- M. Kobayashi, T. Maskawa, *CP-violation in the renormalizable theory of weak interaction*,
  Prog. Theor. Phys. 49, 652 (1973)
- S. L. Glashow, J. Iliopoulos, L. Maiani, *Weak interactions with lepton-hadron symmetry*,
  Phys. Rev. D 2, 1285 (1970)
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.FlavourMixing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M Mu Md V : Matrix ι ι ℂ}

/-- A diagonalization of the mass matrix `M = U diag(m) Wᴴ`: the fields of definite mass are
`q_L' = Uᴴ q_L` and `q_R' = Wᴴ q_R`. -/
structure MassDiagonalization (M : Matrix ι ι ℂ) where
  /-- The change `U` of the left-handed fields. -/
  left : Matrix ι ι ℂ
  /-- The change `W` of the right-handed fields. -/
  right : Matrix ι ι ℂ
  left_mem : left ∈ unitaryGroup ι ℂ
  right_mem : right ∈ unitaryGroup ι ℂ
  /-- The masses of the quarks. -/
  mass : ι → ℝ
  mass_nonneg : ∀ i, 0 ≤ mass i
  eq : M = left * diagonal (fun i => (mass i : ℂ)) * rightᴴ

/-- **Every mass matrix can be diagonalized** by unitary changes of the fields. -/
theorem nonempty_massDiagonalization (M : Matrix ι ι ℂ) : Nonempty (MassDiagonalization M) := by
  obtain ⟨U, W, d, hU, hW, hd, h⟩ := exists_unitary_diagonal_unitary M
  exact ⟨⟨U, W, hU, hW, d, hd, h⟩⟩

/-! ### The mass term and the currents -/

/-- The mass term `q̄_L M q_R`, as a function of the components in the space of generations. -/
noncomputable def massTerm (M : Matrix ι ι ℂ) (qL qR : ι → ℂ) : ℂ := star qL ⬝ᵥ (M *ᵥ qR)

omit [DecidableEq ι] in
/-- A current `q̄ q'` after changes of the fields `q = U a`, `q' = W b`. -/
theorem current_change (U W : Matrix ι ι ℂ) (a b : ι → ℂ) :
    star (U *ᵥ a) ⬝ᵥ (W *ᵥ b) = star a ⬝ᵥ ((Uᴴ * W) *ᵥ b) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]

/-- **The mass term becomes diagonal**, with the masses as coefficients. -/
theorem massTerm_diagonalize (D : MassDiagonalization M) (a b : ι → ℂ) :
    massTerm M (D.left *ᵥ a) (D.right *ᵥ b) = ∑ i, (D.mass i : ℂ) * (conj (a i) * b i) := by
  have hl : D.leftᴴ * D.left = 1 := mem_unitaryGroup_iff'.1 D.left_mem
  have hr : D.rightᴴ * D.right = 1 := mem_unitaryGroup_iff'.1 D.right_mem
  have h : D.leftᴴ * (M * D.right) = diagonal (fun i => (D.mass i : ℂ)) := by
    refine (congrArg (fun N => D.leftᴴ * (N * D.right)) D.eq).trans ?_
    simp only [Matrix.mul_assoc, hr, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hl, Matrix.one_mul]
  rw [massTerm, mulVec_mulVec, current_change, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec_diagonal, Pi.star_apply, star_def]
  ring

/-- **The neutral currents keep their form**: no change of flavour. -/
theorem neutralCurrent_invariant {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (a b : ι → ℂ) :
    star (U *ᵥ a) ⬝ᵥ (U *ᵥ b) = star a ⬝ᵥ b := by
  have h : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  rw [current_change, h, one_mulVec]

/-- The mixing matrix `V = U_uᴴ U_d` of Cabibbo, Kobayashi and Maskawa. -/
noncomputable def mixingMatrix (Du : MassDiagonalization Mu) (Dd : MassDiagonalization Md) :
    Matrix ι ι ℂ :=
  Du.leftᴴ * Dd.left

/-- **The charged current** `ū_L d_L` acquires the mixing matrix. -/
theorem chargedCurrent_eq (Du : MassDiagonalization Mu) (Dd : MassDiagonalization Md)
    (a b : ι → ℂ) :
    star (Du.left *ᵥ a) ⬝ᵥ (Dd.left *ᵥ b) = star a ⬝ᵥ (mixingMatrix Du Dd *ᵥ b) :=
  current_change _ _ _ _

theorem mixingMatrix_mem_unitaryGroup (Du : MassDiagonalization Mu)
    (Dd : MassDiagonalization Md) : mixingMatrix Du Dd ∈ unitaryGroup ι ℂ := by
  rw [mixingMatrix, ← star_eq_conjTranspose]
  exact mul_mem (Unitary.star_mem Du.left_mem) Dd.left_mem

/-- **Every unitary matrix occurs** as a mixing matrix, with any masses. -/
theorem exists_mixingMatrix_eq (hV : V ∈ unitaryGroup ι ℂ) {mu md : ι → ℝ}
    (hu : ∀ i, 0 ≤ mu i) (hd : ∀ i, 0 ≤ md i) :
    ∃ (Du : MassDiagonalization (diagonal fun i => (mu i : ℂ)))
      (Dd : MassDiagonalization (V * diagonal fun i => (md i : ℂ))),
      Du.mass = mu ∧ Dd.mass = md ∧ mixingMatrix Du Dd = V := by
  refine ⟨⟨1, 1, one_mem _, one_mem _, mu, hu, ?_⟩, ⟨V, 1, hV, one_mem _, md, hd, ?_⟩,
    rfl, rfl, ?_⟩
  · rw [conjTranspose_one, Matrix.mul_one, Matrix.one_mul]
  · rw [conjTranspose_one, Matrix.mul_one]
  · simp only [mixingMatrix, conjTranspose_one, Matrix.one_mul]

/-! ### What is determined by the mass matrices -/

/-- `M Mᴴ = U diag(m²) Uᴴ`. -/
theorem MassDiagonalization.mul_conjTranspose (D : MassDiagonalization M) :
    M * Mᴴ = D.left * diagonal (fun i => ((D.mass i ^ 2 : ℝ) : ℂ)) * D.leftᴴ := by
  have hr : D.rightᴴ * D.right = 1 := mem_unitaryGroup_iff'.1 D.right_mem
  have hd : (diagonal fun i => (D.mass i : ℂ))ᴴ = diagonal fun i => (D.mass i : ℂ) := by
    rw [diagonal_conjTranspose]
    exact congrArg diagonal (funext fun i => conj_ofReal _)
  have hsq : (diagonal fun i => (D.mass i : ℂ)) * (diagonal fun i => (D.mass i : ℂ))
      = diagonal fun i => ((D.mass i ^ 2 : ℝ) : ℂ) := by
    rw [diagonal_mul_diagonal]
    refine congrArg diagonal (funext fun i => ?_)
    push_cast
    ring
  refine (congrArg (fun N => N * Nᴴ) D.eq).trans ?_
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hd, ← hsq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.rightᴴ, hr, Matrix.one_mul]

/-- **The masses are determined by the mass matrix**, up to their order. -/
theorem MassDiagonalization.map_mass_eq (D D' : MassDiagonalization M) :
    Finset.univ.val.map D.mass = Finset.univ.val.map D'.mass := by
  have h := map_univ_eq_of_conj_diagonal_eq D.left_mem D'.left_mem
    (D.mul_conjTranspose.symm.trans D'.mul_conjTranspose)
  have key : ∀ m : ι → ℝ, (∀ i, 0 ≤ m i) → Finset.univ.val.map m
      = (Finset.univ.val.map fun i => ((m i ^ 2 : ℝ) : ℂ)).map fun z => √z.re := by
    intro m hm
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    rw [Function.comp_apply, ofReal_re, Real.sqrt_sq (hm i)]
  rw [key _ D.mass_nonneg, key _ D'.mass_nonneg, h]

/-- **Different masses**: two diagonalizations with the masses in the same order differ by
phases of the left-handed fields. -/
theorem MassDiagonalization.exists_left_eq (D D' : MassDiagonalization M)
    (hm : D'.mass = D.mass) (hinj : Function.Injective D.mass) :
    ∃ φ : ι → ℝ, D'.left = D.left * diagonal (fun i => exp (I * φ i)) := by
  refine exists_eq_mul_diagonal_exp (x := fun i => ((D.mass i ^ 2 : ℝ) : ℂ)) D.left_mem
    D'.left_mem (fun i j h => hinj ?_) ?_
  · exact (pow_left_inj₀ (D.mass_nonneg i) (D.mass_nonneg j) two_ne_zero).1 (ofReal_injective h)
  · refine D.mul_conjTranspose.symm.trans (D'.mul_conjTranspose.trans ?_)
    rw [hm]

/-- **The mixing matrix is determined up to the phases of the states** if the masses of each
kind are different. -/
theorem exists_mixingMatrix_eq_rephase (Du Du' : MassDiagonalization Mu)
    (Dd Dd' : MassDiagonalization Md) (hu : Du'.mass = Du.mass) (hd : Dd'.mass = Dd.mass)
    (hiu : Function.Injective Du.mass) (hid : Function.Injective Dd.mass) :
    ∃ a b : ι → ℝ, mixingMatrix Du' Dd' = rephase a b (mixingMatrix Du Dd) := by
  obtain ⟨φ, hφ⟩ := Du.exists_left_eq Du' hu hiu
  obtain ⟨ψ, hψ⟩ := Dd.exists_left_eq Dd' hd hid
  refine ⟨-φ, -ψ, ?_⟩
  have h₁ : (diagonal fun i => exp (I * φ i))ᴴ = diagonal fun i => exp (I * (-φ) i) := by
    rw [diagonal_conjTranspose]
    refine congrArg diagonal (funext fun i => ?_)
    rw [Pi.star_apply, star_def, ← exp_conj, map_mul, conj_I, conj_ofReal, Pi.neg_apply,
      ofReal_neg, neg_mul, mul_neg]
  have h₂ : (fun i => exp (-(I * (-ψ) i))) = fun i => exp (I * ψ i) := funext fun i => by
    rw [Pi.neg_apply, ofReal_neg, mul_neg, neg_neg]
  rw [rephase_eq_mul, h₂, mixingMatrix, mixingMatrix, hφ, hψ, conjTranspose_mul, h₁]
  simp only [Matrix.mul_assoc]

/-- If all masses are equal, any unitary matrix can be taken for the left-handed fields. -/
theorem MassDiagonalization.exists_of_mass_const (D : MassDiagonalization M) {c : ℝ}
    (hc : ∀ i, D.mass i = c) {X : Matrix ι ι ℂ} (hX : X ∈ unitaryGroup ι ℂ) :
    ∃ D' : MassDiagonalization M, D'.mass = D.mass ∧ D'.left = X := by
  have hXX : X * Xᴴ = 1 := mem_unitaryGroup_iff.1 hX
  have hd : (diagonal fun i => (D.mass i : ℂ)) = (c : ℂ) • (1 : Matrix ι ι ℂ) := by
    rw [smul_one_eq_diagonal]
    exact congrArg diagonal (funext fun i => by rw [hc])
  have hR : D.right * D.leftᴴ * X ∈ unitaryGroup ι ℂ := by
    rw [← star_eq_conjTranspose]
    exact mul_mem (mul_mem D.right_mem (Unitary.star_mem D.left_mem)) hX
  refine ⟨⟨X, D.right * D.leftᴴ * X, hX, hR, D.mass, D.mass_nonneg, ?_⟩, rfl, rfl⟩
  refine D.eq.trans ?_
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, hd, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one]
  rw [← Matrix.mul_assoc, hXX, Matrix.one_mul]

/-- **No mixing** if the up quarks all have the same mass. -/
theorem exists_mixingMatrix_eq_one_up (Du : MassDiagonalization Mu)
    (Dd : MassDiagonalization Md) {c : ℝ} (hc : ∀ i, Du.mass i = c) :
    ∃ Du' : MassDiagonalization Mu, Du'.mass = Du.mass ∧ mixingMatrix Du' Dd = 1 := by
  obtain ⟨D, hm, hl⟩ := Du.exists_of_mass_const hc Dd.left_mem
  refine ⟨D, hm, ?_⟩
  rw [mixingMatrix, hl]
  exact mem_unitaryGroup_iff'.1 Dd.left_mem

/-- **No mixing** if the down quarks all have the same mass. -/
theorem exists_mixingMatrix_eq_one_down (Du : MassDiagonalization Mu)
    (Dd : MassDiagonalization Md) {c : ℝ} (hc : ∀ i, Dd.mass i = c) :
    ∃ Dd' : MassDiagonalization Md, Dd'.mass = Dd.mass ∧ mixingMatrix Du Dd' = 1 := by
  obtain ⟨D, hm, hl⟩ := Dd.exists_of_mass_const hc Du.left_mem
  refine ⟨D, hm, ?_⟩
  rw [mixingMatrix, hl]
  exact mem_unitaryGroup_iff'.1 Du.left_mem

/-! ### The mechanism of Glashow, Iliopoulos and Maiani -/

/-- The sum `∑_i V*_is V_id g_i` over the intermediate up quarks `i` of a transition between the
down quarks `d` and `s`. -/
noncomputable def gimSum (V : Matrix ι ι ℂ) (g : ι → ℂ) (s d : ι) : ℂ :=
  ∑ i, conj (V i s) * V i d * g i

/-- A part of `g` that is the same for all quarks does not contribute to a change of flavour. -/
theorem gimSum_add_const (hV : V ∈ unitaryGroup ι ℂ) {s d : ι} (hsd : s ≠ d) (g : ι → ℂ)
    (c : ℂ) : gimSum V (fun i => g i + c) s d = gimSum V g s d := by
  simp only [gimSum, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_col_conj_mul hV s d, ite_eq_right hsd, zero_mul, add_zero]

/-- **No flavour change by neutral processes for equal masses**. -/
theorem gimSum_eq_zero_of_const (hV : V ∈ unitaryGroup ι ℂ) {s d : ι} (hsd : s ≠ d) (c : ℂ) :
    gimSum V (fun _ => c) s d = 0 := by
  have h := gimSum_add_const hV hsd 0 c
  simpa only [gimSum, Pi.zero_apply, zero_add, mul_zero, Finset.sum_const_zero] using h

/-- **The suppression**: the sum is at most as large as the differences of `g` between the
quarks. -/
theorem norm_gimSum_le (hV : V ∈ unitaryGroup ι ℂ) {s d : ι} (hsd : s ≠ d) {g : ι → ℂ} {c : ℂ}
    {B : ℝ} (hg : ∀ i, ‖g i - c‖ ≤ B) : ‖gimSum V g s d‖ ≤ B := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg s)
  have hcol : ∀ j, ∑ i, ‖V i j‖ ^ 2 = 1 := by
    intro j
    have h := sum_col_conj_mul hV j j
    simp only [← normSq_eq_conj_mul_self, ← ofReal_sum, ite_true, ofReal_eq_one,
      normSq_eq_norm_sq] at h
    exact h
  have hsum : ∑ i, ‖V i s‖ * ‖V i d‖ ≤ 1 := by
    have h : ∑ i, 2 * (‖V i s‖ * ‖V i d‖) ≤ ∑ i, (‖V i s‖ ^ 2 + ‖V i d‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => by
        rw [← mul_assoc]
        exact two_mul_le_add_sq _ _
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hcol, hcol] at h
    linarith
  have hshift : gimSum V g s d = gimSum V (fun i => g i - c) s d := by
    conv_lhs => rw [show g = fun i => (g i - c) + c from funext fun i => (sub_add_cancel _ _).symm]
    exact gimSum_add_const hV hsd _ c
  rw [hshift]
  calc ‖gimSum V (fun i => g i - c) s d‖
      ≤ ∑ i, ‖V i s‖ * ‖V i d‖ * B := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left (hg i) (by positivity)
    _ = (∑ i, ‖V i s‖ * ‖V i d‖) * B := (Finset.sum_mul _ _ _).symm
    _ ≤ B := mul_le_of_le_one_left hB hsum

end PhysicsMath.ParticlePhysics.FlavourMixing
