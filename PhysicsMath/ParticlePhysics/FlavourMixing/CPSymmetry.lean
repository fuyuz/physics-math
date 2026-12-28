module

public import PhysicsMath.ParticlePhysics.FlavourMixing.MassMatrices

/-!
# CP symmetry of the mass matrices

A CP transformation turns the mass term into its complex conjugate. Because the fields of the three
kinds of quarks of a generation can be mixed with those of other generations, CP is conserved by
the mass matrices `M_u`, `M_d` if there are unitary `W`, `W_u`, `W_d` with `Wᴴ M_u W_u = M_u*` and
`Wᴴ M_d W_d = M_d*`; the same `W` acts on `u_L` and `d_L`, which form doublets. This holds exactly
if the mixing matrix can be made real, provided that the masses of each kind are different.

## Physical assumptions
The form of the mass term and of the CP transformation, as above. Both are inputs that describe the
system.

## Main definitions
- `CPConserved Mu Md`

## Main results
- `cpConserved_of_canBeMadeReal`: a real mixing matrix gives CP symmetry
- `cpConserved_iff_canBeMadeReal`: the converse for different masses
- `cpConserved_fin_one`, `cpConserved_fin_two`: CP is conserved with one or two generations
- `det_commutator_eq_zero_of_cpConserved`: CP symmetry implies `det [H_u, H_d] = 0` for an odd
  number of generations, with `H = M Mᴴ`

## References
- J. Bernabéu, G. C. Branco, M. Gronau, *CP restrictions on quark mass matrices*,
  Phys. Lett. B 169, 243 (1986)
- M. Kobayashi, T. Maskawa, *CP-violation in the renormalizable theory of weak interaction*,
  Prog. Theor. Phys. 49, 652 (1973)
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.FlavourMixing

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M Mu Md U : Matrix ι ι ℂ}

/-- The mass matrices conserve CP: unitary changes of the fields turn them into their complex
conjugates, with the same change `W` of the left-handed up and down quarks. -/
def CPConserved (Mu Md : Matrix ι ι ℂ) : Prop :=
  ∃ W ∈ unitaryGroup ι ℂ, ∃ Wu ∈ unitaryGroup ι ℂ, ∃ Wd ∈ unitaryGroup ι ℂ,
    Wᴴ * Mu * Wu = Mu.map conj ∧ Wᴴ * Md * Wd = Md.map conj

theorem CPConserved.symm (h : CPConserved Mu Md) : CPConserved Md Mu := by
  obtain ⟨W, hW, Wu, hu, Wd, hd, eu, ed⟩ := h
  exact ⟨W, hW, Wd, hd, Wu, hu, ed, eu⟩

/-- The diagonalization with other phases of the states of definite mass. -/
noncomputable def MassDiagonalization.rephase (D : MassDiagonalization M) (φ : ι → ℝ) :
    MassDiagonalization M where
  left := D.left * diagonal fun i => exp (I * φ i)
  right := D.right * diagonal fun i => exp (I * φ i)
  left_mem := mul_mem D.left_mem (diagonal_exp_mem_unitaryGroup φ)
  right_mem := mul_mem D.right_mem (diagonal_exp_mem_unitaryGroup φ)
  mass := D.mass
  mass_nonneg := D.mass_nonneg
  eq := by
    have h : diagonal (fun i => exp (I * φ i)) * (diagonal fun i => exp (I * φ i))ᴴ = 1 := by
      rw [← star_eq_conjTranspose]
      exact mem_unitaryGroup_iff.1 (diagonal_exp_mem_unitaryGroup φ)
    have hc : diagonal (fun i => exp (I * φ i)) * diagonal (fun i => (D.mass i : ℂ))
        = diagonal (fun i => (D.mass i : ℂ)) * diagonal (fun i => exp (I * φ i)) := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal]
      exact congrArg diagonal (funext fun i => mul_comm _ _)
    refine D.eq.trans ?_
    rw [conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal fun i => exp (I * φ i)), hc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (diagonal fun i => exp (I * φ i)), h, Matrix.one_mul]

/-- Changing the phases of both kinds of quarks changes the phases in the mixing matrix. -/
theorem mixingMatrix_rephase (Du : MassDiagonalization Mu) (Dd : MassDiagonalization Md)
    (a b : ι → ℝ) :
    mixingMatrix (Du.rephase (-a)) (Dd.rephase (-b)) = rephase a b (mixingMatrix Du Dd) := by
  have h₁ : (diagonal fun i => exp (I * (-a) i))ᴴ = diagonal fun i => exp (I * a i) := by
    rw [diagonal_conjTranspose]
    refine congrArg diagonal (funext fun i => ?_)
    rw [Pi.star_apply, star_def, ← exp_conj, map_mul, conj_I, conj_ofReal, Pi.neg_apply,
      ofReal_neg, neg_mul_neg]
  have h₂ : (fun i => exp (I * (-b) i)) = fun i => exp (-(I * b i)) := funext fun i => by
    rw [Pi.neg_apply, ofReal_neg, mul_neg]
  rw [rephase_eq_mul, mixingMatrix, mixingMatrix]
  simp only [MassDiagonalization.rephase]
  rw [conjTranspose_mul, h₁, h₂]
  simp only [Matrix.mul_assoc]

omit [Fintype ι] [DecidableEq ι] in
private theorem conjTranspose_transpose_eq_map (X : Matrix ι ι ℂ) : Xᵀᴴ = X.map conj := by
  ext i j
  rfl

private theorem transpose_mem (hU : U ∈ unitaryGroup ι ℂ) : Uᵀ ∈ unitaryGroup ι ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_transpose_eq_map]
  have h := congrArg transpose (mem_unitaryGroup_iff'.1 hU)
  rw [transpose_mul, transpose_one] at h
  have e : (star U)ᵀ = U.map conj := by
    ext i j
    rfl
  rwa [e] at h

/-- The symmetry transformation that a diagonalization with a real mixing matrix gives: with
`W = X Xᵀ` and `W' = K Kᵀ` the mass matrix `X diag(m) Kᴴ` turns into its complex conjugate. -/
private theorem MassDiagonalization.conj_eq (D : MassDiagonalization M) :
    (D.left * D.leftᵀ)ᴴ * M * (D.right * D.rightᵀ) = M.map conj := by
  have hl : D.leftᴴ * D.left = 1 := mem_unitaryGroup_iff'.1 D.left_mem
  have hr : D.rightᴴ * D.right = 1 := mem_unitaryGroup_iff'.1 D.right_mem
  have hd : (diagonal fun i => (D.mass i : ℂ)).map conj = diagonal fun i => (D.mass i : ℂ) := by
    rw [diagonal_map (map_zero _)]
    exact congrArg diagonal (funext fun i => conj_ofReal _)
  have hc : M.map conj
      = D.left.map conj * diagonal (fun i => (D.mass i : ℂ)) * D.rightᵀ := by
    refine (congrArg (fun N => N.map conj) D.eq).trans ?_
    rw [Matrix.map_mul, Matrix.map_mul, hd]
    congr 1
    ext i j
    simp only [map_apply, conjTranspose_apply, transpose_apply, star_def, conj_conj]
  have h : M * D.right = D.left * diagonal (fun i => (D.mass i : ℂ)) := by
    refine (congrArg (· * D.right) D.eq).trans ?_
    rw [Matrix.mul_assoc, hr, Matrix.mul_one]
  rw [hc, conjTranspose_mul, conjTranspose_transpose_eq_map, Matrix.mul_assoc,
    ← Matrix.mul_assoc M, h]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc D.leftᴴ, hl, Matrix.one_mul]

/-- **A mixing matrix that can be made real gives CP symmetry.** -/
theorem cpConserved_of_canBeMadeReal (Du : MassDiagonalization Mu)
    (Dd : MassDiagonalization Md) (h : CanBeMadeReal (mixingMatrix Du Dd)) :
    CPConserved Mu Md := by
  obtain ⟨a, b, h⟩ := h
  rw [← mixingMatrix_rephase] at h
  set Du' := Du.rephase (-a)
  set Dd' := Dd.rephase (-b)
  set R := mixingMatrix Du' Dd' with hR
  have hRmem : R ∈ unitaryGroup ι ℂ := mixingMatrix_mem_unitaryGroup Du' Dd'
  have hRR : R * Rᵀ = 1 := by
    have e : star R = Rᵀ := by
      ext i j
      rw [star_apply, transpose_apply]
      exact congrFun (congrFun h j) i
    rw [← e]
    exact mem_unitaryGroup_iff.1 hRmem
  have hX : Dd'.left = Du'.left * R := by
    rw [hR, mixingMatrix, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff.1 Du'.left_mem, Matrix.one_mul]
  have hW : Dd'.left * Dd'.leftᵀ = Du'.left * Du'.leftᵀ := by
    rw [hX, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R, hRR, Matrix.one_mul]
  refine ⟨_, mul_mem Du'.left_mem (transpose_mem Du'.left_mem),
    _, mul_mem Du'.right_mem (transpose_mem Du'.right_mem),
    _, mul_mem Dd'.right_mem (transpose_mem Dd'.right_mem), Du'.conj_eq, ?_⟩
  rw [← hW]
  exact Dd'.conj_eq

/-- `H = M Mᴴ` turns into its complex conjugate under a symmetry transformation. -/
private theorem conj_mul_conjTranspose {W W' : Matrix ι ι ℂ} (hW' : W' ∈ unitaryGroup ι ℂ)
    (h : Wᴴ * M * W' = M.map conj) : Wᴴ * (M * Mᴴ) * W = (M * Mᴴ).map conj := by
  have h₁ : W' * W'ᴴ = 1 := mem_unitaryGroup_iff.1 hW'
  have hm : (M.map conj)ᴴ = Mᴴ.map conj := by
    ext i j
    rfl
  rw [Matrix.map_mul, ← hm, ← h]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W', h₁, Matrix.one_mul]

/-- With CP symmetry and different masses, the states of definite mass of one kind change by
phases only under the symmetry transformation. -/
private theorem exists_conj_left_eq (D : MassDiagonalization M)
    (hinj : Function.Injective D.mass) {W W' : Matrix ι ι ℂ} (hW : W ∈ unitaryGroup ι ℂ)
    (hW' : W' ∈ unitaryGroup ι ℂ) (h : Wᴴ * M * W' = M.map conj) :
    ∃ φ : ι → ℝ, Wᴴ * D.left = D.left.map conj * diagonal (fun i => exp (I * φ i)) := by
  have hX : D.left.map conj ∈ unitaryGroup ι ℂ := by
    rw [← conjTranspose_transpose_eq_map, ← star_eq_conjTranspose]
    exact Unitary.star_mem (transpose_mem D.left_mem)
  have hWX : Wᴴ * D.left ∈ unitaryGroup ι ℂ := by
    rw [← star_eq_conjTranspose]
    exact mul_mem (Unitary.star_mem hW) D.left_mem
  refine exists_eq_mul_diagonal_exp (x := fun i => ((D.mass i ^ 2 : ℝ) : ℂ)) hX hWX
    (fun i j e => hinj ?_) ?_
  · exact (pow_left_inj₀ (D.mass_nonneg i) (D.mass_nonneg j) two_ne_zero).1 (ofReal_injective e)
  have hd : (diagonal fun i => ((D.mass i ^ 2 : ℝ) : ℂ)).map conj
      = diagonal fun i => ((D.mass i ^ 2 : ℝ) : ℂ) := by
    rw [diagonal_map (map_zero _)]
    exact congrArg diagonal (funext fun i => conj_ofReal _)
  have e := conj_mul_conjTranspose hW' h
  rw [D.mul_conjTranspose, Matrix.map_mul, Matrix.map_mul, hd] at e
  have hh : D.leftᴴ.map conj = (D.left.map conj)ᴴ := by
    ext i j
    rfl
  rw [hh] at e
  rw [← e, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- **With different masses CP symmetry requires a real mixing matrix.** -/
theorem canBeMadeReal_of_cpConserved (Du : MassDiagonalization Mu)
    (Dd : MassDiagonalization Md) (hu : Function.Injective Du.mass)
    (hd : Function.Injective Dd.mass) (h : CPConserved Mu Md) :
    CanBeMadeReal (mixingMatrix Du Dd) := by
  obtain ⟨W, hW, Wu, hWu, Wd, hWd, eu, ed⟩ := h
  obtain ⟨φ, hφ⟩ := exists_conj_left_eq Du hu hW hWu eu
  obtain ⟨ψ, hψ⟩ := exists_conj_left_eq Dd hd hW hWd ed
  refine canBeMadeReal_of_antiMixing_eq_rephase (a := φ) (b := ψ) ?_
  -- `V* = (X_u*)ᴴ X_d*` with `X* = Wᴴ X Φᴴ`.
  have hΦ : ∀ χ : ι → ℝ,
      (diagonal fun i => exp (I * χ i)) * (diagonal fun i => exp (I * χ i))ᴴ = 1 := fun χ => by
    rw [← star_eq_conjTranspose]
    exact mem_unitaryGroup_iff.1 (diagonal_exp_mem_unitaryGroup χ)
  have inv : ∀ (X : Matrix ι ι ℂ) (χ : ι → ℝ),
      Wᴴ * X = X.map conj * diagonal (fun i => exp (I * χ i)) →
      X.map conj = Wᴴ * X * (diagonal fun i => exp (I * χ i))ᴴ := fun X χ e => by
    rw [e, Matrix.mul_assoc, hΦ, Matrix.mul_one]
  have hV : antiMixing (mixingMatrix Du Dd) = (Du.left.map conj)ᴴ * Dd.left.map conj := by
    have e : Du.leftᴴ.map conj = (Du.left.map conj)ᴴ := by
      ext i j
      rfl
    rw [antiMixing, mixingMatrix, Matrix.map_mul, e]
  have hWW : W * Wᴴ = 1 := mem_unitaryGroup_iff.1 hW
  have hΨ : (diagonal fun i => exp (I * ψ i))ᴴ = diagonal fun i => exp (-(I * ψ i)) := by
    rw [diagonal_conjTranspose]
    refine congrArg diagonal (funext fun i => ?_)
    rw [Pi.star_apply, star_def, ← exp_conj, map_mul, conj_I, conj_ofReal, neg_mul]
  rw [hV, inv _ _ hφ, inv _ _ hψ, rephase_eq_mul, mixingMatrix, ← hΨ]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc W, hWW, Matrix.one_mul]

/-- **CP symmetry and the mixing matrix**: for different masses of each kind, CP is conserved
exactly if the mixing matrix can be made real. -/
theorem cpConserved_iff_canBeMadeReal (Du : MassDiagonalization Mu)
    (Dd : MassDiagonalization Md) (hu : Function.Injective Du.mass)
    (hd : Function.Injective Dd.mass) :
    CPConserved Mu Md ↔ CanBeMadeReal (mixingMatrix Du Dd) :=
  ⟨canBeMadeReal_of_cpConserved Du Dd hu hd, cpConserved_of_canBeMadeReal Du Dd⟩

/-- **One generation conserves CP.** -/
theorem cpConserved_fin_one (Mu Md : Matrix (Fin 1) (Fin 1) ℂ) : CPConserved Mu Md := by
  obtain ⟨Du⟩ := nonempty_massDiagonalization Mu
  obtain ⟨Dd⟩ := nonempty_massDiagonalization Md
  refine cpConserved_of_canBeMadeReal Du Dd ?_
  set V := mixingMatrix Du Dd
  refine canBeMadeReal_of_antiMixing_eq_rephase (a := fun _ => -(2 * arg (V 0 0))) (b := 0) ?_
  ext i j
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0, antiMixing_apply]
  simp only [rephase, of_apply, Pi.zero_apply, ofReal_zero, mul_zero, neg_zero, exp_zero,
    mul_one]
  have e := (norm_mul_exp_arg_mul_I (V 0 0)).symm
  have hc : conj (V 0 0) = ‖V 0 0‖ * exp (-(arg (V 0 0) * I)) := by
    conv_lhs => rw [e]
    rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have h2 : exp (I * ((-(2 * arg (V 0 0)) : ℝ) : ℂ)) * exp (arg (V 0 0) * I)
      = exp (-(arg (V 0 0) * I)) := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  rw [hc, ← h2]
  linear_combination (-exp (I * ((-(2 * arg (V 0 0)) : ℝ) : ℂ))) * e

/-- **Two generations conserve CP.** -/
theorem cpConserved_fin_two (Mu Md : Matrix (Fin 2) (Fin 2) ℂ) : CPConserved Mu Md := by
  obtain ⟨Du⟩ := nonempty_massDiagonalization Mu
  obtain ⟨Dd⟩ := nonempty_massDiagonalization Md
  refine cpConserved_of_canBeMadeReal Du Dd ?_
  obtain ⟨a, b, θ, h⟩ := exists_rephase_eq_rotation (mixingMatrix_mem_unitaryGroup Du Dd)
  refine ⟨a, b, ?_⟩
  rw [h]
  ext i j
  rw [antiMixing_apply]
  fin_cases i <;> fin_cases j <;> simp [rotation, -ofReal_cos, -ofReal_sin]

/-- The commutator of two Hermitian matrices is antihermitian, so that its determinant is
imaginary in odd dimensions; CP symmetry makes it real. -/
theorem det_commutator_eq_zero_of_cpConserved (hodd : Odd (Fintype.card ι))
    (h : CPConserved Mu Md) :
    (Mu * Muᴴ * (Md * Mdᴴ) - Md * Mdᴴ * (Mu * Muᴴ)).det = 0 := by
  obtain ⟨W, hW, Wu, hWu, Wd, hWd, eu, ed⟩ := h
  have hu := conj_mul_conjTranspose hWu eu
  have hd := conj_mul_conjTranspose hWd ed
  obtain ⟨A, hA⟩ : ∃ A, A = Mu * Muᴴ := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Md * Mdᴴ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = A * B - B * A := ⟨_, rfl⟩
  rw [← hA] at hu
  rw [← hB] at hd
  rw [← hA, ← hB, ← hC]
  have hWW : W * Wᴴ = 1 := mem_unitaryGroup_iff.1 hW
  have hWW' : Wᴴ * W = 1 := mem_unitaryGroup_iff'.1 hW
  have hmul : ∀ X Y : Matrix ι ι ℂ, Wᴴ * (X * Y) * W = (Wᴴ * X * W) * (Wᴴ * Y * W) := by
    intro X Y
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hWW, Matrix.one_mul]
  have hCW : Wᴴ * C * W = C.map conj := by
    rw [hC, Matrix.mul_sub, Matrix.sub_mul, hmul, hmul, hu, hd, ← Matrix.map_mul,
      ← Matrix.map_mul]
    exact (Matrix.map_sub (starRingEnd ℂ) (map_sub _) _ _).symm
  have hreal : conj C.det = C.det := by
    have e := congrArg det hCW
    rw [det_mul_right_comm, hWW', Matrix.one_mul] at e
    exact ((starRingEnd ℂ).map_det C).trans e.symm
  have hanti : Cᴴ = -C := by
    have hAh : Aᴴ = A := by rw [hA, conjTranspose_mul, conjTranspose_conjTranspose]
    have hBh : Bᴴ = B := by rw [hB, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [hC, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hAh, hBh, neg_sub]
  have himag : conj C.det = -C.det := by
    have e := det_conjTranspose C
    rw [hanti, det_neg, hodd.neg_one_pow, neg_one_mul, star_def] at e
    exact e.symm
  exact CharZero.eq_neg_self_iff.1 (hreal.symm.trans himag)

end PhysicsMath.ParticlePhysics.FlavourMixing
