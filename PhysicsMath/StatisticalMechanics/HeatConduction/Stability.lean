module

public import PhysicsMath.Mathematics.LyapunovMatrixEquation
public import PhysicsMath.Mathematics.RouthHurwitzCubic
public import PhysicsMath.StatisticalMechanics.HeatConduction.Equilibrium

/-!
# Stability of the equations of the second moments

If the first particle is in contact with a bath, all eigenvalues of the matrix `A` of the equations
of the second moments have negative real part. Hence `A C + C Aᵀ + D = 0` with `D ≥ 0` implies
`C ≥ 0`.

## Physical assumptions
As in `Basic.lean`.

## Main results
- `Chain.eigenvalue_re_neg`, `Chain.posSemidef_of_momentMatrix`

## References
- Z. Rieder, J. L. Lebowitz, E. Lieb, *Properties of a harmonic crystal in a stationary
  nonequilibrium state*, J. Math. Phys. **8**, 1073 (1967)
-/

@[expose] public section

open Matrix Finset PhysicsMath.Mathematics
open scoped ComplexOrder

namespace PhysicsMath.StatisticalMechanics.HeatConduction

variable {N : ℕ}

private theorem springMatrix_map_ofReal (k : ℝ) :
    (springMatrix N k).map Complex.ofRealHom = springMatrix N (k : ℂ) := by
  ext i j
  simp only [springMatrix, map_apply, of_apply, map_sub, apply_ite Complex.ofRealHom, map_mul,
    map_ofNat, map_zero, Complex.ofRealHom_eq_coe]

private theorem Chain.momentMatrix_transpose_map_ofReal (S : Chain N) :
    S.momentMatrixᵀ.map Complex.ofRealHom
      = fromBlocks 0 (-springMatrix N (S.stiffness : ℂ)) 1
        (-diagonal fun i => ((S.friction i + 2 * S.rate : ℝ) : ℂ)) := by
  rw [momentMatrix, fromBlocks_transpose, fromBlocks_map]
  congr 1
  · rw [transpose_neg, springMatrix_transpose, ← springMatrix_map_ofReal]
    ext i j
    simp
  · ext i j
    rcases eq_or_ne i j with rfl | h <;> simp [*]
  · ext i j
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h]

/-- The quadratic form of the springs of a complex displacement is that of its real part plus that
of its imaginary part. -/
private theorem star_dotProduct_springMatrix_mulVec (k : ℝ) (w : Fin N → ℂ) :
    star w ⬝ᵥ (springMatrix N (k : ℂ) *ᵥ w)
      = (((fun i => (w i).re) ⬝ᵥ (springMatrix N k *ᵥ fun i => (w i).re)
        + (fun i => (w i).im) ⬝ᵥ (springMatrix N k *ᵥ fun i => (w i).im) : ℝ) : ℂ) := by
  set x : Fin N → ℝ := fun i => (w i).re with hx
  set y : Fin N → ℝ := fun i => (w i).im with hy
  have hwxy : ∀ i, w i = (x i : ℂ) + (y i : ℂ) * Complex.I := fun i => (Complex.re_add_im _).symm
  have hw' : w = (fun i => (x i : ℂ)) + Complex.I • fun i => (y i : ℂ) :=
    funext fun i => by simp [hwxy i, mul_comm]
  have hw'' : star w = (fun i => (x i : ℂ)) - Complex.I • fun i => (y i : ℂ) := by
    funext i
    simp [hwxy i, sub_eq_add_neg, mul_comm]
  have hr : ∀ p q : Fin N → ℝ, (fun i => (p i : ℂ)) ⬝ᵥ
      (springMatrix N (k : ℂ) *ᵥ fun i => (q i : ℂ))
        = ((p ⬝ᵥ (springMatrix N k *ᵥ q) : ℝ) : ℂ) := by
    intro p q
    rw [← springMatrix_map_ofReal]
    simp only [dotProduct, mulVec, map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum,
      Complex.ofReal_mul]
  have hsym : x ⬝ᵥ (springMatrix N k *ᵥ y) = y ⬝ᵥ (springMatrix N k *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, springMatrix_transpose, dotProduct_comm]
  rw [hw'', hw', mulVec_add, mulVec_smul]
  simp only [sub_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, hr, smul_eq_mul,
    hsym, Complex.ofReal_add]
  linear_combination (-((y ⬝ᵥ (springMatrix N k *ᵥ y) : ℝ) : ℂ)) * Complex.I_sq

/-- An eigenvector of `Aᵀ` without displacement of the first particle vanishes. -/
private theorem eq_zero_of_eigenvector_of_wall_one {k : ℂ} (hk : k ≠ 0) (c u w : Fin N → ℂ)
    (μ : ℂ) (e1 : -(springMatrix N k *ᵥ w) = μ • u) (e2 : u - c * w = μ • w)
    (h : wall w 1 = 0) : w = 0 := by
  have := eq_zero_of_forall_wall_one_eq_zero hk c
    (Set.range fun t : ℂ => (t • u, t • w)) (by
      rintro _ ⟨t, rfl⟩
      refine ⟨t * μ, Prod.ext ?_ ?_⟩
      · change (t * μ) • u = -(springMatrix N k *ᵥ (t • w))
        rw [mulVec_smul, ← smul_neg, e1, mul_smul]
      · change (t * μ) • w = t • u - c * (t • w)
        rw [mul_smul_comm, ← smul_sub, e2, mul_smul])
    (by
      rintro _ ⟨t, rfl⟩
      have h2 : wall (t • w) 1 = t * wall w 1 := by
        unfold wall
        split_ifs <;> simp
      rw [h2, h, mul_zero]) (u, w) ⟨1, by simp⟩
  exact (Prod.ext_iff.1 this).2

namespace Chain

variable (S : Chain N)

/-- The matrix `Aᵀ` applied to a state: `(u, w) ↦ (-K w, u - (γ + 2λ) w)`. -/
theorem momentMatrix_transpose_mulVec (u w : Fin N → ℝ) :
    S.momentMatrixᵀ *ᵥ Sum.elim u w = Sum.elim (-(springMatrix N S.stiffness *ᵥ w))
      (u - (fun i => S.friction i + 2 * S.rate) * w) := by
  rw [momentMatrix, fromBlocks_transpose, fromBlocks_mulVec]
  congr 1
  · simp [transpose_neg, springMatrix_transpose, neg_mulVec]
  · funext i
    simp [diagonal_transpose, mulVec_diagonal]
    ring

/-- **Stability**: if the first particle is in contact with a bath, every eigenvalue of `Aᵀ` has
negative real part. -/
theorem eigenvalue_re_neg (h1 : S.HasFirstBath) (μ : ℂ) (v : Fin N ⊕ Fin N → ℂ) (hv : v ≠ 0)
    (he : S.momentMatrixᵀ.map Complex.ofRealHom *ᵥ v = μ • v) : μ.re < 0 := by
  set k : ℂ := (S.stiffness : ℂ) with hk
  rw [S.momentMatrix_transpose_map_ofReal] at he
  set c : Fin N → ℂ := fun i => ((S.friction i + 2 * S.rate : ℝ) : ℂ) with hc
  set u := v ∘ Sum.inl with hu
  set w := v ∘ Sum.inr with hw
  rw [fromBlocks_mulVec, ← hu, ← hw] at he
  have e1 : -(springMatrix N k *ᵥ w) = μ • u := by
    funext i
    simpa [neg_mulVec, hu] using congrFun he (.inl i)
  have e2 : u - c * w = μ • w := by
    funext i
    simpa [neg_mulVec, mulVec_diagonal, sub_eq_add_neg, hw] using congrFun he (.inr i)
  have eu : ∀ i, u i = (μ + c i) * w i := by
    intro i
    have := congrFun e2 i
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
  have hw0 : w ≠ 0 := by
    intro h0
    refine hv ?_
    have hu0 : u = 0 := funext fun i => by simp [eu, h0]
    rw [← Sum.elim_comp_inl_inr v, ← hu, ← hw, h0, hu0, Sum.elim_zero_zero]
  -- the energy identity `μ² a + μ g + κ = 0`
  set x : Fin N → ℝ := fun i => (w i).re with hx
  set y : Fin N → ℝ := fun i => (w i).im with hy
  set a : ℝ := x ⬝ᵥ x + y ⬝ᵥ y with ha
  set g : ℝ := ∑ i, (S.friction i + 2 * S.rate) * (x i ^ 2 + y i ^ 2) with hg
  set κ : ℝ := x ⬝ᵥ (springMatrix N S.stiffness *ᵥ x)
    + y ⬝ᵥ (springMatrix N S.stiffness *ᵥ y) with hκ
  have hwxy : ∀ i, w i = (x i : ℂ) + (y i : ℂ) * Complex.I := fun i => (Complex.re_add_im _).symm
  have hwc : ∀ i, star (w i) * w i = ((x i ^ 2 + y i ^ 2 : ℝ) : ℂ) := by
    intro i
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_apply, sq, sq]
  have hquad : μ ^ 2 * (a : ℂ) + μ * (g : ℂ) + (κ : ℂ) = 0 := by
    have h2 : springMatrix N k *ᵥ w = fun i => -(μ * ((μ + c i) * w i)) := by
      funext i
      have := congrFun e1 i
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, eu] at this
      linear_combination -this
    have h3 : star w ⬝ᵥ (springMatrix N k *ᵥ w)
        = -(μ ^ 2 * (a : ℂ) + μ * (g : ℂ)) := by
      have ha' : a = ∑ i, (x i ^ 2 + y i ^ 2) := by
        simp only [ha, dotProduct, ← sum_add_distrib, sq]
      rw [h2, ha', hg]
      simp only [Complex.ofReal_sum, mul_sum, ← sum_add_distrib, ← sum_neg_distrib, dotProduct]
      refine sum_congr rfl fun i _ => ?_
      rw [Complex.ofReal_mul, ← hwc, hc, Pi.star_apply]
      ring
    rw [star_dotProduct_springMatrix_mulVec] at h3
    linear_combination h3
  have hxy : 0 < a := by
    refine lt_of_le_of_ne (add_nonneg (sum_nonneg fun i _ => mul_self_nonneg _)
      (sum_nonneg fun i _ => mul_self_nonneg _)) fun h0 => hw0 ?_
    obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg (sum_nonneg fun i _ => mul_self_nonneg (x i))
      (sum_nonneg fun i _ => mul_self_nonneg (y i))).1 h0.symm
    funext i
    rw [hwxy, dotProduct_self_eq_zero.1 hx0, dotProduct_self_eq_zero.1 hy0]
    simp
  have hκpos : 0 < κ := by
    have hnx := dotProduct_springMatrix_mulVec_nonneg S.stiffness_pos.le x
    have hny := dotProduct_springMatrix_mulVec_nonneg S.stiffness_pos.le y
    refine lt_of_le_of_ne (add_nonneg hnx hny) fun h0 => hxy.ne' ?_
    obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg hnx hny).1 h0.symm
    rw [ha, eq_zero_of_dotProduct_springMatrix_mulVec S.stiffness_pos hx0,
      eq_zero_of_dotProduct_springMatrix_mulVec S.stiffness_pos hy0]
    simp
  have hci : ∀ i, 0 ≤ S.friction i + 2 * S.rate := fun i =>
    add_nonneg (S.friction_nonneg i) (mul_nonneg zero_le_two S.rate_nonneg)
  have hg0 : 0 ≤ g := sum_nonneg fun i _ =>
    mul_nonneg (hci i) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  -- without damping the eigenvector vanishes at the first particle, hence everywhere
  have hgpos : 0 < g := by
    refine lt_of_le_of_ne hg0 fun h7 => hw0 ?_
    have hfirst : wall w 1 = 0 := by
      rw [wall]
      split_ifs with hN
      swap
      · rfl
      have h8 := (sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (hci i) (add_nonneg (sq_nonneg (x i)) (sq_nonneg (y i)))).1 h7.symm
      have h9 := h8 ⟨1 - 1, by omega⟩ (mem_univ _)
      have h10 : 0 < S.friction ⟨1 - 1, by omega⟩ + 2 * S.rate :=
        add_pos_of_pos_of_nonneg (h1 _ rfl) (mul_nonneg zero_le_two S.rate_nonneg)
      obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1
        ((mul_eq_zero.1 h9).resolve_left h10.ne')
      rw [hwxy, sq_eq_zero_iff.1 hx0, sq_eq_zero_iff.1 hy0]
      simp
    have hk0 : k ≠ 0 := by
      rw [hk]
      exact_mod_cast S.stiffness_pos.ne'
    exact eq_zero_of_eigenvector_of_wall_one hk0 c u w μ e1 e2 hfirst
  refine (forall_re_neg_of_quadratic_iff (div_pos hκpos hxy)).2 (div_pos hgpos hxy) μ ?_
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hxy.ne'
  rw [Complex.ofReal_div, Complex.ofReal_div]
  field_simp
  linear_combination hquad

variable {S : Chain N}

/-- A symmetric solution of `A N + N Aᵀ + D = 0` with `D ≥ 0` is positive semidefinite. -/
theorem posSemidef_of_momentMatrix (h1 : S.HasFirstBath)
    {C D : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (hC : C.IsSymm) (hD : D.PosSemidef)
    (h : S.momentMatrix * C + C * S.momentMatrixᵀ + D = 0) : C.PosSemidef :=
  posSemidef_of_lyapunov (S.eigenvalue_re_neg h1) hC hD h

end Chain

end PhysicsMath.StatisticalMechanics.HeatConduction
