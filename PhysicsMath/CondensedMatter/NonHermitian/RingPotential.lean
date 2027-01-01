module

public import PhysicsMath.CondensedMatter.NonHermitian.Ring
public import PhysicsMath.Mathematics.CharpolySquare

/-!
# Any potential: the spectrum of the ring depends on the asymmetry through one number

The ring of `Ring` with arbitrary site energies `V j` and the hopping amplitudes `t e^{h}`,
`t e^{-h}`. The asymmetry `h` enters the characteristic polynomial only through a constant, and it
drops out for an open chain. So a large `h` drives eigenvalues off the real axis on the ring, and
never on the open chain.

## Physical assumptions
Those of `Ring`: site energies and hopping amplitudes are inputs that describe the system. The
form `t e^{±h}` is an imaginary vector potential.

## Main definitions
- `ringPolynomial V t`: the polynomial `P`

## Main results
- `charpoly_ringMatrix`: **`det(E - H_h) = P(E) - 2 tⁿ cosh(nh)`**, with `P` independent of `h`
- `isRoot_charpoly_ringMatrix_iff`: the eigenvalues solve `P(E) = 2 tⁿ cosh(nh)`
- `exists_nonreal_eigenvalue`: **for large `h` the spectrum of the ring is not real**, whatever the
  real site energies
- `charpoly_openChain_potential`: for open ends the spectrum does not depend on `h`

## Not covered
Where the eigenvalues go for random site energies in a long ring: the curve in the complex plane
and the delocalized states of Hatano and Nelson, and its shape found by Goldsheid and
Khoruzhenko.

## References
- N. Hatano, D. R. Nelson, *Localization transitions in non-Hermitian quantum mechanics*, Phys.
  Rev. Lett. **77**, 570 (1996)
- I. Ya. Goldsheid, B. A. Khoruzhenko, *Distribution of eigenvalues in non-Hermitian Anderson
  models*, Phys. Rev. Lett. **80**, 2897 (1998)
-/

@[expose] public section

open Matrix Finset Polynomial

namespace PhysicsMath.CondensedMatter.NonHermitian

open PhysicsMath.Mathematics

variable {n : ℕ} [NeZero n]

/-- The polynomial `P(E) = det(E - H₀) + 2 tⁿ` of the ring with the potential `V`. -/
noncomputable def ringPolynomial (V : ZMod n → ℂ) (t : ℝ) : ℂ[X] :=
  (ringMatrix V t t).charpoly + C (2 * (t : ℂ) ^ n)

/-- **The asymmetry enters through a constant only**:
`det(E - H_h) = P(E) - 2 tⁿ cosh(nh)`. -/
theorem charpoly_ringMatrix (hn : 3 ≤ n) (V : ZMod n → ℂ) (t h : ℝ) :
    (ringMatrix V (t * Real.exp h : ℝ) (t * Real.exp (-h) : ℝ)).charpoly
      = ringPolynomial V t - C ((2 * t ^ n * Real.cosh (n * h) : ℝ) : ℂ) := by
  refine Polynomial.funext fun E => ?_
  have hdet : ∀ a b : ℂ, (scalar (ZMod n) E - ringMatrix V a b).det
      = (cyclicTridiagonal (fun i => E - V i) (fun _ => -b) fun _ => -a).det := by
    intro a b
    congr 1
    ext i j
    rw [Matrix.sub_apply, scalar_apply, ringMatrix, cyclicTridiagonal_apply,
        cyclicTridiagonal_apply,
      diagonal_apply]
    by_cases h1 : j = i
    · simp [h1]
    · rw [ite_eq_right (Ne.symm h1), ite_eq_right h1, ite_eq_right h1, zero_sub]
      split_ifs <;> simp
  have key := det_cyclicTridiagonal_sub hn (d := fun i => E - V i)
    (α := fun _ => -((t * Real.exp (-h) : ℝ) : ℂ)) (β := fun _ => -((t * Real.exp h : ℝ) : ℂ))
    (α' := fun _ => -(t : ℂ)) (β' := fun _ => -(t : ℂ)) (fun _ => by
      rw [neg_mul_neg, neg_mul_neg, ← ofReal_mul_ofReal_exp])
  have hprod : ∀ c : ℂ, (-1 : ℂ) ^ (n - 1) * ∏ _i : ZMod n, -c = -c ^ n := fun c => by
    rw [neg_one_pow_mul_prod_neg hn, prod_const, card_univ, ZMod.card]
  simp only [mul_add, hprod] at key
  have hsum : ((t * Real.exp (-h) : ℝ) : ℂ) ^ n + ((t * Real.exp h : ℝ) : ℂ) ^ n
      = ((2 * t ^ n * Real.cosh (n * h) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, mul_pow, mul_pow,
      ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, Real.cosh_eq, mul_neg]
    congr 1
    ring
  rw [ringPolynomial, eval_sub, eval_add, eval_C, eval_C, eval_charpoly, eval_charpoly, hdet,
    hdet, ← hsum]
  linear_combination key
where
  ofReal_mul_ofReal_exp : ((t * Real.exp (-h) : ℝ) : ℂ) * ((t * Real.exp h : ℝ) : ℂ)
      = (t : ℂ) * t := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_mul_mul_comm, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]

/-- The eigenvalues of the ring are the solutions of `P(E) = 2 tⁿ cosh(nh)`. -/
theorem isRoot_charpoly_ringMatrix_iff (hn : 3 ≤ n) (V : ZMod n → ℂ) (t h : ℝ) (E : ℂ) :
    (ringMatrix V (t * Real.exp h : ℝ) (t * Real.exp (-h) : ℝ)).charpoly.IsRoot E
      ↔ (ringPolynomial V t).eval E = ((2 * t ^ n * Real.cosh (n * h) : ℝ) : ℂ) := by
  rw [charpoly_ringMatrix hn, IsRoot, eval_sub, eval_C, sub_eq_zero]

/-- `Tr H² = ∑ V j² + 2 n tR tL` on the ring. -/
theorem trace_ringMatrix_mul_self (hn : 3 ≤ n) (V : ZMod n → ℂ) (tR tL : ℂ) :
    (ringMatrix V tR tL * ringMatrix V tR tL).trace = ∑ j, (V j ^ 2 + 2 * (tR * tL)) := by
  refine sum_congr rfl fun j _ => ?_
  have h : (ringMatrix V tR tL * ringMatrix V tR tL).diag j
      = (ringMatrix V tR tL *ᵥ fun k => ringMatrix V tR tL k j) j := rfl
  have h1 : ringMatrix V tR tL (j - 1) j = tL := by
    have := cyclicTridiagonal_add_one hn (d := V) (α := fun _ => tL) (β := fun _ => tR) (j - 1)
    rwa [sub_add_cancel] at this
  rw [h, ringMatrix_mulVec hn, h1]
  simp only [ringMatrix, cyclicTridiagonal_self, cyclicTridiagonal_add_one_left hn]
  ring

/-- **A strong asymmetry drives eigenvalues off the real axis**: for real site energies and
`t > 0` there is `h₀` such that the ring with `h ≥ h₀` has an eigenvalue that is not real. -/
theorem exists_nonreal_eigenvalue (hn : 3 ≤ n) (V : ZMod n → ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ h₀ : ℝ, ∀ h ≥ h₀, ∃ E : ℂ, E.im ≠ 0 ∧
      (ringMatrix (fun j => (V j : ℂ)) (t * Real.exp h : ℝ)
        (t * Real.exp (-h) : ℝ)).charpoly.IsRoot E := by
  set S : ℝ := ∑ j, (V j ^ 2 + 2 * t ^ 2) with hS
  set M := ‖(ringPolynomial (fun j => (V j : ℂ)) t).eval 0‖ + √S ^ n with hM
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have htn : 0 < t ^ n := pow_pos ht n
  refine ⟨(M + 1) / (t ^ n * n), fun h hh => ?_⟩
  set A := ringMatrix (fun j => (V j : ℂ)) (t * Real.exp h : ℝ) (t * Real.exp (-h) : ℝ) with hA
  by_contra! hreal
  have hre : ∀ E ∈ A.charpoly.roots, E = (E.re : ℂ) := fun E hE => by
    refine Complex.ext rfl ?_
    by_contra h0
    exact hreal E h0 (isRoot_of_mem_roots hE)
  -- the squares of the eigenvalues add up to `S`, independently of `h`
  have hsq : (A.charpoly.roots.map fun l => l.re ^ 2).sum = S := by
    have h1 := trace_mul_self_eq_sum_roots_sq A
    rw [hA, trace_ringMatrix_mul_self hn, ← hA] at h1
    have h2 : ∑ j, ((V j : ℂ) ^ 2 + 2 * (((t * Real.exp h : ℝ) : ℂ)
        * ((t * Real.exp (-h) : ℝ) : ℂ))) = (S : ℂ) := by
      rw [hS, Complex.ofReal_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [← Complex.ofReal_mul, mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      push_cast
      ring
    have h3 : A.charpoly.roots.map (fun l => l ^ 2)
        = (A.charpoly.roots.map fun l => l.re ^ 2).map Complex.ofRealHom := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun l hl => ?_
      conv_lhs => rw [hre l hl]
      exact (Complex.ofReal_pow _ _).symm
    rw [h2, h3, ← map_multiset_sum] at h1
    exact (Complex.ofReal_injective h1).symm
  have hroot : ∀ E ∈ A.charpoly.roots, ‖E‖ ≤ √S := fun E hE => by
    rw [hre E hE, Complex.norm_real, Real.norm_eq_abs]
    refine Real.abs_le_sqrt (hsq ▸ ?_)
    exact Multiset.single_le_sum
      (fun x hx => by
        obtain ⟨l, -, rfl⟩ := Multiset.mem_map.mp hx
        exact sq_nonneg _)
      _ (Multiset.mem_map_of_mem _ hE)
  have hcard : A.charpoly.roots.card = n := by
    rw [IsAlgClosed.card_roots_eq_natDegree, charpoly_natDegree_eq_dim, ZMod.card]
  have heval : ‖A.charpoly.eval 0‖ ≤ √S ^ n := by
    have hprod : A.charpoly.eval 0 = (A.charpoly.roots.map fun l => 0 - l).prod := by
      conv_lhs => rw [(IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic]
      rw [eval_multiset_prod, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun l _ => by simp)
    have hnorm : ‖A.charpoly.eval 0‖ = (A.charpoly.roots.map fun l => ‖l‖).prod := by
      rw [hprod, ← normHom_apply, map_multiset_prod, Multiset.map_map]
      exact congrArg _ (Multiset.map_congr rfl fun l _ => by simp)
    rw [hnorm]
    refine (Multiset.prod_map_le_prod_map₀ _ (fun _ => √S) (fun _ _ => norm_nonneg _)
      hroot).trans_eq ?_
    rw [Multiset.map_const', Multiset.prod_replicate, hcard]
  have hlow : M + 1 ≤ 2 * t ^ n * Real.cosh (n * h) := by
    have h1 : n * h ≤ 2 * Real.cosh (n * h) := by
      have := Real.add_one_le_exp (n * h)
      have := Real.exp_pos (-(n * h))
      rw [Real.cosh_eq]
      linarith
    have h2 : M + 1 ≤ h * (t ^ n * n) := (div_le_iff₀ (mul_pos htn hn0)).mp hh
    nlinarith [mul_le_mul_of_nonneg_left h1 htn.le]
  have hP : (ringPolynomial (fun j => (V j : ℂ)) t).eval 0
      = A.charpoly.eval 0 + ((2 * t ^ n * Real.cosh (n * h) : ℝ) : ℂ) := by
    rw [hA, charpoly_ringMatrix hn, eval_sub, eval_C, sub_add_cancel]
  have : 2 * t ^ n * Real.cosh (n * h) ≤ M := by
    have h0 : 0 ≤ 2 * t ^ n * Real.cosh (n * h) :=
      mul_nonneg (by positivity) (Real.cosh_pos _).le
    have h1 : ((2 * t ^ n * Real.cosh (n * h) : ℝ) : ℂ)
        = (ringPolynomial (fun j => (V j : ℂ)) t).eval 0 - A.charpoly.eval 0 := by
      rw [hP, add_sub_cancel_left]
    have h2 := congrArg norm h1
    rw [Complex.norm_real, Real.norm_of_nonneg h0] at h2
    rw [h2, hM]
    exact (norm_sub_le _ _).trans (by gcongr)
  linarith

omit [NeZero n] in
/-- **With open ends the spectrum does not depend on `h`**, for any site energies: the imaginary
vector potential is removed by a similarity. -/
theorem charpoly_openChain_potential (V : Fin n → ℂ) (t h : ℝ) :
    (hoppingMatrix n (t * Real.exp h) (t * Real.exp (-h)) + diagonal V).charpoly
      = (hoppingMatrix n t t + diagonal V).charpoly := by
  have hD : IsUnit (diagonal fun j : Fin n => (Real.exp h : ℂ) ^ (j : ℕ)) := by
    rw [isUnit_diagonal, Pi.isUnit_iff]
    exact fun j => (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (Real.exp_pos h).ne')).isUnit
  obtain ⟨D, hD⟩ := hD
  have hmul : (hoppingMatrix n (t * Real.exp h) (t * Real.exp (-h)) + diagonal V) * D.val
      = D.val * (hoppingMatrix n t t + diagonal V) := by
    rw [hD, add_mul, mul_add, hoppingMatrix_mul_diagonal n _ _ (r := Real.exp h) (s := t)
      (mul_comm _ _) (by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]),
      (commute_diagonal V _).eq]
  rw [← charpoly_units_conj D (hoppingMatrix n t t + diagonal V), ← hmul, mul_assoc,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp D.isUnit),
    mul_one]

end PhysicsMath.CondensedMatter.NonHermitian
