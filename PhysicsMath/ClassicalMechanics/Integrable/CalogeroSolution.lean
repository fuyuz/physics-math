module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fin.Tuple.Sort
public import PhysicsMath.ClassicalMechanics.Integrable.CalogeroMoser
public import PhysicsMath.Mathematics.LinearODEUnique
public import PhysicsMath.Mathematics.PlaneDerivatives
public import PhysicsMath.Mathematics.SortedRoots

/-!
# The explicit solution of the system of Calogero and Moser

The matrix equations of `CalogeroMoser.lean` become free motion after a unitary change of basis:
**the positions `q₁(t), …, q_N(t)` are the eigenvalues of `Q(0) + t L(0)`** (Olshanetsky and
Perelomov). The particles therefore leave with the same set of velocities with which they came, in
the opposite order. With a harmonic potential the positions are the eigenvalues of
`Q(0) cos ωt + L(0) sin ωt / ω`, and **every motion has the period `2π/ω`**, whatever its
amplitude. All statements are exact consequences of Hamilton's equations.

## Main results
- `IsCalogeroSolution.charpoly_add_smul`: the explicit solution
- `IsCalogeroSolution.exists_velocities`: `qᵢ/t → λᵢ` and `λ_{N-1-i}` for `t → ±∞`
- `IsCalogeroSolution.charpoly_harmonic`: the solution with a harmonic potential
- `IsCalogeroSolution.periodic`: all motions are periodic
- `isCalogeroSolution_equilibrium`: two particles at rest in a harmonic potential

## Not covered
The phase shifts of the scattering (Calogero's particles have none), and the duality with the
system of Ruijsenaars.

## References
- M. A. Olshanetsky, A. M. Perelomov, *Explicit solution of the Calogero model in the classical
  case and geodesic flows on symmetric spaces of zero curvature*, Lett. Nuovo Cimento **16**, 333
  (1976)
- J. Moser, *Three integrable Hamiltonian systems connected with isospectral deformations*,
  Adv. Math. **16**, 197 (1975)
-/

@[expose] public section

open Matrix Finset Complex Filter Polynomial PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.ClassicalMechanics.Integrable

variable {N : ℕ} {g ω : ℝ} {q p : ℝ → Fin N → ℝ}

theorem charpoly_calogeroQ (q : Fin N → ℝ) :
    (calogeroQ q).charpoly = ∏ i, (X - Polynomial.C (q i : ℂ)) :=
  charpoly_diagonal _

private theorem charpoly_unitary {U : Matrix (Fin N) (Fin N) ℂ} (hU : U ∈ unitaryGroup (Fin N) ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) : (U * M * Uᴴ).charpoly = M.charpoly := by
  rw [charpoly_mul_comm, ← Matrix.mul_assoc, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.1 hU, Matrix.one_mul]

/-- In the moving basis the matrices `Q` and `L` are the position and the velocity of a free motion
in a harmonic potential. -/
private theorem exists_frame (h : IsCalogeroSolution g ω q p) :
    ∃ M V : ℝ → Matrix (Fin N) (Fin N) ℂ,
      M 0 = calogeroQ (q 0) ∧ V 0 = calogeroL g (q 0) (p 0) ∧
      (∀ t, HasDerivAtEntries M (V t) t) ∧
      (∀ t, HasDerivAtEntries V (-(ω : ℂ) ^ 2 • M t) t) ∧
      ∀ t, (M t).charpoly = ∏ i, (X - Polynomial.C (q t i : ℂ)) := by
  obtain ⟨U, h0, -, hunit, htr⟩ := exists_unitary_transport h.continuous_B
    (fun t => conjTranspose_calogeroB g (q t))
  refine ⟨fun t => U t * calogeroQ (q t) * (U t)ᴴ,
    fun t => U t * calogeroL g (q t) (p t) * (U t)ᴴ, by simp [h0], by simp [h0],
    fun t => ?_, fun t => ?_, fun t => ?_⟩
  · refine (htr _ _ t (h.hasDerivAtEntries_Q t)).congr_deriv ?_
    rw [add_sub_cancel_right]
  · refine (htr _ _ t (h.hasDerivAtEntries_L t)).congr_deriv ?_
    rw [sub_sub_cancel_left, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      neg_smul]
  · rw [charpoly_unitary (hunit t), charpoly_calogeroQ]

/-- **The explicit solution** (Olshanetsky, Perelomov): without a harmonic potential the positions
at the time `t` are the eigenvalues of `Q(0) + t L(0)`, with their multiplicities. -/
theorem IsCalogeroSolution.charpoly_add_smul (h : IsCalogeroSolution g 0 q p) (t : ℝ) :
    (calogeroQ (q 0) + (t : ℂ) • calogeroL g (q 0) (p 0)).charpoly
      = ∏ i, (X - Polynomial.C (q t i : ℂ)) := by
  obtain ⟨M, V, hM0, hV0, hM, hV, hc⟩ := exists_frame h
  have V_const : ∀ s, V s = calogeroL g (q 0) (p 0) := fun s => by
    rw [← hV0]
    refine eq_of_hasDerivAtEntries_zero (fun u => (hV u).congr_deriv ?_) s 0
    simp
  have d : ∀ s, HasDerivAtEntries (fun s => M s - (s : ℂ) • calogeroL g (q 0) (p 0)) 0 s := by
    intro s i j
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * calogeroL g (q 0) (p 0) i j)
        (calogeroL g (q 0) (p 0) i j) s := by
      simpa using (hasDerivAt_id s).ofReal_comp.mul_const (calogeroL g (q 0) (p 0) i j)
    exact ((hM s i j).sub h1).congr_deriv (by rw [V_const, sub_self, Matrix.zero_apply])
  have e := eq_of_hasDerivAtEntries_zero d t 0
  rw [ofReal_zero, zero_smul, sub_zero, hM0, sub_eq_iff_eq_add] at e
  rw [← e, hc]

/-- **The explicit solution in a harmonic potential**: the positions are the eigenvalues of
`Q(0) cos ωt + L(0) sin ωt / ω`. -/
theorem IsCalogeroSolution.charpoly_harmonic (h : IsCalogeroSolution g ω q p) (hω : ω ≠ 0)
    (t : ℝ) : ((Real.cos (ω * t) : ℂ) • calogeroQ (q 0)
        + ((Real.sin (ω * t) / ω : ℝ) : ℂ) • calogeroL g (q 0) (p 0)).charpoly
      = ∏ i, (X - Polynomial.C (q t i : ℂ)) := by
  obtain ⟨M, V, hM0, hV0, hM, hV, hc⟩ := exists_frame h
  set Q₀ := calogeroQ (q 0)
  set L₀ := calogeroL g (q 0) (p 0)
  have dc : ∀ s, HasDerivAt (fun s => (Real.cos (ω * s) : ℂ))
      (-(ω : ℂ) * Real.sin (ω * s)) s := fun s => by
    have := ((hasDerivAt_id s).const_mul ω).cos.ofReal_comp
    exact this.congr_deriv (by push_cast [id_eq]; ring)
  have ds : ∀ s, HasDerivAt (fun s => (Real.sin (ω * s) : ℂ))
      ((ω : ℂ) * Real.cos (ω * s)) s := fun s => by
    have := ((hasDerivAt_id s).const_mul ω).sin.ofReal_comp
    exact this.congr_deriv (by push_cast [id_eq]; ring)
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have key : ∀ i j, M t i j = (Real.cos (ω * t) : ℂ) * Q₀ i j
      + (Real.sin (ω * t) : ℂ) / ω * L₀ i j := by
    intro i j
    set A : ℝ → ℂ × ℂ →L[ℝ] ℂ × ℂ := fun _ =>
      (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (-(ω ^ 2 : ℝ) • ContinuousLinearMap.fst ℝ ℂ ℂ)
      with hA
    set f : ℝ → ℂ × ℂ := fun s => (M s i j, V s i j) with hf
    set c : ℝ → ℂ × ℂ := fun s =>
      ((Real.cos (ω * s) : ℂ) * Q₀ i j + (Real.sin (ω * s) : ℂ) / ω * L₀ i j,
        -(ω : ℂ) * Real.sin (ω * s) * Q₀ i j + (Real.cos (ω * s) : ℂ) * L₀ i j) with hc'
    have df : ∀ s, HasDerivAt f (A s (f s)) s := fun s => by
      refine (hM s i j).prodMk ((hV s i j).congr_deriv ?_)
      simp [hf, Matrix.smul_apply]
    have dg : ∀ s, HasDerivAt c (A s (c s)) s := fun s => by
      have h1 := ((dc s).mul_const (Q₀ i j)).add
        (((ds s).div_const (ω : ℂ)).mul_const (L₀ i j))
      have h2 := (((ds s).const_mul (-(ω : ℂ))).mul_const (Q₀ i j)).add
        ((dc s).mul_const (L₀ i j))
      refine (h1.prodMk h2).congr_deriv (Prod.ext ?_ ?_)
      · simp only [hA, hc', ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd']
        field_simp
      · simp only [hA, hc', ContinuousLinearMap.prod_apply, _root_.smul_apply,
          ContinuousLinearMap.coe_fst', Complex.real_smul]
        push_cast
        field_simp
        ring
    have e : f = c := eq_of_hasDerivAt_linear (A := A) continuous_const df dg (by
      simp [hf, hc', hM0, hV0])
    exact congrArg Prod.fst (congrFun e t)
  have e : M t = (Real.cos (ω * t) : ℂ) • Q₀ + ((Real.sin (ω * t) / ω : ℝ) : ℂ) • L₀ := by
    ext i j
    rw [key, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      ofReal_div]
  rw [← e, hc]

/-! ### Consequences -/

/-- The particles keep their order. -/
theorem IsCalogeroSolution.lt_iff_lt (h : IsCalogeroSolution g ω q p) (s t : ℝ) (i j : Fin N) :
    q s i < q s j ↔ q t i < q t j :=
  lt_iff_lt_of_continuous_injective
    (fun k => continuous_iff_continuousAt.2 fun u => (h.velocity u k).continuousAt)
    h.injective s t i j

private theorem map_eq_of_prod_eq {a b : Fin N → ℝ}
    (h : (∏ i, (X - Polynomial.C (a i : ℂ))) = ∏ i, (X - Polynomial.C (b i : ℂ))) :
    univ.val.map a = univ.val.map b := by
  have e : ∀ c : Fin N → ℝ, (∏ i, (X - Polynomial.C (c i : ℂ))).roots
      = (univ.val.map c).map ((↑) : ℝ → ℂ) := fun c => by
    rw [prod_eq_multiset_prod,
      ← Function.comp_def (fun a => X - Polynomial.C a) (fun i => (c i : ℂ)),
      ← Multiset.map_map, roots_multiset_prod_X_sub_C, Multiset.map_map]
    rfl
  exact Multiset.map_injective ofReal_injective (by rw [← e, ← e, h])

/-- **All motions in a harmonic potential have the period `2π/ω`**, whatever their amplitude. -/
theorem IsCalogeroSolution.periodic (h : IsCalogeroSolution g ω q p) (hω : ω ≠ 0) :
    Function.Periodic q (2 * Real.pi / ω) ∧ Function.Periodic p (2 * Real.pi / ω) := by
  have hq : Function.Periodic q (2 * Real.pi / ω) := fun t => by
    have e : ω * (t + 2 * Real.pi / ω) = ω * t + 2 * Real.pi := by
      rw [mul_add, mul_div_cancel₀ _ hω]
    have h1 := h.charpoly_harmonic hω (t + 2 * Real.pi / ω)
    rw [e, Real.cos_add_two_pi, Real.sin_add_two_pi, h.charpoly_harmonic hω t] at h1
    exact eq_of_map_eq_of_lt_iff (map_eq_of_prod_eq h1.symm)
      (h.lt_iff_lt _ _)
  refine ⟨hq, fun t => funext fun i => ?_⟩
  exact periodic_of_hasDerivAt (g := fun s => q s i) (g' := fun s => p s i)
    (fun s => h.velocity s i) (fun s => congrFun (hq s) i) t

/-- `Q(0)/t + L(0)`, seen from the positions `q(t)/t`. -/
private theorem charpoly_scaled (h : IsCalogeroSolution g 0 q p) {t : ℝ} (ht : t ≠ 0) (x : ℂ) :
    (scalar (Fin N) x - (((t⁻¹ : ℝ) : ℂ) • calogeroQ (q 0) + calogeroL g (q 0) (p 0))).det
      = ∏ i, (x - (q t i / t : ℝ)) ∧
    ((((t⁻¹ : ℝ) : ℂ) • calogeroQ (q 0) + calogeroL g (q 0) (p 0)) ^ 2).trace
      = ∑ i, (((q t i / t : ℝ)) : ℂ) ^ 2 := by
  obtain ⟨U, -, -, hunit, -⟩ := exists_unitary_transport h.continuous_B
    (fun t => conjTranspose_calogeroB g (q t))
  set A := calogeroQ (q 0) + (t : ℂ) • calogeroL g (q 0) (p 0) with hA
  set D : Matrix (Fin N) (Fin N) ℂ := diagonal fun i => ((q t i / t : ℝ) : ℂ) with hD
  set B := ((t⁻¹ : ℝ) : ℂ) • calogeroQ (q 0) + calogeroL g (q 0) (p 0) with hB
  have htC : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 ht
  have BA : B = (t : ℂ)⁻¹ • A := by
    rw [hA, hB, smul_add, smul_smul, inv_mul_cancel₀ htC, one_smul, ofReal_inv]
  have hH : A.IsHermitian := by
    have hQ : (calogeroQ (q 0)).IsHermitian :=
      isHermitian_diagonal_of_self_adjoint _ (funext fun i => conj_ofReal _)
    exact hQ.add ((isHermitian_calogeroL g _ _).smul (conj_ofReal t))
  -- `A` is diagonalizable with the eigenvalues `q(t)`
  have hroots : univ.val.map hH.eigenvalues = univ.val.map (q t) := by
    refine map_eq_of_prod_eq ?_
    rw [← h.charpoly_add_smul t]
    exact hH.charpoly_eq.symm
  obtain ⟨σ, hσ⟩ := exists_perm_of_map_eq hroots
  have cp : B.charpoly = D.charpoly := by
    set W : Matrix (Fin N) (Fin N) ℂ := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
      with hWdef
    have hW : W ∈ unitaryGroup (Fin N) ℂ := hH.eigenvectorUnitary.2
    have sp : A = W * diagonal (fun i => (hH.eigenvalues i : ℂ)) * Wᴴ := by
      conv_lhs => rw [hH.spectral_theorem]
      rfl
    have sp' : B = W * diagonal (fun i => (t : ℂ)⁻¹ * hH.eigenvalues i) * Wᴴ := by
      refine BA.trans ((congrArg (fun M => (t : ℂ)⁻¹ • M) sp).trans ?_)
      rw [show (diagonal fun i => (t : ℂ)⁻¹ * (hH.eigenvalues i : ℂ))
        = (t : ℂ)⁻¹ • diagonal (fun i => (hH.eigenvalues i : ℂ)) from by
        rw [← diagonal_smul]
        exact congrArg _ (funext fun i => by rw [Pi.smul_apply, smul_eq_mul]),
          Matrix.mul_smul, Matrix.smul_mul]
    rw [sp', charpoly_unitary hW, charpoly_diagonal, hD, charpoly_diagonal]
    refine Fintype.prod_equiv σ _ _ fun i => ?_
    rw [congrFun hσ i, Function.comp_apply, ofReal_div, div_eq_inv_mul]
  constructor
  · rw [← eval_charpoly, cp, charpoly_diagonal, eval_prod]
    simp only [eval_sub, eval_X, eval_C]
  · have hBH : B.IsHermitian := by
      rw [BA]
      exact hH.smul (by rw [IsSelfAdjoint, star_inv₀, star_def, conj_ofReal])
    have hW := hBH.spectral_theorem
    have hr : univ.val.map (fun i => (hBH.eigenvalues i : ℂ))
        = univ.val.map fun i => ((q t i / t : ℝ) : ℂ) := by
      have h1 : B.charpoly.roots = univ.val.map fun i => (hBH.eigenvalues i : ℂ) :=
        hBH.roots_charpoly_eq_eigenvalues
      rw [← h1, cp, hD, charpoly_diagonal, prod_eq_multiset_prod,
        ← Function.comp_def (fun a => X - Polynomial.C a) (fun i => ((q t i / t : ℝ) : ℂ)),
        ← Multiset.map_map, roots_multiset_prod_X_sub_C]
    rw [sq]
    have tr : (B * B).trace = ∑ i, (hBH.eigenvalues i : ℂ) ^ 2 := by
      conv_lhs => rw [hW]
      rw [← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
        Matrix.one_mul, diagonal_mul_diagonal, trace_diagonal]
      exact sum_congr rfl fun i _ => by simp [sq]
    rw [tr]
    have := congrArg (fun s => (s.map fun z : ℂ => z ^ 2).sum) hr
    simpa only [Multiset.map_map, Function.comp_def, sum_eq_multiset_sum] using this

/-- **The scattering of Calogero and Moser's particles**: label the particles from left to right.
Then there are velocities `λ₀ ≤ λ₁ ≤ ⋯`, the eigenvalues of `L(0)`, with `qᵢ/t → λᵢ` for
`t → ∞` and `qᵢ/t → λ_{N-1-i}` for `t → -∞`. -/
theorem IsCalogeroSolution.exists_velocities (h : IsCalogeroSolution g 0 q p)
    (hq : Monotone (q 0)) :
    ∃ v : Fin N → ℝ, Monotone v ∧
      (calogeroL g (q 0) (p 0)).charpoly = ∏ i, (X - Polynomial.C (v i : ℂ)) ∧
      (∀ i, Tendsto (fun t => q t i / t) atTop (𝓝 (v i))) ∧
      ∀ i, Tendsto (fun t => q t i / t) atBot (𝓝 (v i.rev)) := by
  set L₀ := calogeroL g (q 0) (p 0) with hL₀
  have hL : L₀.IsHermitian := isHermitian_calogeroL g _ _
  set v := hL.eigenvalues ∘ Tuple.sort hL.eigenvalues with hv
  have vm : Monotone v := Tuple.monotone_sort _
  have vc : L₀.charpoly = ∏ i, (X - Polynomial.C (v i : ℂ)) := by
    rw [hL.charpoly_eq]
    exact (Equiv.prod_comp (Tuple.sort hL.eigenvalues)
      (fun i => X - Polynomial.C (hL.eigenvalues i : ℂ))).symm
  have ordered : ∀ t, Monotone (q t) := fun t i j hij => by
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    refine ((h.lt_iff_lt 0 t i j).1 (lt_of_le_of_ne (hq hij) fun e => ?_)).le
    exact hlt.ne (h.injective 0 e)
  set Bs : ℝ → Matrix (Fin N) (Fin N) ℂ := fun s => (s : ℂ) • calogeroQ (q 0) + L₀ with hBs
  have cBs : Continuous Bs :=
    (continuous_ofReal.smul continuous_const).add continuous_const
  have key : ∀ (l : Filter ℝ) (f : ℝ → Fin N → ℝ), Tendsto (fun t : ℝ => t⁻¹) l (𝓝 0) →
      (∀ᶠ t in l, t ≠ 0) → (∀ᶠ t in l, Monotone (f t)) →
      (∀ t, ∃ σ : Equiv.Perm (Fin N), ∀ i, f t i = q t (σ i) / t) →
      Tendsto f l (𝓝 v) := by
    intro l f hinv hne hmono hperm
    have T : Tendsto (fun t : ℝ => (Bs t⁻¹ ^ 2).trace.re) l (𝓝 (Bs 0 ^ 2).trace.re) :=
      ((continuous_re.comp ((cBs.pow 2).matrix_trace)).tendsto 0).comp hinv
    refine tendsto_of_monotone_of_tendsto_prod vm hmono
      (C := √((Bs 0 ^ 2).trace.re + 1)) ?_ fun x => ?_
    · filter_upwards [hne, T.eventually_le_const (lt_add_one _)] with t ht hb i
      obtain ⟨σ, hσ⟩ := hperm t
      refine Real.abs_le_sqrt (le_trans ?_ hb)
      rw [(charpoly_scaled h ht 0).2, hσ]
      simp only [← ofReal_pow, ← ofReal_sum, ofReal_re]
      exact single_le_sum (f := fun j => (q t j / t) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
    · have D : Tendsto (fun t : ℝ => (scalar (Fin N) (x : ℂ) - Bs t⁻¹).det.re) l
          (𝓝 (scalar (Fin N) (x : ℂ) - Bs 0).det.re) :=
        ((continuous_re.comp (continuous_const.sub cBs).matrix_det).tendsto 0).comp hinv
      have e0 : (scalar (Fin N) (x : ℂ) - Bs 0).det.re = ∏ i, (x - v i) := by
        have : Bs 0 = L₀ := by simp [hBs]
        rw [this, ← eval_charpoly, vc, eval_prod]
        simp only [eval_sub, eval_X, eval_C, ← ofReal_sub, ← ofReal_prod, ofReal_re]
      rw [e0] at D
      refine D.congr' ?_
      filter_upwards [hne] with t ht
      obtain ⟨σ, hσ⟩ := hperm t
      rw [(charpoly_scaled h ht x).1]
      simp only [← ofReal_sub, ← ofReal_prod, ofReal_re]
      exact (Fintype.prod_equiv σ _ _ fun i => by rw [hσ]).symm
  refine ⟨v, vm, vc, fun i => ?_, fun i => ?_⟩
  · refine tendsto_pi_nhds.1 (key atTop (fun t i => q t i / t) tendsto_inv_atTop_zero
      (eventually_ne_atTop 0) ?_ fun t => ⟨1, fun _ => rfl⟩) i
    filter_upwards [eventually_gt_atTop 0] with t ht a b hab
    exact div_le_div_of_nonneg_right (ordered t hab) ht.le
  · have := tendsto_pi_nhds.1 (key atBot (fun t i => q t i.rev / t) tendsto_inv_atBot_zero
      (eventually_ne_atBot 0) ?_ fun t => ⟨Fin.revPerm, fun _ => rfl⟩) i.rev
    · simpa only [Fin.rev_rev] using this
    filter_upwards [eventually_lt_atBot 0] with t ht a b hab
    exact div_le_div_of_nonpos_of_le ht.le (ordered t (Fin.rev_le_rev.2 hab))

/-- Two particles at rest in a harmonic potential, at `∓d/2` with `ω² d⁴ = 4 g²`. -/
theorem isCalogeroSolution_equilibrium {g ω d : ℝ} (hd : d ≠ 0) (h : ω ^ 2 * d ^ 4 = 4 * g ^ 2) :
    IsCalogeroSolution g ω (fun _ => ![-(d / 2), d / 2]) fun _ => 0 where
  injective _ i j hij := by
    have : -(d / 2) ≠ d / 2 := fun h => hd (by linarith)
    fin_cases i <;> fin_cases j <;> simp [this, this.symm] at hij ⊢
  velocity t i := by
    simpa using hasDerivAt_const t (![-(d / 2), d / 2] i)
  force t i := by
    have e : ω ^ 2 = 4 * g ^ 2 / d ^ 4 := by
      rw [eq_div_iff (pow_ne_zero 4 hd), h]
    have e' : -(d / 2) - d / 2 = -d := by ring
    have e'' : d / 2 - -(d / 2) = d := by ring
    refine (hasDerivAt_const t (0 : ℝ)).congr_deriv ?_
    fin_cases i
    · simp only [Fin.zero_eta, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one,
        sub_self, _root_.inv_zero, e', inv_neg, e]
      field_simp
      ring
    · simp only [Fin.mk_one, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one,
        sub_self, _root_.inv_zero, e'', e]
      field_simp
      ring

end PhysicsMath.ClassicalMechanics.Integrable
