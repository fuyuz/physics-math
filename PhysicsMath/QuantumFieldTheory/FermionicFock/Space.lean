module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.Normed.Operator.Extend
public import PhysicsMath.Mathematics.GramDeterminant
public import PhysicsMath.QuantumFieldTheory.FermionicFock.Relations

/-!
# Fermionic Fock space

The Hilbert space of states of any number of identical fermions whose single-particle states form
the space `L`. The field theory uses `ħ = c = 1`.

It is constructed as the reproducing kernel Hilbert space of the Slater determinants
`det ⟪fᵢ, gⱼ⟫`, a positive kernel on the finite lists of single-particle states. Its kernel
function at a list is the state of the fermions in these single-particle states; the list may be
linearly dependent, and then the state is zero. This is the usual `⊕ₙ Λⁿ L`, without a choice of
a basis of `L` or of an order of its elements (Jordan and Wigner use both).

## Physical assumptions
- None: this is the construction of a representation of the relations `IsCAR`.

## Main definitions
- `FermionFock L`: the Fock space
- `kerState x`: the state of the fermions `x = (f₁, …, fₙ)`
- `annihilate f`: the annihilation operator `a(f)`
- `fockVacuum L`: the vacuum `Ω`

## Main results
- `isFockRepresentation_annihilate`: **existence** of a representation of the canonical
  anticommutation relations with a cyclic vacuum, for every `L`
- `created_annihilate`: `a(f₁)† ⋯ a(fₙ)† Ω` is the state `kerState`

## References
- P. Jordan, E. Wigner, *Über das Paulische Äquivalenzverbot*, Z. Phys. **47**, 631 (1928)
-/

@[expose] public section

open ContinuousLinearMap Submodule Set Matrix PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate ComplexOrder

namespace PhysicsMath.QuantumFieldTheory.FermionicFock

variable (L : Type*) [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- The Slater determinants as a matrix of operators on `ℂ`. -/
noncomputable def slaterKernel : Matrix (Config L) (Config L) (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun x y => slater x y • ContinuousLinearMap.id ℂ ℂ

/-- The kernel of Slater determinants is positive. -/
theorem sum_slater_nonneg (s : Finset (Config L)) (w : Config L → ℂ) :
    0 ≤ ∑ x ∈ s, ∑ y ∈ s, conj (w x) * w y * slater x y := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := Sigma.fst) (t := s.image Sigma.fst)
    fun x hx => Finset.mem_image_of_mem _ hx]
  refine Finset.sum_nonneg fun n _ => ?_
  have h1 : ∀ x ∈ s.filter (·.1 = n), ∑ y ∈ s, conj (w x) * w y * slater x y
      = ∑ y ∈ s.filter (·.1 = n), conj (w x) * w y * slater x y := by
    intro x hx
    refine (Finset.sum_filter_of_ne fun y _ hy => ?_).symm
    by_contra h
    exact hy (by
      rw [slater_of_ne (by rw [(Finset.mem_filter.1 hx).2]; exact Ne.symm h), mul_zero])
  set F : Config L → Fin n → L := fun x i => if h : x.1 = n then x.2 (Fin.cast h.symm i) else 0
    with hF
  have h2 : ∀ x ∈ s.filter (·.1 = n), ∀ y ∈ s.filter (·.1 = n),
      slater x y = (Matrix.of fun i j => ⟪F x i, F y j⟫_ℂ).det := by
    intro x hx y hy
    obtain ⟨k, G⟩ := x
    obtain ⟨l, H⟩ := y
    obtain rfl : k = n := (Finset.mem_filter.1 hx).2
    obtain rfl : l = k := (Finset.mem_filter.1 hy).2
    rw [slater_mk]
    simp only [hF, dite_true]
    rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl fun x hx =>
    Finset.sum_congr rfl fun y hy => by rw [h2 x hx y hy]]
  exact sum_det_inner_nonneg _ F w

theorem posSemidef_slaterKernel : (slaterKernel L).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun w => ?_⟩
  · ext x y
    simp [slaterKernel, star_eq_adjoint, conj_slater]
  · have h := sum_slater_nonneg L w.support w
    refine (Complex.nonneg_iff.1 h).1.trans_eq (congrArg Complex.re ?_)
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp [slaterKernel, conj_slater]
    ring

instance : Fact (slaterKernel L).PosSemidef := ⟨posSemidef_slaterKernel L⟩

/-- **Fermionic Fock space** over the single-particle space `L`. -/
abbrev FermionFock := RKHS.OfKernel (slaterKernel L)

variable {L}

/-- The state of the fermions in the single-particle states of the list `x`. -/
noncomputable def kerState (x : Config L) : FermionFock L := RKHS.kerFun (FermionFock L) x 1

/-- The inner products of the states are the Slater determinants. -/
@[simp]
theorem inner_kerState (x y : Config L) : ⟪kerState x, kerState y⟫_ℂ = slater x y := by
  rw [kerState, kerState, RKHS.kerFun_inner, RKHS.kerFun_apply, RKHS.OfKernel.kernel_ofKernel]
  simp [slaterKernel]

variable (L) in
theorem dense_span_kerState : Dense (span ℂ (range (kerState (L := L))) : Set (FermionFock L)) := by
  rw [dense_iff_topologicalClosure_eq_top, eq_top_iff, ← RKHS.kerFun_dense (FermionFock L)]
  refine topologicalClosure_mono (span_le.2 ?_)
  rintro _ ⟨x, v, rfl⟩
  have : RKHS.kerFun (FermionFock L) x v = v • kerState x := by
    rw [kerState, ← map_smul, smul_eq_mul, mul_one]
  rw [this]
  exact smul_mem _ _ (subset_span (mem_range_self x))

/-- Two vectors with the same inner products with all the states are equal. -/
theorem ext_inner_kerState {ψ φ : FermionFock L}
    (h : ∀ x, ⟪kerState x, ψ⟫_ℂ = ⟪kerState x, φ⟫_ℂ) : ψ = φ := by
  have : innerSL ℂ ψ = innerSL ℂ φ :=
    ContinuousLinearMap.ext_on (dense_span_kerState L) (by
      rintro _ ⟨x, rfl⟩
      simp only [innerSL_apply_apply]
      rw [← inner_conj_symm, h, inner_conj_symm])
  exact ext_inner_right ℂ fun v => DFunLike.congr_fun this v

/-- The state of a list is linear in each of its members. -/
theorem kerState_smul {n : ℕ} (c : Fin n → ℂ) (F : Fin n → L) :
    kerState ⟨n, fun i => c i • F i⟩ = (∏ i, c i) • kerState ⟨n, F⟩ := by
  refine ext_inner_kerState fun ⟨m, G⟩ => ?_
  rw [inner_smul_right, inner_kerState, inner_kerState]
  rcases eq_or_ne m n with rfl | h
  · rw [slater_mk, slater_mk, ← Matrix.det_mul_row c]
    congr 1
    ext i j
    rw [of_apply, of_apply, inner_smul_right, of_apply]
  · rw [slater_of_ne h, slater_of_ne (y := ⟨n, F⟩) h, mul_zero]

/-! ### Annihilation and creation -/

/-- `a(f)` on the state of a list: the alternating sum over the particle that is removed. -/
noncomputable def lower (f : L) : Config L → FermionFock L
  | ⟨0, _⟩ => 0
  | ⟨n + 1, F⟩ => ∑ j : Fin (n + 1), ((-1) ^ (j : ℕ) * ⟪f, F j⟫_ℂ) • kerState ⟨n, F ∘ j.succAbove⟩

theorem inner_kerState_lower (f : L) (x y : Config L) :
    ⟪kerState x, lower f y⟫_ℂ = slater (x.cons f) y := by
  obtain ⟨m, G⟩ := y
  cases m with
  | zero => rw [lower, inner_zero_right, slater_of_ne (by simp [Config.cons])]
  | succ m =>
    rw [lower, inner_sum, slater_cons_left]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_right, inner_kerState]

/-- `⟪a(f)† x, a(g)† y⟫ = ⟪f, g⟫ ⟪x, y⟫ - ⟪a(g) x, a(f) y⟫` on the states of lists. -/
theorem slater_cons_cons (f g : L) (x y : Config L) :
    slater (x.cons f) (y.cons g)
      = ⟪f, g⟫_ℂ * slater x y - ⟪lower g x, lower f y⟫_ℂ := by
  have h : ∀ z : Config L, slater x (z.cons g) = ⟪lower g x, kerState z⟫_ℂ := by
    intro z
    rw [← inner_conj_symm, inner_kerState_lower, conj_slater]
  obtain ⟨m, G⟩ := y
  rw [Config.cons.eq_def g, slater_cons_left, Fin.sum_univ_succ]
  cases m with
  | zero => simp [lower]
  | succ m =>
    have h1 : Fin.cons (α := fun _ => L) g G ∘ (0 : Fin (m + 2)).succAbove = G := by
      funext i
      simp
    have h2 : ∀ j : Fin (m + 1), Fin.cons (α := fun _ => L) g G ∘ j.succ.succAbove
        = Fin.cons g (G ∘ j.succAbove) := by
      intro j
      funext i
      cases i using Fin.cases <;> simp [Fin.succ_succAbove_succ]
    rw [h1, lower.eq_def f, inner_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [h2, inner_smul_right, ← h, Fin.cons_succ, Fin.val_succ, pow_succ]
      simp only [Config.cons]
      ring

/-- The linear map from formal combinations of lists to Fock space. -/
noncomputable def stateMap : (Config L →₀ ℂ) →ₗ[ℂ] FermionFock L :=
  Finsupp.linearCombination ℂ kerState

theorem denseRange_stateMap : DenseRange (stateMap (L := L)) := by
  rw [DenseRange, ← LinearMap.coe_range, stateMap, Finsupp.range_linearCombination]
  exact dense_span_kerState L

private theorem norm_cons_le (f : L) (p : Config L →₀ ℂ) :
    ‖Finsupp.linearCombination ℂ (fun x => kerState (x.cons f)) p‖ ≤ ‖f‖ * ‖stateMap p‖ := by
  set w := Finsupp.linearCombination ℂ (fun x : Config L => kerState (x.cons f)) p with hw
  set u := Finsupp.linearCombination ℂ (lower f) p with hu
  have key : ⟪w, w⟫_ℂ = ⟪f, f⟫_ℂ * ⟪stateMap p, stateMap p⟫_ℂ - ⟪u, u⟫_ℂ := by
    simp only [hw, hu, stateMap, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner,
      inner_sum, inner_smul_left, inner_smul_right, inner_kerState, slater_cons_cons,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have h := congrArg Complex.re key
  simp only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re] at h
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 ?_
  rw [mul_pow, h]
  exact sub_le_self _ (sq_nonneg _)

/-- The creation operator `a(f)†`. -/
noncomputable def create (f : L) : FermionFock L →L[ℂ] FermionFock L :=
  (Finsupp.linearCombination ℂ fun x : Config L => kerState (x.cons f)).extendOfNorm stateMap

@[simp]
theorem create_kerState (f : L) (x : Config L) : create f (kerState x) = kerState (x.cons f) := by
  have h := LinearMap.extendOfNorm_eq (f := Finsupp.linearCombination ℂ
    fun x : Config L => kerState (x.cons f)) denseRange_stateMap ⟨‖f‖, norm_cons_le f⟩
    (Finsupp.single x 1)
  simpa [create, stateMap] using h

/-- The **annihilation operator** `a(f)`, the adjoint of `a(f)†`. -/
noncomputable def annihilate (f : L) : FermionFock L →L[ℂ] FermionFock L := star (create f)

theorem star_annihilate (f : L) : star (annihilate f) = create f := star_star _

@[simp]
theorem annihilate_kerState (f : L) (x : Config L) : annihilate f (kerState x) = lower f x := by
  refine ext_inner_kerState fun z => ?_
  rw [annihilate, star_eq_adjoint, adjoint_inner_right, create_kerState, inner_kerState,
    inner_kerState_lower]

private theorem ext_kerState {A B : FermionFock L →L[ℂ] FermionFock L}
    (h : ∀ x, A (kerState x) = B (kerState x)) : A = B :=
  ContinuousLinearMap.ext_on (dense_span_kerState L) (by
    rintro _ ⟨x, rfl⟩
    exact h x)

/-- `a(f + g)† = a(f)† + a(g)†`. -/
theorem create_add (f g : L) : create (f + g) = create f + create g := by
  refine ext_kerState fun x => ext_inner_kerState fun z => ?_
  rw [_root_.add_apply, inner_add_right, create_kerState, create_kerState, create_kerState,
    ← inner_conj_symm, ← inner_conj_symm (kerState z) (kerState (x.cons f)),
    ← inner_conj_symm (kerState z) (kerState (x.cons g)), ← map_add]
  congr 1
  simp only [inner_kerState]
  obtain ⟨m, G⟩ := z
  cases m with
  | zero =>
    simp only [slater_of_ne (x := x.cons _) (y := ⟨0, G⟩) (by simp [Config.cons]), add_zero]
  | succ m =>
    simp only [slater_cons_left, ← Finset.sum_add_distrib, inner_add_left]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- `a(c f)† = c a(f)†`. -/
theorem create_smul (c : ℂ) (f : L) : create (c • f) = c • create f := by
  refine ext_kerState fun x => ext_inner_kerState fun z => ?_
  rw [_root_.smul_apply, inner_smul_right, create_kerState, create_kerState,
    ← inner_conj_symm, ← inner_conj_symm (kerState z) (kerState (x.cons f))]
  have : slater (x.cons (c • f)) z = conj c * slater (x.cons f) z := by
    obtain ⟨m, G⟩ := z
    cases m with
    | zero =>
      simp only [slater_of_ne (x := x.cons _) (y := ⟨0, G⟩) (by simp [Config.cons]), mul_zero]
    | succ m =>
      simp only [slater_cons_left, Finset.mul_sum, inner_smul_left]
      exact Finset.sum_congr rfl fun j _ => by ring
  rw [inner_kerState, inner_kerState, this, map_mul, Complex.conj_conj]

private theorem slater_cons_swap (f g : L) (x z : Config L) :
    slater ((x.cons g).cons f) z = -slater ((x.cons f).cons g) z := by
  obtain ⟨n, F⟩ := x
  obtain ⟨m, G⟩ := z
  rcases eq_or_ne (n + 2) m with rfl | h
  · simp only [Config.cons, slater_mk]
    have e : (of fun i j => ⟪(Fin.cons f (Fin.cons g F) : Fin (n + 2) → L) i, G j⟫_ℂ)
        = (of fun i j => ⟪(Fin.cons g (Fin.cons f F) : Fin (n + 2) → L) i, G j⟫_ℂ).submatrix
          (Equiv.swap 0 1) id := by
      ext i j
      cases i using Fin.cases with
      | zero => simp
      | succ i =>
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          have h0 : (i.succ.succ : Fin (n + 2)) ≠ 0 := Fin.succ_ne_zero _
          have h1 : (i.succ.succ : Fin (n + 2)) ≠ 1 := by
            rw [← Fin.succ_zero_eq_one]
            exact fun e => Fin.succ_ne_zero i (Fin.succ_inj.1 e)
          simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
    rw [e, det_permute, Equiv.Perm.sign_swap (by simp)]
    simp
  · rw [slater_of_ne (by simpa [Config.cons] using h),
      slater_of_ne (by simpa [Config.cons] using h), neg_zero]

private theorem create_anticomm (f g : L) :
    create f * create g + create g * create f = 0 := by
  refine ext_kerState fun x => ext_inner_kerState fun z => ?_
  simp only [_root_.add_apply, mul_apply_eq_comp, create_kerState, _root_.zero_apply,
    inner_zero_right, inner_add_right]
  rw [← inner_conj_symm, ← inner_conj_symm (kerState z) (kerState ((x.cons f).cons g)),
    inner_kerState, inner_kerState, slater_cons_swap, map_neg, neg_add_cancel]

private theorem lower_cons (f g : L) (x : Config L) :
    lower f (x.cons g) = ⟪f, g⟫_ℂ • kerState x - create g (lower f x) := by
  obtain ⟨n, F⟩ := x
  conv_lhs => simp only [Config.cons, lower]
  rw [Fin.sum_univ_succ]
  have h1 : Fin.cons (α := fun _ => L) g F ∘ (0 : Fin (n + 1)).succAbove = F := by
    funext i
    simp
  cases n with
  | zero => simp [lower]
  | succ n =>
    have h2 : ∀ j : Fin (n + 1), Fin.cons (α := fun _ => L) g F ∘ j.succ.succAbove
        = Fin.cons g (F ∘ j.succAbove) := by
      intro j
      funext i
      cases i using Fin.cases <;> simp [Fin.succ_succAbove_succ]
    rw [h1, lower.eq_def, map_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [h2, map_smul, create_kerState, Fin.cons_succ, Fin.val_succ, pow_succ, ← neg_smul,
        Config.cons]
      congr 1
      ring

/-- **The canonical anticommutation relations** hold on the Fock space. -/
theorem isCAR_annihilate : IsCAR (annihilate (L := L)) where
  map_add f g := by rw [annihilate, create_add, star_add, annihilate, annihilate]
  map_smul c f := by rw [annihilate, create_smul, star_smul, annihilate, starRingEnd_apply]
  anticomm f g := by
    have h := congrArg star (create_anticomm g f)
    rwa [star_add, star_mul, star_mul, star_zero] at h
  anticomm_star f g := by
    refine ext_kerState fun x => ?_
    rw [star_annihilate, _root_.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
      create_kerState, annihilate_kerState, annihilate_kerState, lower_cons, sub_add_cancel,
      _root_.smul_apply, one_apply_eq_self]

variable (L) in
/-- The **vacuum**: the state without particles. -/
noncomputable def fockVacuum : FermionFock L := kerState ⟨0, Fin.elim0⟩

theorem kerState_zero (F : Fin 0 → L) : kerState ⟨0, F⟩ = fockVacuum L := by
  rw [fockVacuum, Subsingleton.elim F Fin.elim0]

@[simp]
theorem norm_fockVacuum : ‖fockVacuum L‖ = 1 := by
  rw [fockVacuum, @norm_eq_sqrt_re_inner ℂ, inner_kerState, slater_zero]
  simp

@[simp]
theorem annihilate_fockVacuum (f : L) : annihilate f (fockVacuum L) = 0 := by
  rw [fockVacuum, annihilate_kerState, lower]

/-- `a(f₁)† ⋯ a(fₙ)† Ω` is the state of the list. -/
theorem created_annihilate (x : Config L) :
    created annihilate (fockVacuum L) x = kerState x := by
  obtain ⟨n, F⟩ := x
  induction n with
  | zero => rw [created_zero, kerState_zero]
  | succ n ih =>
    rw [created_succ, ih, star_annihilate, create_kerState, Config.cons]
    exact congrArg (fun G => kerState ⟨n + 1, G⟩) (Fin.cons_self_tail F)

instance : Nontrivial (FermionFock L) :=
  nontrivial_of_ne (fockVacuum L) 0 (norm_ne_zero_iff.1 (by rw [norm_fockVacuum]; simp))

/-- **Existence**: the Fock space carries a representation of the canonical anticommutation
relations with a cyclic vacuum. -/
theorem isFockRepresentation_annihilate :
    IsFockRepresentation (annihilate (L := L)) (fockVacuum L) where
  toIsCAR := isCAR_annihilate
  norm_vacuum := norm_fockVacuum
  apply_vacuum := annihilate_fockVacuum
  dense := by
    rw [show created annihilate (fockVacuum L) = kerState (L := L) from
      funext created_annihilate]
    exact dense_span_kerState L

/-- `‖a(f)‖ = ‖f‖`. -/
theorem norm_annihilate (f : L) : ‖annihilate f‖ = ‖f‖ := isCAR_annihilate.norm_eq f

theorem norm_create (f : L) : ‖create f‖ = ‖f‖ := by
  rw [← star_annihilate]
  exact (norm_star _).trans (norm_annihilate f)

end PhysicsMath.QuantumFieldTheory.FermionicFock
