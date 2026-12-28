module

public import PhysicsMath.Mathematics.OctetTensors

/-!
# Symmetric tensors of `ℂ³ ⊗ ℂ²` with three indices

`Sym³(ℂ³ ⊗ ℂ²) = Sym³ℂ³ ⊗ Sym³ℂ² ⊕ 8 ⊗ 2`, that is `56 = 10 · 4 + 8 · 2`, with respect to
`SU(3) × SU(2)`. A tensor is written as a function `Ψ f s` of a word `f` in three letters and a
word `s` in two letters; it is symmetric if permuting `f` and `s` together does not change it. Pure
mathematics; no physical assumption is used.

## Main definitions
- `jointSymmetric`: the symmetric tensors
- `doublySymmetric`: the tensors that are symmetric in `f` and in `s` separately
- `doubletMap Y`: the symmetric tensor made from two traceless matrices `Y 0`, `Y 1`
- `traceDoublet`: the pairs of traceless matrices

## Main results
- `exists_jointSymmetric_decomposition`, `doublySymmetric_add_doubletMap_eq_zero`: the
  decomposition
- `doubletMap_mulVec_flavour`, `doubletMap_mulVec_spin`: `doubletMap` commutes with `SU(3)` and
  `SU(2)`
- `jointSymmetric_eq_zero_of_alt`: there is no flavour singlet
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate

/-- Words of three letters in three flavours. -/
local notation "F₃" => Fin 3 → Fin 3
/-- Words of three letters in two spin states. -/
local notation "S₃" => Fin 3 → Fin 2

/-- The tensors that do not change if the two words are permuted together. -/
def jointSymmetric : Submodule ℂ (F₃ → S₃ → ℂ) where
  carrier := {Ψ | ∀ (π : Equiv.Perm (Fin 3)) f s, Ψ (f ∘ π) (s ∘ π) = Ψ f s}
  add_mem' hS hT π f s := by simp only [Pi.add_apply, hS π f s, hT π f s]
  zero_mem' _ _ _ := rfl
  smul_mem' c T hT π f s := by simp only [Pi.smul_apply, hT π f s]

/-- The tensors that are symmetric in each of the two words separately. -/
def doublySymmetric : Submodule ℂ (F₃ → S₃ → ℂ) where
  carrier := {Ψ | (∀ (π : Equiv.Perm (Fin 3)) f s, Ψ (f ∘ π) s = Ψ f s)
    ∧ ∀ (π : Equiv.Perm (Fin 3)) f s, Ψ f (s ∘ π) = Ψ f s}
  add_mem' hS hT := ⟨fun π f s => by simp only [Pi.add_apply, hS.1 π f s, hT.1 π f s],
    fun π f s => by simp only [Pi.add_apply, hS.2 π f s, hT.2 π f s]⟩
  zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  smul_mem' c T hT := ⟨fun π f s => by simp only [Pi.smul_apply, hT.1 π f s],
    fun π f s => by simp only [Pi.smul_apply, hT.2 π f s]⟩

theorem doublySymmetric_le_jointSymmetric : doublySymmetric ≤ jointSymmetric :=
  fun Ψ h π f s => by rw [h.1, h.2]

/-- The term of `doubletMap` in which the first two particles form a spin singlet. -/
noncomputable def doubletTerm (Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (f : F₃) (s : S₃) : ℂ :=
  leviCivita ![s 0, s 1] * octetTensor (Y (s 2)) f

/-- The symmetric tensor made from two matrices: the sum over the cyclic permutations of the
product of a flavour tensor and a spin tensor, both antisymmetric in the first two indices. -/
noncomputable def doubletMap :
    (Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) →ₗ[ℂ] (F₃ → S₃ → ℂ) where
  toFun Y f s := doubletTerm Y f s + doubletTerm Y (f ∘ finRotate 3) (s ∘ finRotate 3)
    + doubletTerm Y (f ∘ finRotate 3 ∘ finRotate 3) (s ∘ finRotate 3 ∘ finRotate 3)
  map_add' X Y := by
    funext f s
    simp only [doubletTerm, Pi.add_apply, map_add, mul_add]
    ring
  map_smul' c Y := by
    funext f s
    simp only [doubletTerm, Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
    ring

/-- The `ε` of the two spin states. -/
theorem leviCivita_two (x y : Fin 2) :
    (leviCivita ![x, y] : ℂ) = (((y : ℤ) - x : ℤ) : ℂ) := by
  rw [leviCivita, det_fin_two]
  fin_cases x <;> fin_cases y <;> simp [Matrix.one_apply]

theorem doubletMap_vec (Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (a b c : Fin 3) (x y z : Fin 2) :
    doubletMap Y ![a, b, c] ![x, y, z]
      = leviCivita ![x, y] * octetTensor (Y z) ![a, b, c]
        + leviCivita ![y, z] * octetTensor (Y x) ![b, c, a]
        + leviCivita ![z, x] * octetTensor (Y y) ![c, a, b] := by
  have h : ∀ {β : Type} (p q r : β), ![p, q, r] ∘ finRotate 3 = ![q, r, p] := fun p q r => by
    funext i
    fin_cases i <;> rfl
  change doubletTerm Y _ _ + doubletTerm Y _ _ + doubletTerm Y _ _ = _
  simp only [← Function.comp_assoc, h]
  rfl

/-- A tensor is jointly symmetric if it is invariant under the exchange of the first two particles
and under the cyclic permutation. -/
private theorem mem_jointSymmetric_of_generators {Ψ : F₃ → S₃ → ℂ}
    (h1 : ∀ a b c x y z, Ψ ![b, a, c] ![y, x, z] = Ψ ![a, b, c] ![x, y, z])
    (h2 : ∀ a b c x y z, Ψ ![b, c, a] ![y, z, x] = Ψ ![a, b, c] ![x, y, z]) :
    Ψ ∈ jointSymmetric := by
  have h01 : ∀ (f : F₃) (s : S₃), Ψ (f ∘ Equiv.swap 0 1) (s ∘ Equiv.swap 0 1) = Ψ f s := by
    intro f s
    have h : ∀ {β : Type} (w : Fin 3 → β), w ∘ Equiv.swap 0 1 = ![w 1, w 0, w 2] := fun w => by
      funext i
      fin_cases i <;> rfl
    rw [h f, h s, h1, ← eq_vec_three, ← eq_vec_three]
  have h012 : ∀ (f : F₃) (s : S₃), Ψ (f ∘ finRotate 3) (s ∘ finRotate 3) = Ψ f s := by
    intro f s
    have h : ∀ {β : Type} (w : Fin 3 → β), w ∘ finRotate 3 = ![w 1, w 2, w 0] := fun w => by
      funext i
      fin_cases i <;> rfl
    rw [h f, h s, h2, ← eq_vec_three, ← eq_vec_three]
  intro π
  have hgen : Subgroup.closure ({Equiv.swap 0 1, finRotate 3} : Set (Equiv.Perm (Fin 3)))
      = ⊤ := by
    have h := Equiv.Perm.closure_cycle_adjacent_swap (isCycle_finRotate (n := 1))
      (supportFinset_finRotate (n := 1)) (0 : Fin 3)
    rw [Set.pair_comm]
    exact h
  have hπ : π ∈ Subgroup.closure ({Equiv.swap 0 1, finRotate 3} : Set (Equiv.Perm (Fin 3))) :=
    hgen ▸ Subgroup.mem_top π
  induction hπ using Subgroup.closure_induction with
  | mem σ hσ =>
    rcases hσ with rfl | rfl
    exacts [h01, h012]
  | one => exact fun _ _ => rfl
  | mul σ τ _ _ hσ hτ =>
    intro f s
    rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, ← Function.comp_assoc, hτ, hσ]
  | inv σ _ hσ =>
    intro f s
    have hc : ∀ {β : Type} (w : Fin 3 → β), (w ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) ∘ σ = w :=
      fun w => by
        funext i
        simp
    have h := hσ (f ∘ (σ⁻¹ : Equiv.Perm (Fin 3))) (s ∘ (σ⁻¹ : Equiv.Perm (Fin 3)))
    rw [hc, hc] at h
    exact h.symm

theorem doubletMap_mem (Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) :
    doubletMap Y ∈ jointSymmetric := by
  refine mem_jointSymmetric_of_generators (fun a b c x y z => ?_) fun a b c x y z => ?_
  · rw [doubletMap_vec, doubletMap_vec, octetTensor_swap _ a b, octetTensor_swap _ c a b,
      octetTensor_swap _ b c a]
    simp only [leviCivita_two]
    push_cast
    ring
  · rw [doubletMap_vec, doubletMap_vec]
    ring

/-- The sum over the cyclic permutations of the spins alone vanishes on `doubletMap Y`. -/
theorem doubletMap_spin_cyclic {Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ}
    (hY : ∀ t, trace (Y t) = 0) (a b c : Fin 3) (x y z : Fin 2) :
    doubletMap Y ![a, b, c] ![x, y, z] + doubletMap Y ![a, b, c] ![y, z, x]
      + doubletMap Y ![a, b, c] ![z, x, y] = 0 := by
  have h : ∀ t, octetTensor (Y t) ![a, b, c] + octetTensor (Y t) ![b, c, a]
      + octetTensor (Y t) ![c, a, b] = 0 := fun t => by
    rw [octetTensor_cyclic, hY, mul_zero]
  simp only [doubletMap_vec]
  linear_combination (leviCivita ![x, y] : ℂ) * h z + (leviCivita ![y, z] : ℂ) * h x
    + (leviCivita ![z, x] : ℂ) * h y

/-- The part of `doubletMap Y` that is antisymmetric in the first two spins gives back `Y`. -/
theorem doubletMap_antisymmetric_part {Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ}
    (hY : ∀ t, trace (Y t) = 0) (a b c : Fin 3) (t : Fin 2) :
    doubletMap Y ![a, b, c] ![0, 1, t] - doubletMap Y ![a, b, c] ![1, 0, t]
      = 3 * octetTensor (Y t) ![a, b, c] := by
  have h := octetTensor_cyclic (Y 0) a b c
  have h' := octetTensor_cyclic (Y 1) a b c
  rw [hY, mul_zero] at h h'
  rw [doubletMap_vec, doubletMap_vec]
  fin_cases t <;> simp [leviCivita_two]
  · linear_combination -h
  · linear_combination -h'

/-- The pairs of traceless matrices. -/
def traceDoublet : Submodule ℂ (Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) :=
  Submodule.pi Set.univ fun _ => tracelessMatrices (Fin 3)

theorem mem_traceDoublet {Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ} :
    Y ∈ traceDoublet ↔ ∀ t, trace (Y t) = 0 := by
  simp [traceDoublet, Submodule.mem_pi, mem_tracelessMatrices]

theorem doubletMap_injOn {Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ} (hY : Y ∈ traceDoublet)
    (h : doubletMap Y = 0) : Y = 0 := by
  funext t
  refine octetTensor_injective ?_
  rw [Pi.zero_apply, map_zero]
  funext f
  have key := doubletMap_antisymmetric_part (mem_traceDoublet.1 hY) (f 0) (f 1) (f 2) t
  rw [h] at key
  rw [eq_vec_three f]
  simpa using key.symm

/-- **The two pieces are independent**: a tensor symmetric in both words and `doubletMap Y` add up
to zero only if both vanish. -/
theorem doublySymmetric_add_doubletMap_eq_zero {Q : F₃ → S₃ → ℂ} (hQ : Q ∈ doublySymmetric)
    {Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ} (hY : Y ∈ traceDoublet) (h : Q + doubletMap Y = 0) :
    Q = 0 ∧ Y = 0 := by
  have hQ0 : Q = 0 := by
    funext f s
    have hr : ∀ w : S₃, w ∘ finRotate 3 = ![w 1, w 2, w 0] := fun w => by
      funext i
      fin_cases i <;> rfl
    have h' : ∀ s, Q f s + doubletMap Y f s = 0 := fun s => congrFun (congrFun h f) s
    have h1 := h' s
    have h2 := h' (s ∘ finRotate 3)
    have h3 := h' ((s ∘ finRotate 3) ∘ finRotate 3)
    rw [hQ.2] at h2 h3
    rw [hQ.2] at h3
    have hc := doubletMap_spin_cyclic (mem_traceDoublet.1 hY) (f 0) (f 1) (f 2)
      (s 0) (s 1) (s 2)
    have e2 : (s ∘ finRotate 3) ∘ finRotate 3 = ![s 2, s 0, s 1] := by
      rw [hr, hr]
      rfl
    rw [hr] at h2
    rw [e2] at h3
    rw [← eq_vec_three f, ← eq_vec_three s] at hc
    change Q f s = 0
    linear_combination (1 / 3 : ℂ) * (h1 + h2 + h3 - hc)
  refine ⟨hQ0, doubletMap_injOn hY ?_⟩
  rwa [hQ0, zero_add] at h

/-- A jointly symmetric tensor whose symmetrization over the spins vanishes is made from two
traceless matrices. -/
private theorem exists_doubletMap_eq {P : F₃ → S₃ → ℂ} (hP : P ∈ jointSymmetric)
    (h0 : ∀ f x y z, P f ![x, y, z] + P f ![y, z, x] + P f ![z, x, y]
      + P f ![y, x, z] + P f ![z, y, x] + P f ![x, z, y] = 0) :
    ∃ Y ∈ traceDoublet, doubletMap Y = P := by
  have h01 : ∀ a b c x y z, P ![b, a, c] ![y, x, z] = P ![a, b, c] ![x, y, z] := by
    intro a b c x y z
    have h := hP (Equiv.swap 0 1) ![a, b, c] ![x, y, z]
    have hs : ∀ {β : Type} (p q r : β), ![p, q, r] ∘ Equiv.swap (0 : Fin 3) 1 = ![q, p, r] :=
      fun p q r => by
        funext i
        fin_cases i <;> rfl
    rwa [hs, hs] at h
  have h012 : ∀ a b c x y z, P ![b, c, a] ![y, z, x] = P ![a, b, c] ![x, y, z] := by
    intro a b c x y z
    have h := hP (finRotate 3) ![a, b, c] ![x, y, z]
    have hs : ∀ {β : Type} (p q r : β), ![p, q, r] ∘ finRotate 3 = ![q, r, p] := fun p q r => by
      funext i
      fin_cases i <;> rfl
    rwa [hs, hs] at h
  -- the sum over the cyclic permutations of the spins vanishes
  have hcyc : ∀ f x y z, P f ![x, y, z] + P f ![y, z, x] + P f ![z, x, y] = 0 := by
    intro f x y z
    have h := h0 f x y z
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp only [Fin.zero_eta, Fin.mk_one] at h ⊢ <;>
      linear_combination (1 / 2 : ℂ) * h
  let τ : Fin 2 → F₃ → ℂ := fun t f => (P f ![0, 1, t] - P f ![1, 0, t]) / 2
  have hτ : ∀ t, τ t ∈ mixedAltTensors (Fin 3) := by
    intro t
    refine mem_mixedAltTensors.2 fun a b c => ⟨?_, ?_⟩
    · simp only [τ, h01 a b c 1 0 t, h01 a b c 0 1 t]
      ring
    · have e1 : ∀ x y, P ![b, c, a] ![x, y, t] = P ![a, b, c] ![t, x, y] :=
        fun x y => h012 a b c t x y
      have e2 : ∀ x y, P ![c, a, b] ![x, y, t] = P ![a, b, c] ![y, t, x] :=
        fun x y => (h012 c a b x y t).symm
      simp only [τ, e1, e2]
      linear_combination (1 / 2 : ℂ) * hcyc ![a, b, c] 0 1 t
        - (1 / 2 : ℂ) * hcyc ![a, b, c] 1 0 t
  have hZ : ∀ t, ∃ Z ∈ tracelessMatrices (Fin 3), octetTensor Z = τ t := fun t => by
    have h := hτ t
    rwa [← map_octetTensor_tracelessMatrices] at h
  choose Z hZ hZτ using hZ
  refine ⟨(2 / 3 : ℂ) • Z, mem_traceDoublet.2 fun t => ?_, funext fun f => funext fun s => ?_⟩
  · rw [Pi.smul_apply, trace_smul, mem_tracelessMatrices.1 (hZ t), smul_zero]
  have hA : ∀ a b c x y z, (leviCivita ![x, y] : ℂ) * τ z ![a, b, c]
      = (P ![a, b, c] ![x, y, z] - P ![a, b, c] ![y, x, z]) / 2 := by
    intro a b c x y z
    rw [leviCivita_two]
    fin_cases x <;> fin_cases y <;> simp [τ]; ring
  rw [eq_vec_three f, eq_vec_three s]
  generalize f 0 = a, f 1 = b, f 2 = c, s 0 = x, s 1 = y, s 2 = z
  simp only [doubletMap_vec, Pi.smul_apply, map_smul, hZτ, smul_eq_mul]
  have k0 := hA a b c x y z
  have k1 := hA b c a y z x
  have k2 := hA c a b z x y
  have e1 : P ![b, c, a] ![y, z, x] = P ![a, b, c] ![x, y, z] := h012 a b c x y z
  have e2 : P ![c, a, b] ![z, x, y] = P ![a, b, c] ![x, y, z] :=
    (h012 c a b z x y).symm
  have e3 : P ![b, c, a] ![z, y, x] = P ![a, b, c] ![x, z, y] := h012 a b c x z y
  have e4 : P ![c, a, b] ![x, z, y] = P ![a, b, c] ![z, y, x] :=
    (h012 c a b x z y).symm
  rw [e1, e3] at k1
  rw [e2, e4] at k2
  linear_combination (2 / 3 : ℂ) * (k0 + k1 + k2) - (1 / 3 : ℂ) * h0 ![a, b, c] x y z
    + (1 / 3 : ℂ) * hcyc ![a, b, c] x y z

/-- **`56 = 10 · 4 + 8 · 2`**: every jointly symmetric tensor is a tensor that is symmetric in
both words plus `doubletMap Y`. -/
theorem exists_jointSymmetric_decomposition {Ψ : F₃ → S₃ → ℂ} (hΨ : Ψ ∈ jointSymmetric) :
    ∃ Q ∈ doublySymmetric, ∃ Y ∈ traceDoublet, Ψ = Q + doubletMap Y := by
  set Q : F₃ → S₃ → ℂ := fun f s => (6 : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin 3), Ψ f (s ∘ π) with hQ
  have hspin : ∀ (π : Equiv.Perm (Fin 3)) f s, Q f (s ∘ π) = Q f s := by
    intro π f s
    simp only [hQ]
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft π) fun σ => Ψ f (s ∘ σ)
  have hjoint : Q ∈ jointSymmetric := by
    intro π f s
    simp only [hQ]
    congr 1
    rw [← (MulAut.conj π⁻¹).toEquiv.sum_comp fun σ => Ψ (f ∘ π) ((s ∘ π) ∘ σ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have e : (s ∘ π) ∘ ((MulAut.conj π⁻¹).toEquiv σ : Equiv.Perm (Fin 3)) = (s ∘ σ) ∘ π := by
      funext i
      simp
    rw [e, hΨ]
  have hQmem : Q ∈ doublySymmetric := by
    refine ⟨fun π f s => ?_, hspin⟩
    have h := hjoint π f (s ∘ (π⁻¹ : Equiv.Perm (Fin 3)))
    have e : (s ∘ (π⁻¹ : Equiv.Perm (Fin 3))) ∘ π = s := by
      funext i
      simp
    rw [e, hspin] at h
    exact h
  have hsum : ∀ (g : Equiv.Perm (Fin 3) → ℂ), ∑ π, g π = g 1 + g (finRotate 3)
      + g (finRotate 3 * finRotate 3) + g (Equiv.swap 0 1) + g (Equiv.swap 0 2)
      + g (Equiv.swap 1 2) := by
    intro g
    have hu : (Finset.univ : Finset (Equiv.Perm (Fin 3)))
        = {1, finRotate 3, finRotate 3 * finRotate 3, Equiv.swap 0 1, Equiv.swap 0 2,
          Equiv.swap 1 2} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hsix : ∀ (R : F₃ → S₃ → ℂ) f x y z, ∑ π : Equiv.Perm (Fin 3), R f (![x, y, z] ∘ π)
      = R f ![x, y, z] + R f ![y, z, x] + R f ![z, x, y] + R f ![y, x, z] + R f ![z, y, x]
        + R f ![x, z, y] := by
    intro R f x y z
    have e : ∀ (π : Equiv.Perm (Fin 3)) (p q r : Fin 2),
        ![x, y, z] (π 0) = p → ![x, y, z] (π 1) = q → ![x, y, z] (π 2) = r →
          ![x, y, z] ∘ π = ![p, q, r] := by
      intro π p q r h0 h1 h2
      funext i
      fin_cases i <;> assumption
    rw [hsum, e 1 x y z rfl rfl rfl, e (finRotate 3) y z x rfl rfl rfl,
      e (finRotate 3 * finRotate 3) z x y rfl rfl rfl, e (Equiv.swap 0 1) y x z rfl rfl rfl,
      e (Equiv.swap 0 2) z y x rfl rfl rfl, e (Equiv.swap 1 2) x z y rfl rfl rfl]
  obtain ⟨Y, hY, hYP⟩ := exists_doubletMap_eq (P := Ψ - Q)
    (jointSymmetric.sub_mem hΨ hjoint) fun f x y z => by
      rw [← hsix (Ψ - Q)]
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hspin, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
      simp only [hQ]
      norm_num [Nat.factorial]
      ring
  exact ⟨Q, hQmem, Y, hY, by rw [hYP, add_sub_cancel]⟩

/-! ### Equivariance and what is absent -/

/-- `doubletMap` commutes with `SU(3)`, acting on the matrices by conjugation. -/
theorem doubletMap_mulVec_flavour {g : Matrix (Fin 3) (Fin 3) ℂ}
    (hg : g ∈ specialUnitaryGroup (Fin 3) ℂ) (Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (s : S₃) :
    tensorPow (Fin 3) g *ᵥ (fun f => doubletMap Y f s)
      = fun f => doubletMap (fun t => g * Y t * gᴴ) f s := by
  have key : ∀ (w : S₃) (π : Equiv.Perm (Fin 3)),
      tensorPow (Fin 3) g *ᵥ (fun f => doubletTerm Y (f ∘ π) w)
        = fun f => doubletTerm (fun t => g * Y t * gᴴ) (f ∘ π) w := by
    intro w π
    funext f
    have h : (fun b => doubletTerm Y b w)
        = (leviCivita ![w 0, w 1] : ℂ) • octetTensor (Y (w 2)) := rfl
    rw [tensorPow_mulVec_comp_perm g fun b => doubletTerm Y b w, h, mulVec_smul,
      tensorPow_mulVec_octetTensor hg]
    rfl
  have hsplit : (fun f => doubletMap Y f s)
      = (fun f => doubletTerm Y (f ∘ (1 : Equiv.Perm (Fin 3))) s)
        + (fun f => doubletTerm Y (f ∘ finRotate 3) (s ∘ finRotate 3))
        + fun f => doubletTerm Y (f ∘ (finRotate 3 * finRotate 3 : Equiv.Perm (Fin 3)))
          (s ∘ finRotate 3 ∘ finRotate 3) := rfl
  rw [hsplit, mulVec_add, mulVec_add, key s 1, key _ (finRotate 3),
    key _ (finRotate 3 * finRotate 3)]
  rfl

/-- `ε` of the two spin states is invariant under `SU(2)`. -/
private theorem sum_leviCivita_two {h : Matrix (Fin 2) (Fin 2) ℂ}
    (hh : h ∈ specialUnitaryGroup (Fin 2) ℂ) (x y : Fin 2) :
    ∑ u, ∑ v, h x u * h y v * (leviCivita ![u, v] : ℂ) = leviCivita ![x, y] := by
  have hd := (mem_specialUnitaryGroup_iff.1 hh).2
  rw [det_fin_two] at hd
  simp only [Fin.sum_univ_two, leviCivita_two]
  fin_cases x <;> fin_cases y <;> simp
  · ring
  · linear_combination hd
  · linear_combination -hd
  · ring

/-- `doubletMap` commutes with `SU(2)`, acting on the pair of matrices as on a spinor. -/
theorem doubletMap_mulVec_spin {h : Matrix (Fin 2) (Fin 2) ℂ}
    (hh : h ∈ specialUnitaryGroup (Fin 2) ℂ) (Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (f : F₃) :
    tensorPow (Fin 3) h *ᵥ doubletMap Y f = doubletMap (fun t => ∑ u, h t u • Y u) f := by
  funext s
  have key : ∀ (w : F₃) (π : Equiv.Perm (Fin 3)),
      (tensorPow (Fin 3) h *ᵥ fun b => doubletTerm Y w (b ∘ π)) s
        = doubletTerm (fun t => ∑ u, h t u • Y u) w (s ∘ π) := by
    intro w π
    rw [tensorPow_mulVec_comp_perm h (doubletTerm Y w), mulVec, dotProduct, sum_fin_three_words]
    have e : ∀ u v z : Fin 2, tensorPow (Fin 3) h (s ∘ π) ![u, v, z] * doubletTerm Y w ![u, v, z]
        = h (s (π 0)) u * h (s (π 1)) v * (leviCivita ![u, v] : ℂ)
          * (h (s (π 2)) z * octetTensor (Y z) w) := by
      intro u v z
      have ep : doubletTerm Y w ![u, v, z] = leviCivita ![u, v] * octetTensor (Y z) w := rfl
      rw [tensorPow_apply, Fin.prod_univ_three, ep]
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    simp only [e, ← Finset.mul_sum, ← Finset.sum_mul, sum_leviCivita_two hh]
    simp only [doubletTerm, Function.comp_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
  have hsplit : doubletMap Y f
      = (fun b => doubletTerm Y f (b ∘ (1 : Equiv.Perm (Fin 3))))
        + (fun b => doubletTerm Y (f ∘ finRotate 3) (b ∘ finRotate 3))
        + fun b => doubletTerm Y (f ∘ finRotate 3 ∘ finRotate 3)
          (b ∘ (finRotate 3 * finRotate 3 : Equiv.Perm (Fin 3))) := rfl
  rw [hsplit, mulVec_add, mulVec_add, Pi.add_apply, Pi.add_apply, key, key, key]
  rfl

/-- **No flavour singlet**: a jointly symmetric tensor that is antisymmetric in the three flavours
vanishes, because there is no antisymmetric tensor of three spins with two states. -/
theorem jointSymmetric_eq_zero_of_alt {Ψ : F₃ → S₃ → ℂ} (hΨ : Ψ ∈ jointSymmetric)
    (halt : ∀ s, (fun f => Ψ f s) ∈ altTensors (Fin 3) (Fin 3)) : Ψ = 0 := by
  funext f s
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, s i = s j ∧ i ≠ j := by
    obtain ⟨i, j, hne, h⟩ := Fintype.exists_ne_map_eq_of_card_lt s (by decide)
    exact ⟨i, j, h, hne⟩
  have hs : s ∘ Equiv.swap i j = s := by
    funext k
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hij]
    · rw [h2, hij]
    · rfl
  have h1 := hΨ (Equiv.swap i j) f s
  have h2 : Ψ (f ∘ Equiv.swap i j) s = Equiv.Perm.sign (Equiv.swap i j) * Ψ f s :=
    halt s (Equiv.swap i j) f
  rw [hs] at h1
  rw [h1, Equiv.Perm.sign_swap hne, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_one_mul] at h2
  rw [Pi.zero_apply, Pi.zero_apply]
  exact CharZero.eq_neg_self_iff.1 h2

end PhysicsMath.Mathematics
