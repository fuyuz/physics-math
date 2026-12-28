module

public import PhysicsMath.Mathematics.DefiningSU
public import PhysicsMath.Mathematics.SpinFlavourTensors
public import PhysicsMath.ParticlePhysics.QuarkModel.Colour

/-!
# The ground state baryons

The colour state of three quarks is the antisymmetric `ε`, so the Pauli principle makes the rest of
the state symmetric. For three quarks in the same orbital state the spin and flavour state is
therefore symmetric, and the `56` symmetric states of six spin–flavour states are the decuplet with
spin `3/2` and the octet with spin `1/2`: `56 = 10 · 4 + 8 · 2`.

## Physical assumptions
Hadrons are colour singlets and states of quarks are antisymmetric (`Postulates`). That the three
quarks of a ground state baryon share one orbital state is an assumption about the state, stated
as a hypothesis where it is used; it is not derived from any dynamics. Spin is described by two
states of each quark, as in the non-relativistic model.

## Main results
- `isHadronState_and_isPauliState_iff`: a baryon state is `ε` times a symmetric state
- `mem_symmetricTensors_mul_prod_iff`: a common orbital factor does not change the symmetry
- `finrank_jointSymmetric`, `finrank_doublySymmetric`, `finrank_doublet`: `56 = 40 + 16`
- `existsUnique_baryon_decomposition`: decuplet with spin `3/2` plus octet with spin `1/2`
- `mem_doublySymmetric_of_spin_symmetric`: there is no octet with spin `3/2`; that there is no
  flavour singlet is `jointSymmetric_eq_zero_of_alt`
- `IsPauliState.apply_const`: without colour the Pauli principle forbids `u↑u↑u↑`
- `exists_antisymmetric_singlet_iff`: three quarks have an antisymmetric singlet iff `n = 3`

## References
- O. W. Greenberg, *Spin and unitary-spin independence in a paraquark model of baryons and
  mesons*, Phys. Rev. Lett. 13, 598 (1964)
- F. Gürsey, L. A. Radicati, *Spin and unitary spin independence of strong interactions*,
  Phys. Rev. Lett. 13, 173 (1964)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.QuarkModel

open Matrix PhysicsMath.Mathematics

/-! ### Colour times a symmetric state -/

section Factorization

variable {β : Type*}

/-- **A baryon state is the antisymmetric colour state times a symmetric state of the other
labels**, and every such product is a colour singlet that obeys the Pauli principle. -/
theorem isHadronState_and_isPauliState_iff (ψ : (Fin 3 → Fin 3 × β) → ℂ) :
    (IsHadronState (fun _ => false) ψ ∧ IsPauliState ψ)
      ↔ ∃ χ ∈ symmetricTensors (Fin 3) β, χ ≠ 0
        ∧ ψ = fun a => leviCivita (fun i => (a i).1) * χ fun i => (a i).2 := by
  have hanti : ∀ (c : Fin 3 → Fin 3) i j, i ≠ j →
      (leviCivita (c ∘ Equiv.swap i j) : ℂ) = -leviCivita c := by
    intro c i j hij
    rw [leviCivita_comp_perm, Equiv.Perm.sign_swap hij]
    simp
  constructor
  · rintro ⟨hh, hp⟩
    set χ : (Fin 3 → β) → ℂ := fun b => ψ fun i => (i, b i) with hχ
    have hψ : ψ = fun a => leviCivita (fun i => (a i).1) * χ fun i => (a i).2 := by
      funext a
      rw [mul_comm]
      exact hh.baryon_colour (fun i => (a i).1) fun i => (a i).2
    have hswap : ∀ i j, i ≠ j → ∀ b, χ (b ∘ Equiv.swap i j) = χ b := by
      intro i j hij b
      have h := hp.exchange i j hij fun k => (k, b k)
      have e : ψ ((fun k => (k, b k)) ∘ Equiv.swap i j)
          = -χ (b ∘ Equiv.swap i j) := by
        rw [congrFun hψ]
        change leviCivita (id ∘ Equiv.swap i j) * χ (b ∘ Equiv.swap i j) = _
        rw [hanti id i j hij, leviCivita_id, neg_one_mul]
      rw [e, neg_inj] at h
      exact h
    refine ⟨χ, fun π => ?_, fun h0 => hh.ne_zero ?_, hψ⟩
    · induction π using Equiv.Perm.swap_induction_on' with
      | one => exact fun _ => rfl
      | mul_swap π i j hij ih =>
        intro b
        rw [Equiv.Perm.coe_mul, ← Function.comp_assoc, hswap i j hij, ih]
    · rw [hψ, h0]
      exact funext fun a => mul_zero _
  · rintro ⟨χ, hχ, hχ0, rfl⟩
    refine ⟨⟨?_, fun b g hg => ?_⟩, ⟨fun i j hij a => ?_⟩⟩
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 hχ0
      exact Function.ne_iff.2 ⟨fun i => (i, b i), mul_ne_zero
        (by change (leviCivita id : ℂ) ≠ 0; simp) hb⟩
    · have h : (fun a : Fin 3 → Fin 3 => (leviCivita a : ℂ) * χ b) = χ b • leviCivita :=
        funext fun a => mul_comm _ _
      change _ *ᵥ (fun a => (leviCivita a : ℂ) * χ b) = fun a => (leviCivita a : ℂ) * χ b
      rw [h, mulVec_smul, isSingletTensor_leviCivita g hg]
    · change leviCivita ((fun k => (a k).1) ∘ Equiv.swap i j)
          * χ ((fun k => (a k).2) ∘ Equiv.swap i j) = _
      rw [hanti _ i j hij, hχ, neg_mul]

/-- **A common orbital state does not change the symmetry**: if each quark has the orbital wave
function `φ ≠ 0`, the state is symmetric exactly if its spin–flavour factor is. -/
theorem mem_symmetricTensors_mul_prod_iff {X : Type*} (χ : (Fin 3 → β) → ℂ) {φ : X → ℂ}
    (hφ : φ ≠ 0) :
    (fun a : Fin 3 → β × X => χ (fun i => (a i).1) * ∏ i, φ (a i).2)
        ∈ symmetricTensors (Fin 3) (β × X) ↔ χ ∈ symmetricTensors (Fin 3) β := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hφ
  have hprod : ∀ (π : Equiv.Perm (Fin 3)) (o : Fin 3 → X),
      ∏ i, φ (o (π i)) = ∏ i, φ (o i) := fun π o => Equiv.prod_comp π fun i => φ (o i)
  constructor
  · intro h π b
    have h' := h π fun i => (b i, x)
    simp only [Function.comp_apply] at h'
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => hx) h'
  · intro h π a
    simp only [Function.comp_apply, hprod π fun i => (a i).2]
    congr 1
    exact h π fun i => (a i).1

end Factorization

/-! ### Spin and flavour -/

/-- A spin–flavour state of three quarks as a function of the word of flavours and the word of
spins. -/
def jointEquiv : symmetricTensors (Fin 3) (Fin 3 × Fin 2) ≃ₗ[ℂ] jointSymmetric where
  toFun T := ⟨fun f s => (T : (Fin 3 → Fin 3 × Fin 2) → ℂ) fun i => (f i, s i),
    fun π f s => T.2 π fun i => (f i, s i)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun Ψ := ⟨fun a => (Ψ : (Fin 3 → Fin 3) → (Fin 3 → Fin 2) → ℂ) (fun i => (a i).1)
    fun i => (a i).2, fun π a => Ψ.2 π (fun i => (a i).1) fun i => (a i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Three quarks in one orbital state have `56` spin–flavour states.** -/
theorem finrank_jointSymmetric : Module.finrank ℂ jointSymmetric = 56 := by
  rw [← jointEquiv.finrank_eq, finrank_symmetricTensors, Sym.card_sym_eq_choose]
  rfl

/-- The octet with spin `1/2` has `8 · 2 = 16` states. -/
theorem finrank_doublet : Module.finrank ℂ (traceDoublet.map doubletMap) = 16 := by
  let e : traceDoublet ≃ₗ[ℂ] (Fin 2 → tracelessMatrices (Fin 3)) :=
    { toFun := fun Y t => ⟨(Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) t, Y.2 t (Set.mem_univ t)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun Z => ⟨fun t => (Z t : Matrix (Fin 3) (Fin 3) ℂ), fun t _ => (Z t).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hinj : Function.Injective (doubletMap.domRestrict traceDoublet) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun Y h => Subtype.ext (doubletMap_injOn Y.2 h)
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj hinj, e.finrank_eq,
    Module.finrank_pi_fintype, Fin.sum_univ_two, finrank_tracelessMatrices, Fintype.card_fin]
  rfl

theorem doublet_le_jointSymmetric : traceDoublet.map doubletMap ≤ jointSymmetric := by
  rintro _ ⟨Y, -, rfl⟩
  exact doubletMap_mem Y

/-- The decuplet with spin `3/2` has `10 · 4 = 40` states. -/
theorem finrank_doublySymmetric : Module.finrank ℂ doublySymmetric = 40 := by
  have hsup : doublySymmetric ⊔ traceDoublet.map doubletMap = jointSymmetric := by
    refine le_antisymm (sup_le doublySymmetric_le_jointSymmetric doublet_le_jointSymmetric)
      fun Ψ hΨ => ?_
    obtain ⟨Q, hQ, Y, hY, rfl⟩ := exists_jointSymmetric_decomposition hΨ
    exact Submodule.add_mem_sup hQ (Submodule.mem_map_of_mem hY)
  have hinf : doublySymmetric ⊓ traceDoublet.map doubletMap = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro Q ⟨hQ, Y, hY, rfl⟩
    have h := doublySymmetric_add_doubletMap_eq_zero (Submodule.neg_mem _ hQ) hY
      (neg_add_cancel _)
    exact neg_eq_zero.1 h.1
  have : FiniteDimensional ℂ doublySymmetric := inferInstance
  have h := Submodule.finrank_sup_add_finrank_inf_eq doublySymmetric
    (traceDoublet.map doubletMap)
  rw [hsup, hinf, finrank_bot, finrank_jointSymmetric, finrank_doublet] at h
  omega

/-- **The ground state baryons are the decuplet with spin `3/2` and the octet with spin `1/2`, and
nothing else**: every symmetric spin–flavour state is in exactly one way the sum of a state that
is symmetric in flavour and in spin separately and of a state made from a pair of traceless
flavour matrices. -/
theorem existsUnique_baryon_decomposition {Ψ : (Fin 3 → Fin 3) → (Fin 3 → Fin 2) → ℂ}
    (hΨ : Ψ ∈ jointSymmetric) :
    ∃! p : doublySymmetric × traceDoublet, Ψ = (p.1 : _) + doubletMap p.2 := by
  obtain ⟨Q, hQ, Y, hY, h⟩ := exists_jointSymmetric_decomposition hΨ
  refine ⟨(⟨Q, hQ⟩, ⟨Y, hY⟩), h, fun p hp => ?_⟩
  have h0 : ((p.1 : (Fin 3 → Fin 3) → (Fin 3 → Fin 2) → ℂ) - Q)
      + doubletMap ((p.2 : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) - Y) = 0 := by
    have h' : (p.1 : (Fin 3 → Fin 3) → (Fin 3 → Fin 2) → ℂ) + doubletMap p.2
        = Q + doubletMap Y := hp.symm.trans h
    rw [map_sub]
    linear_combination (norm := abel) h'
  have h1 := doublySymmetric_add_doubletMap_eq_zero (sub_mem p.1.2 hQ) (sub_mem p.2.2 hY) h0
  exact Prod.ext (Subtype.ext (sub_eq_zero.1 h1.1)) (Subtype.ext (sub_eq_zero.1 h1.2))

/-- **No spin `3/2` octet**: a symmetric spin–flavour state that is symmetric in the spins is
also symmetric in the flavours, so spin `3/2` comes only with the decuplet. -/
theorem mem_doublySymmetric_of_spin_symmetric {Ψ : (Fin 3 → Fin 3) → (Fin 3 → Fin 2) → ℂ}
    (h : Ψ ∈ jointSymmetric)
    (hs : ∀ (π : Equiv.Perm (Fin 3)) f s, Ψ f (s ∘ π) = Ψ f s) : Ψ ∈ doublySymmetric := by
  refine ⟨fun π f s => ?_, hs⟩
  have e : (s ∘ π.symm) ∘ π = s := funext fun i => by simp
  have h' := h π f (s ∘ π.symm)
  rw [e] at h'
  rw [h', hs π.symm]

/-! ### The `Δ⁺⁺` and the number of colours -/

/-- **The Pauli principle forbids three quarks in one and the same state**: without a further
label such as colour there is no `u↑u↑u↑`. -/
theorem IsPauliState.apply_const {β : Type*} {ψ : (Fin 3 → β) → ℂ} (h : IsPauliState ψ) (q : β) :
    ψ (fun _ => q) = 0 :=
  CharZero.eq_neg_self_iff.1 (h.exchange 0 1 (by decide) fun _ => q)

/-- **Three quarks have an antisymmetric colour singlet exactly if there are three colours.** -/
theorem exists_antisymmetric_singlet_iff (α : Type*) [Fintype α] [DecidableEq α] :
    (∃ T : (Fin 3 → α) → ℂ, T ≠ 0 ∧ IsSingletTensor (fun _ => false) T ∧ IsPauliState T)
      ↔ Fintype.card α = 3 := by
  constructor
  · rintro ⟨T, h0, hs, hp⟩
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h0
    have : Nonempty α := ⟨a 0⟩
    have hdvd := hs.card_dvd h0
    simp only [kindSign, Bool.false_eq_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at hdvd
    have h3 : Fintype.card α ∣ 3 := by exact_mod_cast hdvd
    rcases (Nat.dvd_prime Nat.prime_three).1 h3 with h1 | h3
    swap
    · exact h3
    obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.1 h1
    have hc : a = fun _ => x := funext fun i => hx (a i)
    exact absurd (hc ▸ hp.apply_const x) ha
  · intro h
    let e : Fin 3 ≃ α := (Fintype.equivFinOfCardEq h).symm
    refine ⟨fun a => leviCivita (a ∘ e.symm), Function.ne_iff.2 ⟨e, ?_⟩,
      isSingletTensor_leviCivita.reindex e.symm, ⟨fun i j hij a => ?_⟩⟩
    · rw [e.self_comp_symm]
      simp
    · have hs : (a ∘ Equiv.swap i j) ∘ e.symm = (a ∘ e.symm) ∘ Equiv.swap (e i) (e j) := by
        funext x
        simp only [Function.comp_apply]
        rw [← e.symm.injective.swap_apply, e.symm_apply_apply, e.symm_apply_apply]
      rw [hs, leviCivita_comp_perm, Equiv.Perm.sign_swap (e.injective.ne hij)]
      simp

end PhysicsMath.ParticlePhysics.QuarkModel
