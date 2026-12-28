module

public import PhysicsMath.ParticlePhysics.QuarkModel.MagneticMoments

/-!
# States that satisfy the postulates of the quark model

The proton with spin up satisfies both postulates, so they are consistent. Neither of them implies
the other: there are colour singlets that are not antisymmetric, and antisymmetric states that are
not colour singlets.

## Physical assumptions
Those of `Postulates`.

## Main results
- `proton_isHadronState_isPauliState`: consistency
- `exists_isHadronState_not_isPauliState`, `exists_isPauliState_not_isHadronState`: independence
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.QuarkModel

open Matrix PhysicsMath.Mathematics

/-- The proton with spin up: the labels of a quark are its colour and the pair of its flavour and
spin. -/
noncomputable def protonState (a : Fin 3 → Fin 3 × (Fin 3 × Fin 2)) : ℂ :=
  leviCivita (fun i => (a i).1)
    * spinUpBaryon .proton (fun i => (a i).2.1) fun i => (a i).2.2

theorem spinUpBaryon_proton_ne_zero : spinUpBaryon .proton ≠ 0 := by
  intro h
  have h' := spinInner_spinUpBaryon_self .proton
  have hz : spinInner (spinUpBaryon .proton) (spinUpBaryon .proton) = 0 := by
    rw [h]
    simp [spinInner]
  rw [hz] at h'
  simp [octetMatrix] at h'

/-- **The postulates are consistent**: the proton state is a colour singlet and antisymmetric. -/
theorem proton_isHadronState_isPauliState :
    IsHadronState (fun _ => false) protonState ∧ IsPauliState protonState := by
  refine (isHadronState_and_isPauliState_iff _).2
    ⟨jointEquiv.symm ⟨spinUpBaryon .proton, doubletMap_mem _⟩, (jointEquiv.symm _).2,
      fun h => spinUpBaryon_proton_ne_zero ?_, rfl⟩
  have h' : jointEquiv.symm ⟨spinUpBaryon .proton, doubletMap_mem _⟩ = 0 := Subtype.ext h
  exact congrArg Subtype.val ((LinearEquiv.map_eq_zero_iff jointEquiv.symm).1 h')

/-- **A colour singlet need not be antisymmetric.** -/
theorem exists_isHadronState_not_isPauliState :
    ∃ ψ : (Fin 3 → Fin 3 × Fin 2) → ℂ,
      IsHadronState (fun _ => false) ψ ∧ ¬IsPauliState ψ := by
  set ψ : (Fin 3 → Fin 3 × Fin 2) → ℂ := fun a =>
    leviCivita (fun i => (a i).1) * if (fun i => (a i).2) = ![0, 0, 1] then 1 else 0 with hψ
  have h1 : ψ (fun i => (i, ![0, 0, 1] i)) = 1 := by
    change (leviCivita id : ℂ) * (if ![0, 0, 1] = (![0, 0, 1] : Fin 3 → Fin 2) then 1 else 0) = 1
    simp
  refine ⟨ψ, ⟨fun h => ?_, fun b g hg => ?_⟩, fun h => ?_⟩
  · rw [h] at h1
    exact zero_ne_one h1
  · have e : (fun a : Fin 3 → Fin 3 => ψ fun i => (a i, b i))
        = (if b = ![0, 0, 1] then (1 : ℂ) else 0) • leviCivita :=
      funext fun a => mul_comm _ _
    rw [e, mulVec_smul, isSingletTensor_leviCivita g hg]
  · have h2 := h.exchange 1 2 (by decide) fun i => (i, ![0, 0, 1] i)
    have e : ψ ((fun i => (i, ![0, 0, 1] i)) ∘ Equiv.swap 1 2) = 0 := by
      have hw : ![0, 0, 1] ∘ Equiv.swap 1 2 ≠ (![0, 0, 1] : Fin 3 → Fin 2) := by decide
      change (leviCivita (id ∘ Equiv.swap (1 : Fin 3) 2) : ℂ)
        * (if ![0, 0, 1] ∘ Equiv.swap 1 2 = (![0, 0, 1] : Fin 3 → Fin 2) then 1 else 0) = 0
      rw [ite_eq_right hw, mul_zero]
    rw [e, h1] at h2
    exact one_ne_zero (neg_eq_zero.1 h2.symm)

/-- **An antisymmetric state need not be a colour singlet**: three quarks of the same colour with
three different other labels. -/
theorem exists_isPauliState_not_isHadronState :
    ∃ ψ : (Fin 3 → Fin 3 × Fin 3) → ℂ,
      IsPauliState ψ ∧ ¬IsHadronState (fun _ => false) ψ := by
  set ψ : (Fin 3 → Fin 3 × Fin 3) → ℂ :=
    fun a => (if (fun i => (a i).1) = 0 then 1 else 0) * leviCivita (fun i => (a i).2) with hψ
  refine ⟨ψ, ⟨fun i j hij a => ?_⟩, fun h => ?_⟩
  · have hc : (fun k => (a k).1) ∘ Equiv.swap i j = 0 ↔ (fun k => (a k).1) = 0 := by
      refine ⟨fun h => funext fun k => ?_, fun h => by rw [h]; rfl⟩
      simpa using congrFun h (Equiv.swap i j k)
    change (if (fun k => (a k).1) ∘ Equiv.swap i j = 0 then (1 : ℂ) else 0)
      * leviCivita ((fun k => (a k).2) ∘ Equiv.swap i j) = _
    rw [leviCivita_comp_perm, Equiv.Perm.sign_swap hij]
    simp only [hc, hψ]
    simp
  · have h' := h.baryon_colour 0 id
    have e1 : ψ (fun i => ((0 : Fin 3 → Fin 3) i, id i)) = 1 := by
      change (if (0 : Fin 3 → Fin 3) = 0 then (1 : ℂ) else 0) * leviCivita id = 1
      simp
    have e2 : (leviCivita (0 : Fin 3 → Fin 3) : ℂ) = 0 := by
      rw [eq_vec_three (0 : Fin 3 → Fin 3), leviCivita_three]
      simp
    rw [e1, e2, mul_zero] at h'
    exact one_ne_zero h'

end PhysicsMath.ParticlePhysics.QuarkModel
