module

public import PhysicsMath.Mathematics.ColourDecompositions
public import PhysicsMath.ParticlePhysics.Anomalies.Charge
public import PhysicsMath.ParticlePhysics.QuarkModel.Postulates
public import PhysicsMath.ParticlePhysics.QuarkModel.Quarks

/-!
# Which combinations of quarks occur as hadrons

The centre `ℤ/n` of `SU(n)` shows that a colour singlet of `q` quarks and `p` antiquarks needs
`n ∣ q - p`, and such singlets exist. With three colours there are no free quarks and no diquarks,
and every hadron has an integer electric charge and an integer baryon number. The colour state of a
quark and an antiquark, and that of three quarks, is unique.

## Physical assumptions
Observed hadrons are colour singlets (`IsHadronState`, see `Postulates`). The charges of the quarks
are inputs.

## Main results
- `IsHadronState.card_dvd`, `exists_isHadronState_iff`: the possible contents
- `not_isHadronState_of_card`: no hadron consists of one or two quarks
- `IsHadronState.exists_int_charge`, `IsHadronState.exists_int_baryonNumber`
- `exists_int_charge_of_anomalyFree`: the same from anomaly cancellation
- `IsHadronState.meson_colour`, `IsHadronState.baryon_colour`: the colour state is `δ`, or `ε`

## References
- M. Y. Han, Y. Nambu, *Three-triplet model with double SU(3) symmetry*, Phys. Rev. 139, B1006
  (1965)
- M. Gell-Mann, *A schematic model of baryons and mesons*, Phys. Lett. 8, 214 (1964)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.QuarkModel

open PhysicsMath.Mathematics PhysicsMath.ParticlePhysics.Anomalies

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
variable {σ : ι → Bool} {ψ : (ι → α × β) → ℂ}

/-- A hadron state has a nonzero colour tensor for some value of the other labels. -/
theorem IsHadronState.exists_colour_ne_zero (h : IsHadronState σ ψ) :
    ∃ b : ι → β, (fun a : ι → α => ψ fun i => (a i, b i)) ≠ 0 := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 h.ne_zero
  exact ⟨fun i => (c i).2, Function.ne_iff.2 ⟨fun i => (c i).1, hc⟩⟩

/-- **A hadron of `q` quarks and `p` antiquarks needs `n ∣ q - p`.** -/
theorem IsHadronState.card_dvd [Nonempty α] (h : IsHadronState σ ψ) :
    (Fintype.card α : ℤ) ∣ ∑ i, kindSign (σ i) := by
  obtain ⟨b, hb⟩ := h.exists_colour_ne_zero
  exact (h.singlet b).card_dvd hb

/-- **Exactly the contents with `n ∣ q - p` admit a colour singlet.** -/
theorem exists_isHadronState_iff [Nonempty α] [Nonempty β] (σ : ι → Bool) :
    (∃ ψ : (ι → α × β) → ℂ, IsHadronState σ ψ)
      ↔ (Fintype.card α : ℤ) ∣ ∑ i, kindSign (σ i) := by
  refine ⟨fun ⟨_, h⟩ => h.card_dvd, fun h => ?_⟩
  obtain ⟨T, hT0, hT⟩ := (exists_isSingletTensor_iff_dvd σ).2 h
  refine ⟨fun c => T fun i => (c i).1, ?_, fun _ => hT⟩
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hT0
  obtain ⟨y⟩ := ‹Nonempty β›
  exact Function.ne_iff.2 ⟨fun i => (a i, y), ha⟩

/-- **No free quarks and no diquarks**: with three colours no hadron consists of one or of two
quarks. -/
theorem not_isHadronState_of_card (hα : Fintype.card α = 3)
    (hι : Fintype.card ι = 1 ∨ Fintype.card ι = 2) (ψ : (ι → α × β) → ℂ) :
    ¬IsHadronState (fun _ => false) ψ := by
  intro h
  have : Nonempty α := Fintype.card_pos_iff.1 (hα ▸ Nat.succ_pos _)
  have h' := h.card_dvd
  rw [hα] at h'
  simp only [kindSign, Bool.false_eq_true, ite_false, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h'
  omega

/-- **Every hadron has an integer baryon number.** -/
theorem IsHadronState.exists_int_baryonNumber (hα : Fintype.card α = 3)
    (h : IsHadronState σ ψ) : ∃ z : ℤ, baryonNumber σ = z := by
  have : Nonempty α := Fintype.card_pos_iff.1 (hα ▸ Nat.succ_pos _)
  obtain ⟨k, hk⟩ := h.card_dvd
  refine ⟨k, ?_⟩
  rw [baryonNumber, hk, hα]
  push_cast
  ring

/-- **Every hadron has an integer electric charge**, for any kinds of quarks whose charges are
`2/3` up to integers. -/
theorem IsHadronState.exists_int_charge {F : Type*} (hα : Fintype.card α = 3)
    (h : IsHadronState σ ψ) {Q : F → ℝ} (hQ : ∀ x, ∃ m : ℤ, Q x = 2 / 3 + m) (f : ι → F) :
    ∃ z : ℤ, ∑ i, kindSign (σ i) * Q (f i) = z := by
  have : Nonempty α := Fintype.card_pos_iff.1 (hα ▸ Nat.succ_pos _)
  obtain ⟨k, hk⟩ := h.card_dvd
  rw [hα] at hk
  choose m hm using hQ
  refine ⟨2 * k + ∑ i, kindSign (σ i) * m (f i), ?_⟩
  have hk' : ∑ i, (kindSign (σ i) : ℝ) = 3 * k := by exact_mod_cast hk
  simp only [hm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hk']
  push_cast
  ring

/-- The light quarks: every hadron made of `u`, `d`, `s` has an integer charge. -/
theorem IsHadronState.exists_int_charge_light (hα : Fintype.card α = 3)
    (h : IsHadronState σ ψ) (f : ι → Fin 3) :
    ∃ z : ℤ, hadronSum σ quarkCharge f = z :=
  h.exists_int_charge hα exists_quarkCharge_eq f

/-- **Charge quantization of hadrons from anomaly cancellation**: in an anomaly-free generation
whose Higgs field gives all fermions masses, every colour singlet of its up and down quarks has an
integer charge. `f i` says that `i` is of up type. -/
theorem exists_int_charge_of_anomalyFree {hyp : Hypercharges} {yH : ℝ}
    (hcubic : ∀ X, Matrix.trace (smRep 3 hyp X ^ 3) = 0) (hY : IsYukawaCharged hyp yH)
    (hH : yH ≠ 0) (hα : Fintype.card α = 3) (h : IsHadronState σ ψ) (f : ι → Bool) :
    ∃ z : ℤ, ∑ i, kindSign (σ i)
      * electricCharge yH (if f i then 1 / 2 else -(1 / 2)) hyp.q = z := by
  have hc := charges (by norm_num) hcubic hY hH
  refine h.exists_int_charge hα
    (Q := fun u : Bool => electricCharge yH (if u then 1 / 2 else -(1 / 2)) hyp.q) (fun u => ?_) f
  cases u
  · refine ⟨-1, ?_⟩
    rw [ite_eq_right Bool.false_ne_true, hc.down]
    push_cast
    ring
  · refine ⟨0, ?_⟩
    rw [ite_eq_left rfl, hc.up]
    push_cast
    ring

/-- **The colour state of a meson is unique**: `δ`, times a function of the other labels. -/
theorem IsHadronState.meson_colour {ψ : (Unit ⊕ Unit → α × β) → ℂ}
    (h : IsHadronState (Sum.elim (fun _ => false) fun _ => true) ψ) (x₀ : α)
    (a : Unit ⊕ Unit → α) (b : Unit ⊕ Unit → β) :
    ψ (fun i => (a i, b i)) = ψ (fun i => (x₀, b i)) * kroneckerTensor a :=
  congrFun ((h.singlet b).eq_smul_kroneckerTensor x₀) a

/-- **The colour state of a baryon is unique and antisymmetric**: `ε`, times a function of the
other labels. -/
theorem IsHadronState.baryon_colour {ψ : (α → α × β) → ℂ}
    (h : IsHadronState (fun _ => false) ψ) (a : α → α) (b : α → β) :
    ψ (fun i => (a i, b i)) = ψ (fun i => (i, b i)) * leviCivita a :=
  congrFun (h.singlet b).eq_smul_leviCivita a

end PhysicsMath.ParticlePhysics.QuarkModel
