module

public import PhysicsMath.CondensedMatter.WeylSemimetals.LandauLevels
public import PhysicsMath.Mathematics.LadderKernels

/-!
# The zero level of a rhombohedral stack of graphene layers in a magnetic field

One layer near a valley in a magnetic field is `v σ·(p - qA)`: on the torus with `N` flux quanta
its two components are coupled by `c a` and `c a†`, `c² = 2ħqBv²`. In a stack of `J` layers with
rhombohedral stacking the site `B` of each layer is coupled to the site `A` of the next one with the
amplitude `γ`. **The level of energy zero has exactly `J N` states**: they are given by the
solutions of `a^J A = 0` for the amplitude on the first site.

## Physical assumptions
Non-interacting electrons near one valley, hopping between the layers only between the sites `B_j`
and `A_{j+1}`, no voltage between the layers, a uniform magnetic field with `qB > 0`, no Zeeman
term; the states are smooth functions on the torus of `QuantumHall/TorusLevels.lean`. The
Hamiltonian is an input.

## Main definitions
- `stackOperator a b c γ J`: the block matrix of the stack
- `layerCoupling p v`: `c = v √(2ħqB)`
- `stackHamiltonian p v γ J L₁ L₂ θ₁ θ₂`

## Main results
- `nonempty_ker_stackOperator_equiv`
- `finrank_ker_stackHamiltonian`: **`J N` states of energy zero**

## Not covered
Other stackings, a voltage between the layers, trigonal warping.

## References
- H. Min, B. Sahu, S. K. Banerjee, A. H. MacDonald, *Ab initio theory of gate induced gaps in
  graphene bilayers*, Phys. Rev. B **75**, 155115 (2007)
- E. McCann, V. I. Fal'ko, *Landau-Level Degeneracy and Quantum Hall Effect in a Graphite Bilayer*,
  Phys. Rev. Lett. **96**, 086805 (2006)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.GrapheneLayers

open Complex Module
open PhysicsMath.CondensedMatter.QuantumHall PhysicsMath.CondensedMatter.WeylSemimetals
open PhysicsMath.Mathematics
open scoped Real

/-! ### The stack -/

section Stack

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The amplitudes on the layer number `n`, zero outside the stack. -/
def layer (J n : ℕ) : (Fin J → V × V) →ₗ[ℂ] V × V :=
  if h : n < J then LinearMap.proj ⟨n, h⟩ else 0

/-- The Hamiltonian of a stack: `(A_j, B_j) ↦ (c b B_j + γ B_{j-1}, c a A_j + γ A_{j+1})`. -/
def stackOperator (a b : Module.End ℂ V) (c γ : ℂ) (J : ℕ) : Module.End ℂ (Fin J → V × V) :=
  LinearMap.pi fun j =>
    (c • (b ∘ₗ LinearMap.snd ℂ V V ∘ₗ LinearMap.proj j)
        + γ • (if (j : ℕ) = 0 then 0 else LinearMap.snd ℂ V V ∘ₗ layer J (j - 1))).prod
      (c • (a ∘ₗ LinearMap.fst ℂ V V ∘ₗ LinearMap.proj j)
        + γ • (LinearMap.fst ℂ V V ∘ₗ layer J (j + 1)))

variable (a b : Module.End ℂ V) (c γ : ℂ) {J : ℕ}

theorem stackOperator_apply_fst (ψ : Fin J → V × V) (j : Fin J) :
    (stackOperator a b c γ J ψ j).1
      = c • b (ψ j).2 + γ • (if (j : ℕ) = 0 then 0 else (layer J (j - 1) ψ).2) := by
  by_cases h : (j : ℕ) = 0 <;> simp [stackOperator, h]

theorem stackOperator_apply_snd (ψ : Fin J → V × V) (j : Fin J) :
    (stackOperator a b c γ J ψ j).2 = c • a (ψ j).1 + γ • (layer J (j + 1) ψ).1 := rfl

theorem layer_of_lt {n : ℕ} (h : n < J) (ψ : Fin J → V × V) : layer J n ψ = ψ ⟨n, h⟩ := by
  rw [layer, dite_eq_left h]
  rfl

theorem layer_of_le {n : ℕ} (h : J ≤ n) (ψ : Fin J → V × V) : layer J n ψ = 0 := by
  rw [layer, dite_eq_right (not_lt.2 h)]
  rfl

variable {a b c γ}

/-- The states of energy zero live on the sites `A`, with `c a A_j + γ A_{j+1} = 0`. -/
theorem stackOperator_eq_zero_iff (hb : Function.Injective b) (hc : c ≠ 0) (ψ : Fin J → V × V) :
    stackOperator a b c γ J ψ = 0 ↔
      (∀ j, (ψ j).2 = 0) ∧ ∀ j : Fin J, c • a (ψ j).1 + γ • (layer J (j + 1) ψ).1 = 0 := by
  have prev : (∀ j, (ψ j).2 = 0) → ∀ n, (layer J n ψ).2 = 0 := fun h n => by
    rcases lt_or_ge n J with hn | hn
    · rw [layer_of_lt hn, h]
    · rw [layer_of_le hn, Prod.snd_zero]
  constructor
  · intro h
    have h1 : ∀ j : Fin J, c • b (ψ j).2
        + γ • (if (j : ℕ) = 0 then 0 else (layer J (j - 1) ψ).2) = 0 := fun j => by
      rw [← stackOperator_apply_fst a, h]
      rfl
    have h2 : ∀ j : Fin J, c • a (ψ j).1 + γ • (layer J (j + 1) ψ).1 = 0 := fun j => by
      rw [← stackOperator_apply_snd a b, h]
      rfl
    have B : ∀ n (hn : n < J), (ψ ⟨n, hn⟩).2 = 0 := by
      intro n
      induction n with
      | zero =>
        intro hn
        have := h1 ⟨0, hn⟩
        simp only [↓reduceIte, smul_zero, add_zero] at this
        exact hb (((smul_eq_zero.1 this).resolve_left hc).trans (map_zero b).symm)
      | succ n ih =>
        intro hn
        have := h1 ⟨n + 1, hn⟩
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at this
        rw [layer_of_lt (Nat.lt_of_succ_lt hn), ih, smul_zero, add_zero] at this
        exact hb (((smul_eq_zero.1 this).resolve_left hc).trans (map_zero b).symm)
    exact ⟨fun j => B j j.2, h2⟩
  · rintro ⟨hB, hA⟩
    funext j
    refine Prod.ext ?_ ?_
    · rw [stackOperator_apply_fst, hB, map_zero, smul_zero, zero_add, prev hB, ite_self,
        smul_zero]
      rfl
    · rw [stackOperator_apply_snd]
      exact hA j

/-- **The states of energy zero of the stack are the solutions of `a^J A_0 = 0`.** -/
theorem nonempty_ker_stackOperator_equiv (hb : Function.Injective b) (hc : c ≠ 0) (hγ : γ ≠ 0)
    (J : ℕ) :
    Nonempty (LinearMap.ker (stackOperator a b c γ J) ≃ₗ[ℂ] LinearMap.ker (a ^ J)) := by
  rcases Nat.eq_zero_or_pos J with rfl | hJ
  · have : Subsingleton (LinearMap.ker (a ^ 0)) := by
      rw [pow_zero, Module.End.one_eq_id, LinearMap.ker_id]
      infer_instance
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩
  set t : ℂ := -c / γ with ht
  have t0 : t ≠ 0 := div_ne_zero (neg_ne_zero.2 hc) hγ
  set f : V →ₗ[ℂ] (Fin J → V × V) :=
    LinearMap.pi fun j => (t ^ (j : ℕ) • (a ^ (j : ℕ) : Module.End ℂ V)).prod 0 with hf
  have fA : ∀ x (j : Fin J), (f x j).1 = t ^ (j : ℕ) • (a ^ (j : ℕ)) x := fun _ _ => rfl
  have fB : ∀ x (j : Fin J), (f x j).2 = 0 := fun _ _ => rfl
  have step : ∀ (y z : V), c • a y + γ • z = 0 ↔ z = t • a y := fun y z => by
    constructor
    · intro h
      refine smul_right_injective V hγ ?_
      change γ • z = γ • (t • a y)
      rw [smul_smul, ht, mul_div_cancel₀ _ hγ, neg_smul]
      exact eq_neg_of_add_eq_zero_right h
    · intro h
      rw [h, smul_smul, ht, mul_div_cancel₀ _ hγ, neg_smul, add_neg_cancel]
  have next : ∀ (x : V) (j : Fin J), x ∈ LinearMap.ker (a ^ J) →
      (layer J (j + 1) (f x)).1 = t • a (f x j).1 := by
    intro x j hx
    have e : t • a (f x j).1 = t ^ ((j : ℕ) + 1) • (a ^ ((j : ℕ) + 1)) x := by
      rw [fA, map_smul, smul_smul, ← pow_succ', pow_succ' a, mul_apply_eq_comp]
    rcases lt_or_ge ((j : ℕ) + 1) J with h | h
    · rw [layer_of_lt h, fA, e]
    · have last : (j : ℕ) + 1 = J := le_antisymm j.2 h
      rw [layer_of_le h, Prod.fst_zero, e, last, LinearMap.mem_ker.1 hx, smul_zero]
  have maps : ∀ x ∈ LinearMap.ker (a ^ J), f x ∈ LinearMap.ker (stackOperator a b c γ J) := by
    intro x hx
    rw [LinearMap.mem_ker, stackOperator_eq_zero_iff hb hc]
    exact ⟨fB x, fun j => (step _ _).2 (next x j hx)⟩
  refine ⟨(LinearEquiv.ofBijective (f.restrict maps) ⟨?_, ?_⟩).symm⟩
  · intro x y h
    have := congrArg (fun z => (z.1 ⟨0, hJ⟩).1) h
    change (f x.1 ⟨0, hJ⟩).1 = (f y.1 ⟨0, hJ⟩).1 at this
    rw [fA, fA] at this
    exact Subtype.ext (by simpa using this)
  · rintro ⟨ψ, hψ⟩
    obtain ⟨hB, hA⟩ := (stackOperator_eq_zero_iff hb hc ψ).1 (LinearMap.mem_ker.1 hψ)
    have sol : ∀ n (hn : n < J), (ψ ⟨n, hn⟩).1 = t ^ n • (a ^ n) (ψ ⟨0, hJ⟩).1 := by
      intro n
      induction n with
      | zero => exact fun _ => by rw [pow_zero, pow_zero, one_smul, one_apply_eq_self]
      | succ n ih =>
        intro hn
        have h := (step _ _).1 (hA ⟨n, Nat.lt_of_succ_lt hn⟩)
        rw [layer_of_lt hn] at h
        rw [h, ih, map_smul, smul_smul, ← pow_succ', pow_succ' a, mul_apply_eq_comp]
    have top : (ψ ⟨0, hJ⟩).1 ∈ LinearMap.ker (a ^ J) := by
      obtain ⟨m, rfl⟩ : ∃ m, J = m + 1 := ⟨J - 1, by omega⟩
      have h := (step _ _).1 (hA ⟨m, Nat.lt_succ_self m⟩)
      rw [layer_of_le le_rfl, Prod.fst_zero, sol, map_smul, smul_smul, ← pow_succ',
        ← mul_apply_eq_comp, ← pow_succ'] at h
      exact (smul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ t0)
    refine ⟨⟨_, top⟩, Subtype.ext (funext fun j => Prod.ext ?_ ?_)⟩
    · exact (sol j j.2).symm
    · exact (hB j).symm

end Stack

/-! ### On the torus -/

variable (p : ChargedParticle) (v γ : ℝ)

/-- The coupling `c = v √(2ħqB)`. -/
noncomputable def layerCoupling : ℝ := v * coupling p

/-- **The stack of `J` layers in a magnetic field.** -/
noncomputable def stackHamiltonian (J : ℕ) (L₁ L₂ θ₁ θ₂ : ℝ) :
    Module.End ℂ (Fin J → torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂) :=
  stackOperator (V := torusStates p L₁ L₂ θ₁ θ₂) (torusLower p L₁ L₂ θ₁ θ₂)
    (torusRaise p L₁ L₂ θ₁ θ₂) (layerCoupling p v) γ J

variable {p v γ} {L₁ L₂ θ₁ θ₂ : ℝ} {N : ℕ}

/-- The coupling does not vanish. -/
theorem layerCoupling_ne_zero (hv : v ≠ 0) : (layerCoupling p v : ℂ) ≠ 0 :=
  ofReal_ne_zero.2 (mul_ne_zero hv (coupling_pos p).ne')

/-- `a a† = a† a + 1` on the torus. -/
theorem ladder_torus : torusLower p L₁ L₂ θ₁ θ₂ * torusRaise p L₁ L₂ θ₁ θ₂
    = torusRaise p L₁ L₂ θ₁ θ₂ * torusLower p L₁ L₂ θ₁ θ₂ + 1 := by
  refine LinearMap.ext fun w => ?_
  rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp, one_apply_eq_self]
  linear_combination (norm := module) torusLower_torusRaise p L₁ L₂ θ₁ θ₂ w

/-- `a a† w = a† a w + w`. -/
theorem lower_raise_apply (w : torusStates p L₁ L₂ θ₁ θ₂) :
    torusLower p L₁ L₂ θ₁ θ₂ (torusRaise p L₁ L₂ θ₁ θ₂ w)
      = torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ w) + w :=
  LinearMap.congr_fun ladder_torus w

/-- `a†` kills no state. -/
theorem torusRaise_injective (h₁ : 0 < L₁) (h₂ : 0 < L₂) :
    Function.Injective (torusRaise p L₁ L₂ θ₁ θ₂) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  by_contra h0
  have h : torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ w) = (-1 : ℂ) • w := by
    have e := lower_raise_apply w
    rw [hw, map_zero] at e
    linear_combination (norm := module) -(1 : ℂ) • e
  have := torus_number_nonneg h₁ h₂ (-1) w h0 h
  norm_num at this

/-- A torus of positive area is pierced by at least one flux quantum. -/
theorem pos_of_flux (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) : 0 < N := by
  refine Nat.pos_of_ne_zero fun h => ?_
  rw [h, Nat.cast_zero, mul_zero, zero_mul] at hflux
  exact (mul_pos h₁ h₂).ne' hflux

/-- **The level of energy zero of `J` layers has `J N` states.** -/
theorem finrank_ker_stackHamiltonian (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (hv : v ≠ 0) (hγ : γ ≠ 0) (J : ℕ) :
    finrank ℂ (LinearMap.ker (stackHamiltonian p v γ J L₁ L₂ θ₁ θ₂)) = J * N := by
  obtain ⟨e⟩ := nonempty_ker_stackOperator_equiv (V := torusStates p L₁ L₂ θ₁ θ₂)
    (a := torusLower p L₁ L₂ θ₁ θ₂) (b := torusRaise p L₁ L₂ θ₁ θ₂)
    (c := (layerCoupling p v : ℂ)) (γ := (γ : ℂ)) (torusRaise_injective h₁ h₂)
    (layerCoupling_ne_zero hv) (ofReal_ne_zero.2 hγ) J
  have low : finrank ℂ (LinearMap.ker (torusLower p L₁ L₂ θ₁ θ₂)) = N :=
    finrank_lowestLevel h₁ h₂ hflux
  have h := @finrank_ker_pow_of_ladder (torusStates p L₁ L₂ θ₁ θ₂) (Submodule.addCommGroup _)
    (Submodule.module _) (torusLower p L₁ L₂ θ₁ θ₂) (torusRaise p L₁ L₂ θ₁ θ₂) ladder_torus
    (lt_of_lt_of_eq (pos_of_flux h₁ h₂ hflux) low.symm) J
  exact e.finrank_eq.trans (h.trans (congrArg (J * ·) low))

end PhysicsMath.CondensedMatter.GrapheneLayers
