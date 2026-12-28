module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Fintype.BigOperators

/-!
# Griffiths' inequalities for characters of a finite group

On a finite group `G`, weigh each element `σ` by `exp (∑ b, K b * χ b σ)`, where the `χ b` are
characters with values `±1` and the couplings `K b` are nonnegative. For `G = (ℤˣ)^V` and `χ b`
the product of the spins in a set of sites, this is a ferromagnetic spin system. This file proves
the Griffiths–Kelly–Sherman inequalities and their consequences in this generality. It is pure
algebra; no physical assumption is used.

## Main definitions
- `signValue`: the value `±1 : ℝ` of a sign `ℤˣ`
- `setChar`: the product of the spins in a set, as a character of the configurations
- `characterWeight`, `characterExpect`: the weight and the expectation value

## Main results
- `characterExpect_nonneg`: the first inequality `0 ≤ ⟨χ⟩`
- `characterExpect_mul_le`: the second inequality `⟨χ₁⟩ ⟨χ₂⟩ ≤ ⟨χ₁ χ₂⟩`
- `characterExpect_mono`: correlations increase with every coupling
- `characterExpect_le_prod`: a nonnegative product of characters, used as an extra factor of the
  weight, increases every correlation
- `characterExpect_le_remove`: the change from removing one coupling is at most
  `tanh (K b) ⟨χ χ_b⟩`, evaluated without that coupling

## References
- R. B. Griffiths, *Correlations in Ising ferromagnets*, J. Math. Phys. **8**, 478 (1967)
- D. G. Kelly, S. Sherman, *General Griffiths' inequalities on correlations in Ising
  ferromagnets*, J. Math. Phys. **9**, 466 (1968)
-/

@[expose] public section

open Real Finset

namespace PhysicsMath.Mathematics

/-- The value `±1` of a sign, as a real number. -/
def signValue : ℤˣ →* ℝ :=
  (Int.castRingHom ℝ).toMonoidHom.comp (Units.coeHom ℤ)

@[simp] theorem signValue_one : signValue 1 = 1 := map_one _

@[simp] theorem signValue_neg_one : signValue (-1) = -1 := by simp [signValue]

@[simp] theorem signValue_neg (u : ℤˣ) : signValue (-u) = -signValue u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem signValue_eq_or (u : ℤˣ) : signValue u = 1 ∨ signValue u = -1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- The product `σ_A` of the spins in `A`, as a character of the spin configurations. -/
def setChar {V : Type*} (A : Finset V) : (V → ℤˣ) →* ℤˣ :=
  ∏ v ∈ A, Pi.evalMonoidHom (fun _ : V => ℤˣ) v

theorem setChar_apply {V : Type*} (A : Finset V) (σ : V → ℤˣ) :
    setChar A σ = ∏ v ∈ A, σ v := by
  simp [setChar, MonoidHom.finsetProd_apply]

/-- `exp (k s) = cosh k + sinh k · s` for `s = ±1`. -/
theorem exp_mul_signValue (k : ℝ) (u : ℤˣ) :
    exp (k * signValue u) = cosh k + sinh k * signValue u := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [cosh_add_sinh]
  · simp [← sub_eq_add_neg, cosh_sub_sinh]

variable {G : Type*} [Group G] [Fintype G]

/-- The sum of a multiplicative function over a finite group is nonnegative: it is zero or the
order of the group. -/
theorem sum_monoidHom_nonneg (ψ : G →* ℝ) : 0 ≤ ∑ σ, ψ σ := by
  by_cases h : ∀ g, ψ g = 1
  · simp [h]
  obtain ⟨g, hg⟩ := not_forall.mp h
  have hsum : ψ g * ∑ σ, ψ σ = ∑ σ, ψ σ := by
    rw [mul_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun σ => by simp
  have : (ψ g - 1) * ∑ σ, ψ σ = 0 := by rw [sub_mul, hsum, one_mul, sub_self]
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (sub_eq_zero.mp h) hg
  · exact h.ge

omit [Fintype G] in
/-- A product of factors `c b + d b * θ b` with `c, d ≥ 0` and characters `θ b` is a combination of
characters with nonnegative coefficients. -/
theorem prod_add_mul_character {κ : Type*} (s : Finset κ) (c d : κ → ℝ) (θ : κ → G →* ℤˣ)
    (hc : ∀ b ∈ s, 0 ≤ c b) (hd : ∀ b ∈ s, 0 ≤ d b) :
    ∃ (a : Finset κ → ℝ) (ρ : Finset κ → G →* ℤˣ), (∀ t ∈ s.powerset, 0 ≤ a t) ∧
      ∀ σ, ∏ b ∈ s, (c b + d b * signValue (θ b σ))
        = ∑ t ∈ s.powerset, a t * signValue (ρ t σ) := by
  classical
  refine ⟨fun t => (∏ b ∈ t, d b) * ∏ b ∈ s \ t, c b, fun t => ∏ b ∈ t, θ b,
    fun t ht => ?_, fun σ => ?_⟩
  · exact mul_nonneg (prod_nonneg fun b hb => hd b (mem_powerset.mp ht hb))
      (prod_nonneg fun b hb => hc b (mem_sdiff.mp hb).1)
  simp only [add_comm (c _)]
  rw [prod_add]
  refine sum_congr rfl fun t _ => ?_
  rw [prod_mul_distrib, MonoidHom.finsetProd_apply, map_prod]
  ring

variable {ι : Type*} [Fintype ι]

/-- The weight `exp (∑ b, K b * χ b σ)`, the Boltzmann factor of `σ`. -/
noncomputable def characterWeight (K : ι → ℝ) (χ : ι → G →* ℤˣ) (σ : G) : ℝ :=
  exp (∑ b, K b * signValue (χ b σ))

/-- The expectation value of `f` in the probability distribution proportional to
`characterWeight K χ`. -/
noncomputable def characterExpect (K : ι → ℝ) (χ : ι → G →* ℤˣ) (f : G → ℝ) : ℝ :=
  (∑ σ, f σ * characterWeight K χ σ) / ∑ σ, characterWeight K χ σ

variable {K K' : ι → ℝ} {χ : ι → G →* ℤˣ}

omit [Fintype G] in
theorem characterWeight_pos (σ : G) : 0 < characterWeight K χ σ := exp_pos _

theorem sum_characterWeight_pos : 0 < ∑ σ, characterWeight K χ σ :=
  sum_pos (fun _ _ => characterWeight_pos _) univ_nonempty

@[simp] theorem characterExpect_const (c : ℝ) : characterExpect K χ (fun _ => c) = c := by
  rw [characterExpect, ← mul_sum, mul_div_assoc, div_self sum_characterWeight_pos.ne', mul_one]

theorem characterExpect_add (f g : G → ℝ) :
    characterExpect K χ (fun σ => f σ + g σ)
      = characterExpect K χ f + characterExpect K χ g := by
  simp only [characterExpect, add_mul, sum_add_distrib, add_div]

theorem characterExpect_const_mul (c : ℝ) (f : G → ℝ) :
    characterExpect K χ (fun σ => c * f σ) = c * characterExpect K χ f := by
  simp only [characterExpect, mul_assoc, ← mul_sum, mul_div_assoc]

theorem characterExpect_sum {κ : Type*} (s : Finset κ) (f : κ → G → ℝ) :
    characterExpect K χ (fun σ => ∑ t ∈ s, f t σ) = ∑ t ∈ s, characterExpect K χ (f t) := by
  simp only [characterExpect, sum_mul]
  rw [sum_comm, sum_div]

theorem characterExpect_mono_fun {f g : G → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    characterExpect K χ f ≤ characterExpect K χ g :=
  div_le_div_of_nonneg_right
    (sum_le_sum fun σ _ => mul_le_mul_of_nonneg_right (h σ) (characterWeight_pos σ).le)
    sum_characterWeight_pos.le

omit [Fintype G] in
/-- The weight as a product of factors `cosh (K b) + sinh (K b) χ_b`. -/
theorem characterWeight_eq_prod (σ : G) :
    characterWeight K χ σ = ∏ b, (cosh (K b) + sinh (K b) * signValue (χ b σ)) := by
  rw [characterWeight, exp_sum]
  exact prod_congr rfl fun b _ => exp_mul_signValue _ _

theorem sum_signValue_mul_weight_nonneg (hK : ∀ b, 0 ≤ K b) (ψ : G →* ℤˣ) :
    0 ≤ ∑ σ, signValue (ψ σ) * characterWeight K χ σ := by
  obtain ⟨a, ρ, ha, h⟩ := prod_add_mul_character univ (fun b => cosh (K b)) (fun b => sinh (K b)) χ
    (fun b _ => (cosh_pos _).le) (fun b _ => sinh_nonneg_iff.mpr (hK b))
  simp only [characterWeight_eq_prod, h, mul_sum]
  rw [sum_comm]
  refine sum_nonneg fun t ht => ?_
  have : ∑ σ, signValue (ψ σ) * (a t * signValue (ρ t σ))
      = a t * ∑ σ, signValue.comp (ψ * ρ t) σ := by
    rw [mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    simp only [MonoidHom.comp_apply, MonoidHom.mul_apply, map_mul]
    ring
  rw [this]
  exact mul_nonneg (ha t ht) (sum_monoidHom_nonneg _)

/-- **First Griffiths inequality**: every correlation of a ferromagnetic system is nonnegative. -/
theorem characterExpect_nonneg (hK : ∀ b, 0 ≤ K b) (ψ : G →* ℤˣ) :
    0 ≤ characterExpect K χ fun σ => signValue (ψ σ) :=
  div_nonneg (sum_signValue_mul_weight_nonneg hK ψ) sum_characterWeight_pos.le

/-- **Second Griffiths inequality**: `⟨χ₁⟩ ⟨χ₂⟩ ≤ ⟨χ₁ χ₂⟩`. The proof compares two independent
copies `σ` and `σ τ` of the system. -/
theorem characterExpect_mul_le (hK : ∀ b, 0 ≤ K b) (ψ₁ ψ₂ : G →* ℤˣ) :
    (characterExpect K χ fun σ => signValue (ψ₁ σ))
        * (characterExpect K χ fun σ => signValue (ψ₂ σ))
      ≤ characterExpect K χ fun σ => signValue (ψ₁ σ) * signValue (ψ₂ σ) := by
  set w := characterWeight K χ with hw
  have hZ : 0 < ∑ σ, w σ := sum_characterWeight_pos
  have key : (∑ σ, signValue (ψ₁ σ) * w σ) * (∑ σ, signValue (ψ₂ σ) * w σ)
      ≤ (∑ σ, signValue (ψ₁ σ) * signValue (ψ₂ σ) * w σ) * ∑ σ, w σ := by
    have shift : ∀ f : G → ℝ, ∀ g : G → ℝ,
        (∑ σ, f σ) * (∑ σ, g σ) = ∑ τ, ∑ σ, f σ * g (σ * τ) := by
      intro f g
      rw [sum_comm, sum_mul]
      refine sum_congr rfl fun σ _ => ?_
      rw [mul_sum]
      exact (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun τ => rfl).symm
    rw [shift, shift, ← sub_nonneg, ← sum_sub_distrib]
    refine sum_nonneg fun τ _ => ?_
    have hτ : ∑ σ, signValue (ψ₁ σ) * signValue (ψ₂ σ) * w σ * w (σ * τ)
          - ∑ σ, signValue (ψ₁ σ) * w σ * (signValue (ψ₂ (σ * τ)) * w (σ * τ))
        = (1 - signValue (ψ₂ τ)) * ∑ σ, signValue ((ψ₁ * ψ₂) σ)
            * characterWeight (fun b => K b * (1 + signValue (χ b τ))) χ σ := by
      rw [← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      have hww : w σ * w (σ * τ)
          = characterWeight (fun b => K b * (1 + signValue (χ b τ))) χ σ := by
        simp only [hw, characterWeight, ← exp_add, ← sum_add_distrib]
        refine congrArg _ (sum_congr rfl fun b _ => ?_)
        simp only [map_mul]
        ring
      rw [← hww]
      simp only [MonoidHom.mul_apply, map_mul]
      ring
    rw [hτ]
    refine mul_nonneg ?_ (sum_signValue_mul_weight_nonneg (fun b => ?_) _)
    · rcases signValue_eq_or (ψ₂ τ) with h | h <;> rw [h] <;> norm_num
    · refine mul_nonneg (hK b) ?_
      rcases signValue_eq_or (χ b τ) with h | h <;> rw [h] <;> norm_num
  simp only [characterExpect, ← hw]
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hZ hZ) hZ]
  nlinarith [mul_le_mul_of_nonneg_right key hZ.le]

/-- A product of factors `c + d θ` with `c, d ≥ 0` is positively correlated with every
character. -/
theorem characterExpect_mul_prod_le (hK : ∀ b, 0 ≤ K b) (ψ : G →* ℤˣ) {κ : Type*}
    (s : Finset κ) (c d : κ → ℝ) (θ : κ → G →* ℤˣ) (hc : ∀ b ∈ s, 0 ≤ c b)
    (hd : ∀ b ∈ s, 0 ≤ d b) :
    (characterExpect K χ fun σ => signValue (ψ σ))
        * (characterExpect K χ fun σ => ∏ b ∈ s, (c b + d b * signValue (θ b σ)))
      ≤ characterExpect K χ fun σ =>
          signValue (ψ σ) * ∏ b ∈ s, (c b + d b * signValue (θ b σ)) := by
  obtain ⟨a, ρ, ha, h⟩ := prod_add_mul_character s c d θ hc hd
  simp only [h, mul_sum, mul_left_comm (signValue (ψ _))]
  rw [characterExpect_sum, characterExpect_sum, mul_sum]
  refine sum_le_sum fun t ht => ?_
  rw [characterExpect_const_mul, characterExpect_const_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (characterExpect_mul_le hK ψ (ρ t)) (ha t ht)

/-- If the extra weight `F` is positive and is a product of factors `c + d θ` with `c, d ≥ 0`, then
the expectation value of a character in the reweighted system is at least the original one. -/
theorem characterExpect_le_prod (hK : ∀ b, 0 ≤ K b) (ψ : G →* ℤˣ) {κ : Type*}
    (s : Finset κ) (c d : κ → ℝ) (θ : κ → G →* ℤˣ) (hc : ∀ b ∈ s, 0 ≤ c b)
    (hd : ∀ b ∈ s, 0 ≤ d b) {F : G → ℝ}
    (hF : ∀ σ, F σ = ∏ b ∈ s, (c b + d b * signValue (θ b σ)))
    (hpos : 0 < characterExpect K χ F) :
    (characterExpect K χ fun σ => signValue (ψ σ))
      ≤ characterExpect K χ (fun σ => signValue (ψ σ) * F σ) / characterExpect K χ F := by
  rw [le_div_iff₀ hpos]
  simp only [funext hF]
  exact characterExpect_mul_prod_le hK ψ s c d θ hc hd

/-- Multiplying the weight by `F` divides the expectation value of `F` out. -/
theorem characterExpect_reweight {F : G → ℝ} {C : ℝ} (hC : C ≠ 0)
    (h : ∀ σ, characterWeight K' χ σ = C * (F σ * characterWeight K χ σ)) (f : G → ℝ) :
    characterExpect K' χ f
      = characterExpect K χ (fun σ => f σ * F σ) / characterExpect K χ F := by
  unfold characterExpect
  rw [div_div_div_cancel_right₀ sum_characterWeight_pos.ne']
  have hf : ∀ g : G → ℝ, ∑ σ, g σ * characterWeight K' χ σ
      = C * ∑ σ, g σ * F σ * characterWeight K χ σ := fun g => by
    rw [mul_sum]
    exact sum_congr rfl fun σ _ => by rw [h]; ring
  have h1 : ∑ σ, characterWeight K' χ σ = C * ∑ σ, F σ * characterWeight K χ σ := by
    simpa using hf fun _ => 1
  rw [hf, h1, mul_div_mul_left _ _ hC]

/-- **Correlations increase with the couplings.** -/
theorem characterExpect_mono (hK : ∀ b, 0 ≤ K b) (hKK : ∀ b, K b ≤ K' b) (ψ : G →* ℤˣ) :
    (characterExpect K χ fun σ => signValue (ψ σ))
      ≤ characterExpect K' χ fun σ => signValue (ψ σ) := by
  set F := characterWeight (fun b => K' b - K b) χ with hF
  have hw : ∀ σ, characterWeight K' χ σ = 1 * (F σ * characterWeight K χ σ) := fun σ => by
    simp only [hF, characterWeight, one_mul, ← exp_add, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun b _ => by ring)
  have hpos : 0 < characterExpect K χ F :=
    div_pos (sum_pos (fun σ _ => mul_pos (characterWeight_pos σ) (characterWeight_pos σ))
      univ_nonempty) sum_characterWeight_pos
  rw [characterExpect_reweight one_ne_zero hw]
  exact characterExpect_le_prod hK ψ univ (fun b => cosh (K' b - K b))
    (fun b => sinh (K' b - K b)) χ (fun b _ => (cosh_pos _).le)
    (fun b _ => sinh_nonneg_iff.mpr (sub_nonneg.mpr (hKK b)))
    (fun σ => characterWeight_eq_prod σ) hpos

/-- Removing the coupling `b` lowers the expectation value of a character `ψ` by at most
`tanh (K b)` times the expectation value of `ψ χ_b` without that coupling. -/
theorem characterExpect_le_remove [DecidableEq ι] (hK : ∀ b, 0 ≤ K b) (ψ : G →* ℤˣ) (b : ι) :
    (characterExpect K χ fun σ => signValue (ψ σ))
      ≤ (characterExpect (Function.update K b 0) χ fun σ => signValue (ψ σ))
        + tanh (K b) * characterExpect (Function.update K b 0) χ
            fun σ => signValue ((ψ * χ b) σ) := by
  set K₀ := Function.update K b 0 with hK₀
  have hK₀nn : ∀ i, 0 ≤ K₀ i := fun i => by
    rw [hK₀, Function.update_apply]; split
    exacts [le_rfl, hK i]
  have ht : 0 ≤ tanh (K b) := by
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr (hK b)) (cosh_pos _).le
  set F : G → ℝ := fun σ => 1 + tanh (K b) * signValue (χ b σ) with hF
  have hw : ∀ σ, characterWeight K χ σ = cosh (K b) * (F σ * characterWeight K₀ χ σ) := by
    intro σ
    have hsum : ∑ i, K i * signValue (χ i σ)
        = K b * signValue (χ b σ) + ∑ i, K₀ i * signValue (χ i σ) := by
      rw [← add_sum_erase _ _ (mem_univ b), ← add_sum_erase _ _ (mem_univ b)]
      have : ∑ i ∈ univ.erase b, K i * signValue (χ i σ)
          = ∑ i ∈ univ.erase b, K₀ i * signValue (χ i σ) :=
        sum_congr rfl fun i hi => by rw [hK₀, Function.update_of_ne (ne_of_mem_erase hi)]
      rw [this, hK₀, Function.update_self]
      ring
    rw [characterWeight, hsum, exp_add, exp_mul_signValue, ← characterWeight, hF,
      tanh_eq_sinh_div_cosh]
    have := (cosh_pos (K b)).ne'
    field_simp
  have hZ : characterExpect K₀ χ F
      = 1 + tanh (K b) * characterExpect K₀ χ fun σ => signValue (χ b σ) := by
    rw [hF, characterExpect_add, characterExpect_const, characterExpect_const_mul]
  have hnum : characterExpect K₀ χ (fun σ => signValue (ψ σ) * F σ)
      = (characterExpect K₀ χ fun σ => signValue (ψ σ))
        + tanh (K b) * characterExpect K₀ χ fun σ => signValue ((ψ * χ b) σ) := by
    have : (fun σ => signValue (ψ σ) * F σ)
        = fun σ => signValue (ψ σ) + tanh (K b) * signValue ((ψ * χ b) σ) := by
      funext σ
      simp only [hF, MonoidHom.mul_apply, map_mul]
      ring
    rw [this, characterExpect_add, characterExpect_const_mul]
  rw [characterExpect_reweight (cosh_pos _).ne' hw, hnum, hZ]
  exact div_le_self (add_nonneg (characterExpect_nonneg hK₀nn ψ)
      (mul_nonneg ht (characterExpect_nonneg hK₀nn _)))
    (le_add_of_nonneg_right (mul_nonneg ht (characterExpect_nonneg hK₀nn _)))

end PhysicsMath.Mathematics
