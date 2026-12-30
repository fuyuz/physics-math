module

public import Mathlib.Analysis.Complex.Trigonometric
public import PhysicsMath.Mathematics.SignValue
public import PhysicsMath.StatisticalMechanics.Canonical.Distribution
public import PhysicsMath.StatisticalMechanics.ExclusionProcesses.Moves
public import PhysicsMath.StatisticalMechanics.IsingModel.Ferromagnet
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.Relaxation

/-!
# Glauber's dynamics of Ising spins

Spins `σ_i = ±1` on a finite set of sites, with symmetric couplings `J_ij` and fields `h_i`, have
the energy `E = -½ ∑_{i ≠ j} J_ij σ_i σ_j - ∑_i h_i σ_i`. In Glauber's dynamics the spin `i` is
reversed at the rate `½ (1 - σ_i tanh(β (∑_{j ≠ i} J_ij σ_j + h_i)))`. These rates satisfy
detailed balance with the canonical distribution, and every one of them is positive: every initial
distribution relaxes to the canonical one.

## Physical assumptions
Those of `StochasticThermodynamics.Postulates`: the spins form a Markov jump process. The energy and
the rates `glauberRate` are inputs that describe the system. The unit of time is part of this input:
a spin that feels no local field is reversed at the rate `½`. Detailed balance fixes only the ratio
of the rates of a reversal and of its inverse; the choice of the rates is not derived from the
coupling of the spins to a bath.

## Main definitions
- `spin σ i`, `flipSpin i σ`, `localField J h σ i`, `isingEnergy J h σ`
- `glauberRate J h β i σ`, `glauberRates J h β`

## Main results
- `isingEnergy_eq_ferromagnetEnergy`: the energy is that of `IsingModel/Ferromagnet.lean`
- `flux_canonical_eq`: detailed balance with the canonical distribution
- `isIrreducible_glauberRates`, `tendsto_canonical_of_solves`: relaxation to equilibrium
- `hasDerivWithinAt_mean_spin`: `d⟨σ_i⟩/dt = -⟨σ_i⟩ + ⟨tanh(β(∑_j J_ij σ_j + h_i))⟩`
- `hasDerivWithinAt_mean_spin_mul`: the equation of `⟨σ_i σ_j⟩`

## Not covered
Other rates with the same equilibrium, such as Kawasaki's exchange of spins, and infinitely many
spins.

## References
- R. J. Glauber, *Time-Dependent Statistics of the Ising Model*, J. Math. Phys. **4**, 294 (1963)
-/

@[expose] public section

open Finset Filter Set Real
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.OrderingDynamics

open Mathematics Canonical StochasticThermodynamics ExclusionProcesses

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The value `±1` of the spin at the site `i` in the configuration `σ`. -/
def spin (σ : V → ℤˣ) (i : V) : ℝ := signValue (σ i)

/-- The configuration with the spin at `i` reversed. -/
def flipSpin (i : V) (σ : V → ℤˣ) : V → ℤˣ := Function.update σ i (-σ i)

omit [Fintype V] [DecidableEq V] in
theorem spin_mul_self (σ : V → ℤˣ) (i : V) : spin σ i * spin σ i = 1 := signValue_mul_self _

omit [Fintype V] [DecidableEq V] in
theorem abs_spin (σ : V → ℤˣ) (i : V) : |spin σ i| = 1 := abs_signValue _

omit [Fintype V] [DecidableEq V] in
theorem spin_eq_or (σ : V → ℤˣ) (i : V) : spin σ i = 1 ∨ spin σ i = -1 := signValue_eq_or _

omit [Fintype V] in
theorem spin_flipSpin (σ : V → ℤˣ) (i j : V) :
    spin (flipSpin i σ) j = if j = i then -spin σ i else spin σ j := by
  unfold spin flipSpin
  rcases eq_or_ne j i with rfl | h
  · simp
  · rw [Function.update_of_ne h, ite_eq_right h]

omit [Fintype V] in
@[simp] theorem spin_flipSpin_self (σ : V → ℤˣ) (i : V) : spin (flipSpin i σ) i = -spin σ i := by
  rw [spin_flipSpin, ite_eq_left rfl]

omit [Fintype V] in
theorem spin_flipSpin_of_ne (σ : V → ℤˣ) {i j : V} (h : j ≠ i) :
    spin (flipSpin i σ) j = spin σ j := by rw [spin_flipSpin, ite_eq_right h]

omit [Fintype V] in
theorem flipSpin_involutive (i : V) : Function.Involutive (flipSpin i) := fun σ => by
  funext j
  rcases eq_or_ne j i with rfl | h
  · simp [flipSpin]
  · simp [flipSpin, Function.update_of_ne h]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem spin_neg (σ : V → ℤˣ) (i : V) : spin (-σ) i = -spin σ i := by
  simp [spin, signValue_neg]

omit [Fintype V] in
theorem flipSpin_comm (i j : V) (σ : V → ℤˣ) :
    flipSpin i (flipSpin j σ) = flipSpin j (flipSpin i σ) := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  funext k
  unfold flipSpin
  simp only [Function.update_apply, hij, hij.symm, ite_false]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hij
  all_goals rfl

omit [Fintype V] in
theorem flipSpin_neg (i : V) (σ : V → ℤˣ) : flipSpin i (-σ) = -flipSpin i σ := by
  funext j
  unfold flipSpin
  rcases eq_or_ne j i with rfl | h
  · simp
  · simp [Function.update_of_ne h]

variable (J : V → V → ℝ) (h : V → ℝ) (β : ℝ)

/-- The **local field** `∑_{j ≠ i} J_ij σ_j + h_i` at the site `i`. -/
def localField (σ : V → ℤˣ) (i : V) : ℝ := (∑ j ∈ univ.erase i, J i j * spin σ j) + h i

/-- The **Ising energy** `-½ ∑_{i ≠ j} J_ij σ_i σ_j - ∑_i h_i σ_i`. -/
noncomputable def isingEnergy (σ : V → ℤˣ) : ℝ :=
  -(1 / 2) * (∑ i, ∑ j ∈ univ.erase i, J i j * (spin σ i * spin σ j)) - ∑ i, h i * spin σ i

/-- The energy is that of `IsingModel.ferromagnetEnergy`, with half the couplings between different
sites. -/
theorem isingEnergy_eq_ferromagnetEnergy (σ : V → ℤˣ) :
    isingEnergy J h σ
      = IsingModel.ferromagnetEnergy (fun i j => if i = j then 0 else J i j / 2) h σ := by
  have e : ∀ i, ∑ j, (if i = j then 0 else J i j / 2) * (signValue (σ i) * signValue (σ j))
      = 1 / 2 * ∑ j ∈ univ.erase i, J i j * (spin σ i * spin σ j) := fun i => by
    rw [← sum_erase_add _ _ (mem_univ i), ite_eq_left rfl, zero_mul, add_zero, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [ite_eq_right (ne_of_mem_erase hj).symm]
    unfold spin
    ring
  rw [isingEnergy, IsingModel.ferromagnetEnergy]
  simp only [e, ← mul_sum, neg_mul, spin]

/-- **Glauber's rate** `½ (1 - σ_i tanh(β (local field)))` of the reversal of the spin `i`. -/
noncomputable def glauberRate (i : V) (σ : V → ℤˣ) : ℝ :=
  (1 - spin σ i * tanh (β * localField J h σ i)) / 2

/-- The rates between configurations of Glauber's dynamics: single spins are reversed. -/
noncomputable def glauberRates : (V → ℤˣ) → (V → ℤˣ) → ℝ :=
  moveRates flipSpin (glauberRate J h β)

theorem localField_flipSpin_self (σ : V → ℤˣ) (i : V) :
    localField J h (flipSpin i σ) i = localField J h σ i := by
  unfold localField
  congr 1
  exact sum_congr rfl fun j hj => by rw [spin_flipSpin_of_ne σ (ne_of_mem_erase hj)]

theorem glauberRate_pos (i : V) (σ : V → ℤˣ) : 0 < glauberRate J h β i σ := by
  have h1 : |spin σ i * tanh (β * localField J h σ i)| < 1 := by
    rw [abs_mul, abs_spin, one_mul]
    exact abs_tanh_lt_one _
  have h2 := (abs_lt.1 h1).2
  unfold glauberRate
  linarith

/-- Without a field the rates do not change if all spins are reversed. -/
theorem glauberRate_neg (i : V) (σ : V → ℤˣ) :
    glauberRate J 0 β i (-σ) = glauberRate J 0 β i σ := by
  have hf : localField J 0 (-σ) i = -localField J 0 σ i := by
    simp [localField]
  simp [glauberRate, hf]

theorem isRateMatrix_glauberRates : IsRateMatrix (glauberRates J h β) :=
  isRateMatrix_moveRates fun i σ => (glauberRate_pos J h β i σ).le

/-- The reversal of the spin `i` changes the energy by twice the spin times the local field. -/
theorem isingEnergy_flipSpin (hJ : ∀ i j, J i j = J j i) (σ : V → ℤˣ) (i : V) :
    isingEnergy J h (flipSpin i σ)
      = isingEnergy J h σ + 2 * spin σ i * localField J h σ i := by
  have herase : ∀ (f : V → V → ℝ), (∑ a, ∑ b ∈ univ.erase a, f a b)
      = ∑ a, ∑ b, if b = a then 0 else f a b := fun f => by
    refine sum_congr rfl fun a _ => ?_
    rw [sum_ite, sum_const_zero, zero_add, filter_ne']
  have hs : ∀ a, spin (flipSpin i σ) a = spin σ a - if a = i then 2 * spin σ i else 0 := by
    intro a
    rw [spin_flipSpin]
    split_ifs with ha
    · rw [ha]; ring
    · rw [sub_zero]
  have hpair : ∀ a b, (if b = a then 0 else J a b
        * (spin (flipSpin i σ) a * spin (flipSpin i σ) b))
      = (if b = a then 0 else J a b * (spin σ a * spin σ b))
        - (if a = i then (if b = i then 0 else 2 * spin σ i * (J i b * spin σ b)) else 0)
        - (if b = i then (if a = i then 0 else 2 * spin σ i * (J i a * spin σ a)) else 0) := by
    intro a b
    rcases eq_or_ne b a with rfl | hab
    · rcases eq_or_ne b i with rfl | hb <;> simp [*]
    rcases eq_or_ne a i with rfl | ha
    · rw [spin_flipSpin_self, spin_flipSpin_of_ne σ hab, ite_eq_right hab, ite_eq_right hab,
        ite_eq_left rfl, ite_eq_right hab, ite_eq_right hab]
      ring
    rcases eq_or_ne b i with rfl | hb
    · rw [spin_flipSpin_self, spin_flipSpin_of_ne σ ha, ite_eq_right hab, ite_eq_right hab,
        ite_eq_right ha, ite_eq_left rfl, ite_eq_right ha, hJ a b]
      ring
    rw [spin_flipSpin_of_ne σ ha, spin_flipSpin_of_ne σ hb, ite_eq_right ha, ite_eq_right hb,
      sub_zero, sub_zero]
  have hcross : (∑ b, if b = i then 0 else 2 * spin σ i * (J i b * spin σ b))
      = 2 * spin σ i * ∑ j ∈ univ.erase i, J i j * spin σ j := by
    rw [sum_ite, sum_const_zero, zero_add, filter_ne', mul_sum]
  have h1 : (∑ a, ∑ b ∈ univ.erase a, J a b * (spin (flipSpin i σ) a * spin (flipSpin i σ) b))
      = (∑ a, ∑ b ∈ univ.erase a, J a b * (spin σ a * spin σ b))
        - 4 * spin σ i * ∑ j ∈ univ.erase i, J i j * spin σ j := by
    rw [herase, herase]
    simp only [hpair, sum_sub_distrib]
    rw [sum_comm (f := fun a b => if a = i then
      (if b = i then 0 else 2 * spin σ i * (J i b * spin σ b)) else 0)]
    simp only [sum_ite_eq', Finset.mem_univ, ite_true, hcross]
    ring
  have h2 : ∑ a, h a * spin (flipSpin i σ) a
      = (∑ a, h a * spin σ a) - 2 * spin σ i * h i := by
    simp only [hs, mul_sub, sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  rw [isingEnergy, isingEnergy, h1, h2, localField]
  ring

/-- Detailed balance of a single reversal. -/
private theorem canonical_mul_glauberRate (hJ : ∀ i j, J i j = J j i) (i : V) (σ : V → ℤˣ) :
    canonical (isingEnergy J h) β σ * glauberRate J h β i σ
      = canonical (isingEnergy J h) β (flipSpin i σ)
        * glauberRate J h β i (flipSpin i σ) := by
  have key : ∀ (s x : ℝ), s = 1 ∨ s = -1 → 1 - s * tanh x = exp (-(s * x)) / cosh x := by
    intro s x hs
    have hc := (cosh_pos x).ne'
    rw [eq_div_iff hc, tanh_eq_sinh_div_cosh, sub_mul, one_mul, mul_assoc,
      div_mul_cancel₀ _ hc]
    rcases hs with rfl | rfl
    · rw [one_mul, one_mul, cosh_sub_sinh]
    · rw [neg_one_mul, neg_one_mul, sub_neg_eq_add, neg_neg, cosh_add_sinh]
  have hs' : spin (flipSpin i σ) i = 1 ∨ spin (flipSpin i σ) i = -1 := spin_eq_or _ _
  unfold canonical glauberRate
  rw [localField_flipSpin_self, key _ _ (spin_eq_or σ i), key _ _ hs', spin_flipSpin_self,
    isingEnergy_flipSpin J h hJ]
  have e : exp (-β * isingEnergy J h σ) * exp (-(spin σ i * (β * localField J h σ i)))
      = exp (-β * (isingEnergy J h σ + 2 * spin σ i * localField J h σ i))
        * exp (-(-spin σ i * (β * localField J h σ i))) := by
    rw [← exp_add, ← exp_add]
    congr 1
    ring
  linear_combination e / (2 * cosh (β * localField J h σ i)
    * partitionFunction (isingEnergy J h) β)

/-- **Detailed balance**: in the canonical distribution the jumps between two configurations are
equally frequent in both directions. -/
theorem flux_canonical_eq (hJ : ∀ i j, J i j = J j i) (σ τ : V → ℤˣ) :
    flux (glauberRates J h β) (canonical (isingEnergy J h) β) σ τ
      = flux (glauberRates J h β) (canonical (isingEnergy J h) β) τ σ :=
  flux_eq_flux_of_move flipSpin_involutive (canonical_mul_glauberRate J h β hJ) σ τ

/-- The canonical distribution is stationary. -/
theorem isStationary_canonical (hJ : ∀ i j, J i j = J j i) :
    IsStationaryDistribution (glauberRates J h β) (canonical (isingEnergy J h) β) :=
  isStationary_of_flux_eq (flux_canonical_eq J h β hJ)

omit [Fintype V] in
/-- Every configuration can be reached from every other one by reversals of single spins. -/
theorem reflTransGen_flipSpin [Finite V] (σ τ : V → ℤˣ) :
    Relation.ReflTransGen (fun a b => ∃ i, flipSpin i a = b) σ τ := by
  have := Fintype.ofFinite V
  suffices H : ∀ (s : Finset V) (σ : V → ℤˣ), (∀ i ∉ s, σ i = τ i) →
      Relation.ReflTransGen (fun a b => ∃ i, flipSpin i a = b) σ τ from
    H univ σ (by simp)
  intro s
  induction s using Finset.induction with
  | empty =>
    intro σ hσ
    rw [show σ = τ from funext fun i => hσ i (notMem_empty i)]
  | insert a s _ ih =>
    intro σ hσ
    by_cases haτ : σ a = τ a
    · refine ih σ fun i hi => ?_
      rcases eq_or_ne i a with rfl | hia
      · exact haτ
      · exact hσ i (by simp [hia, hi])
    have hflip : flipSpin a σ a = τ a := by
      rcases Int.units_eq_one_or (σ a) with h1 | h1 <;>
        rcases Int.units_eq_one_or (τ a) with h2 | h2 <;> simp_all [flipSpin]
    refine .head ⟨a, rfl⟩ (ih _ fun i hi => ?_)
    rcases eq_or_ne i a with rfl | hia
    · exact hflip
    · rw [flipSpin, Function.update_of_ne hia]
      exact hσ i (by simp [hia, hi])

/-- The rates of Glauber's dynamics are irreducible. -/
theorem isIrreducible_glauberRates : IsIrreducible (glauberRates J h β) := by
  refine isIrreducible_of_moves (fun i σ => (glauberRate_pos J h β i σ).le) fun σ τ => ?_
  refine Relation.ReflTransGen.mono (fun a b => ?_) _ _ (reflTransGen_flipSpin σ τ)
  rintro ⟨i, hi⟩
  exact ⟨i, hi, glauberRate_pos J h β i a⟩

/-- **Relaxation to equilibrium**: every solution of the master equation of total probability `1`
tends to the canonical distribution. -/
theorem tendsto_canonical_of_solves (hJ : ∀ i j, J i j = J j i) {p : ℝ → (V → ℤˣ) → ℝ}
    (hp : SolvesMasterEquation (fun _ => glauberRates J h β) p (Ici 0))
    (h1 : ∑ σ, p 0 σ = 1) (σ : V → ℤˣ) :
    Tendsto (fun t => p t σ) atTop (𝓝 (canonical (isingEnergy J h) β σ)) :=
  tendsto_of_solvesMasterEquation (isRateMatrix_glauberRates J h β)
    (isIrreducible_glauberRates J h β) (isDistribution_canonical _ β)
    (isStationary_canonical J h β hJ) hp h1 σ

/-! ### Equations of the means -/

theorem generatorOn_spin (c : V → (V → ℤˣ) → ℝ) (i : V) (σ : V → ℤˣ) :
    generatorOn flipSpin c (fun σ => spin σ i) σ = -2 * c i σ * spin σ i := by
  rw [generatorOn, sum_eq_single i]
  · rw [spin_flipSpin_self]; ring
  · intro j _ hj
    rw [spin_flipSpin_of_ne σ hj.symm, sub_self, mul_zero]
  · exact fun hi => absurd (Finset.mem_univ i) hi

theorem generatorOn_spin_mul (c : V → (V → ℤˣ) → ℝ) {i j : V} (hij : i ≠ j) (σ : V → ℤˣ) :
    generatorOn flipSpin c (fun σ => spin σ i * spin σ j) σ
      = -2 * (c i σ + c j σ) * (spin σ i * spin σ j) := by
  rw [generatorOn, sum_eq_add i j hij]
  · rw [spin_flipSpin_self, spin_flipSpin_of_ne σ hij.symm, spin_flipSpin_self,
      spin_flipSpin_of_ne σ hij]
    ring
  · intro k _ hk
    rw [spin_flipSpin_of_ne σ hk.1.symm, spin_flipSpin_of_ne σ hk.2.symm, sub_self, mul_zero]
  · exact fun hi => absurd (Finset.mem_univ i) hi
  · exact fun hj => absurd (Finset.mem_univ j) hj

/-- In a distribution that gives all configurations the same weight, two different spins are
uncorrelated. -/
theorem meanOf_const_spin_mul (c : ℝ) {x y : V} (hxy : x ≠ y) :
    (meanOf (fun _ : V → ℤˣ => c) fun σ => spin σ x * spin σ y) = 0 := by
  have h : (meanOf (fun _ : V → ℤˣ => c) fun σ => spin σ x * spin σ y)
      = -meanOf (fun _ : V → ℤˣ => c) fun σ => spin σ x * spin σ y := by
    unfold meanOf
    conv_lhs => rw [← Equiv.sum_comp ((flipSpin_involutive x).toPerm _)]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Function.Involutive.coe_toPerm, spin_flipSpin_self,
      spin_flipSpin_of_ne σ hxy.symm, neg_mul, mul_neg]
  linarith

variable {p : ℝ → (V → ℤˣ) → ℝ} {s : Set ℝ} {t : ℝ}

/-- **The equation of the mean spin**:
`d⟨σ_i⟩/dt = -⟨σ_i⟩ + ⟨tanh(β (∑_{j ≠ i} J_ij σ_j + h_i))⟩`. -/
theorem hasDerivWithinAt_mean_spin
    (hp : SolvesMasterEquation (fun _ => glauberRates J h β) p s) (ht : t ∈ s) (i : V) :
    HasDerivWithinAt (fun u => meanOf (p u) fun σ => spin σ i)
      (-(meanOf (p t) fun σ => spin σ i)
        + meanOf (p t) fun σ => tanh (β * localField J h σ i)) s t := by
  refine (hasDerivWithinAt_meanOf ht hp _).congr_deriv ?_
  simp only [meanOf, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [generatorOn_spin, glauberRate]
  linear_combination p t σ * tanh (β * localField J h σ i) * spin_mul_self σ i

/-- **The equation of the correlation of two spins**: for `i ≠ j`,
`d⟨σ_i σ_j⟩/dt = -2⟨σ_i σ_j⟩ + ⟨σ_j tanh(β H_i)⟩ + ⟨σ_i tanh(β H_j)⟩`, where `H` is the local
field. -/
theorem hasDerivWithinAt_mean_spin_mul
    (hp : SolvesMasterEquation (fun _ => glauberRates J h β) p s) (ht : t ∈ s) {i j : V}
    (hij : i ≠ j) :
    HasDerivWithinAt (fun u => meanOf (p u) fun σ => spin σ i * spin σ j)
      (-2 * (meanOf (p t) fun σ => spin σ i * spin σ j)
        + (meanOf (p t) fun σ => spin σ j * tanh (β * localField J h σ i))
        + meanOf (p t) fun σ => spin σ i * tanh (β * localField J h σ j)) s t := by
  refine (hasDerivWithinAt_meanOf ht hp _).congr_deriv ?_
  simp only [meanOf, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ => ?_
  rw [generatorOn_spin_mul _ hij, glauberRate, glauberRate]
  linear_combination p t σ * spin σ j * tanh (β * localField J h σ i) * spin_mul_self σ i
    + p t σ * spin σ i * tanh (β * localField J h σ j) * spin_mul_self σ j

end PhysicsMath.StatisticalMechanics.OrderingDynamics
