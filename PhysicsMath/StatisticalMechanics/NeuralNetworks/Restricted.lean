module

public import Mathlib.Analysis.Complex.Trigonometric
public import PhysicsMath.Mathematics.SignSums
public import PhysicsMath.StatisticalMechanics.OrderingDynamics.Glauber

/-!
# Restricted Boltzmann machines

A Boltzmann machine with a layer of visible and a layer of hidden neurons and couplings only
between the layers, not within them. Given the state of one layer, the neurons of the other are
independent, and each has the mean `tanh (β h)` of a single neuron in its local field `h`. So a
whole layer can be updated at once.

## Physical assumptions
Those of `NeuralNetworks/BoltzmannMachine.lean`: the canonical distribution. The energy
`-∑ W_ia v_i h_a - ∑ b_i v_i - ∑ c_a h_a` is an input that describes the system.

## Main definitions
- `bipartiteEnergy W b c`, `hiddenField W c v a`
- `hiddenConditional β W b c v`: the distribution of the hidden layer given the visible one

## Main results
- `hiddenConditional_eq_prod`: the hidden neurons are independent
- `sum_hiddenConditional_mul_prod_spin`: the mean of a product of hidden neurons is the product of
  `tanh (β h_a)`; `sum_hiddenConditional_mul_spin`: `⟨h_a⟩ = tanh (β h_a)`
- `bipartiteEnergy_swap`: exchanging the layers gives the same statements for the visible layer

## References
- D. H. Ackley, G. E. Hinton, T. J. Sejnowski, *A Learning Algorithm for Boltzmann Machines*,
  Cogn. Sci. **9**, 147 (1985), doi 10.1207/s15516709cog0901_7
-/

@[expose] public section

open Real Finset

namespace PhysicsMath.StatisticalMechanics.NeuralNetworks

open Mathematics Canonical OrderingDynamics

variable {V H : Type*} [Fintype V] [DecidableEq V] [Fintype H] [DecidableEq H]

/-- The energy `-∑ W_ia v_i h_a - ∑ b_i v_i - ∑ c_a h_a` of a network with two layers. -/
def bipartiteEnergy (W : V → H → ℝ) (b : V → ℝ) (c : H → ℝ)
    (s : (V → ℤˣ) × (H → ℤˣ)) : ℝ :=
  -(∑ i, ∑ a, W i a * (spin s.1 i * spin s.2 a)) - ∑ i, b i * spin s.1 i
    - ∑ a, c a * spin s.2 a

/-- The local field `∑_i W_ia v_i + c_a` at the hidden neuron `a`. -/
def hiddenField (W : V → H → ℝ) (c : H → ℝ) (v : V → ℤˣ) (a : H) : ℝ :=
  (∑ i, W i a * spin v i) + c a

/-- The distribution of the hidden layer given that the visible layer is in the state `v`. -/
noncomputable def hiddenConditional (β : ℝ) (W : V → H → ℝ) (b : V → ℝ) (c : H → ℝ)
    (v : V → ℤˣ) (h : H → ℤˣ) : ℝ :=
  canonical (bipartiteEnergy W b c) β (v, h)
    / ∑ h', canonical (bipartiteEnergy W b c) β (v, h')

variable (β : ℝ) (W : V → H → ℝ) (b : V → ℝ) (c : H → ℝ) (v : V → ℤˣ)

/-- **Given the visible layer, the hidden neurons are independent**: the distribution is a product
with the factor `(1 + h_a tanh (β h_a)) / 2` for the neuron `a`. -/
theorem hiddenConditional_eq_prod (h : H → ℤˣ) :
    hiddenConditional β W b c v h
      = ∏ a, (1 + spin h a * tanh (β * hiddenField W c v a)) / 2 := by
  set x := fun a => β * hiddenField W c v a with hx
  have hw : ∀ h' : H → ℤˣ, exp (-β * bipartiteEnergy W b c (v, h'))
      = exp (β * ∑ i, b i * spin v i) * exp (∑ a, x a * signValue (h' a)) := fun h' => by
    rw [← exp_add]
    congr 1
    have e : ∑ a, x a * signValue (h' a)
        = β * ((∑ i, ∑ a, W i a * (spin v i * spin h' a)) + ∑ a, c a * spin h' a) := by
      rw [sum_comm, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun a _ => ?_
      have e1 : ∑ i, W i a * (spin v i * spin h' a) = (∑ i, W i a * spin v i) * spin h' a := by
        rw [sum_mul]
        exact sum_congr rfl fun i _ => by ring
      rw [e1, hx]
      simp only [hiddenField, spin]
      ring
    rw [e, bipartiteEnergy]
    ring
  have : Nonempty ((V → ℤˣ) × (H → ℤˣ)) := ⟨(v, h)⟩
  have hZ := (partitionFunction_pos (bipartiteEnergy W b c) β).ne'
  have hfac : ∀ a, (1 + spin h a * tanh (x a)) / 2
      = exp (x a * signValue (h a)) / (2 * cosh (x a)) := fun a => by
    have hc := (cosh_pos (x a)).ne'
    rw [exp_mul_signValue, tanh_eq_sinh_div_cosh, spin]
    field_simp
  change hiddenConditional β W b c v h = ∏ a, (1 + spin h a * tanh (x a)) / 2
  simp only [hiddenConditional, canonical, ← sum_div]
  rw [div_div_div_cancel_right₀ hZ]
  simp only [hw, ← mul_sum]
  rw [mul_div_mul_left _ _ (exp_ne_zero _), sum_exp_sum_signValue, exp_sum,
    ← prod_div_distrib]
  exact prod_congr rfl fun a _ => (hfac a).symm

/-- **The mean of a product of hidden neurons** is the product of their means `tanh (β h_a)`. -/
theorem sum_hiddenConditional_mul_prod_spin (A : Finset H) :
    ∑ h, hiddenConditional β W b c v h * ∏ a ∈ A, spin h a
      = ∏ a ∈ A, tanh (β * hiddenField W c v a) := by
  set t := fun a => tanh (β * hiddenField W c v a) with ht
  have e : ∀ h : H → ℤˣ, hiddenConditional β W b c v h * ∏ a ∈ A, spin h a
      = ∏ a, (1 + signValue (h a) * t a) / 2 * (if a ∈ A then signValue (h a) else 1) :=
    fun h => by
      rw [hiddenConditional_eq_prod, prod_mul_distrib, prod_ite_mem, univ_inter]
      rfl
  have f : ∀ a, ∑ u : ℤˣ, (1 + signValue u * t a) / 2 * (if a ∈ A then signValue u else 1)
      = if a ∈ A then t a else 1 := fun a => by
    rw [sum_units_int, signValue_one, signValue_neg_one]
    split_ifs <;> ring
  change _ = ∏ a ∈ A, t a
  simp only [e]
  rw [← Fintype.prod_sum (fun a (u : ℤˣ) =>
    (1 + signValue u * t a) / 2 * (if a ∈ A then signValue u else 1))]
  simp only [f, prod_ite_mem, univ_inter]

/-- **The mean of a hidden neuron** given the visible layer is `tanh (β h_a)`. -/
theorem sum_hiddenConditional_mul_spin (a : H) :
    ∑ h, hiddenConditional β W b c v h * spin h a = tanh (β * hiddenField W c v a) := by
  simpa using sum_hiddenConditional_mul_prod_spin β W b c v {a}

omit [DecidableEq V] [DecidableEq H] in
/-- Exchanging the two layers: the energy is that of the network with the transposed couplings, so
the statements above hold for the visible layer given the hidden one. -/
theorem bipartiteEnergy_swap (s : (V → ℤˣ) × (H → ℤˣ)) :
    bipartiteEnergy W b c s = bipartiteEnergy (fun a i => W i a) c b s.swap := by
  have e : ∑ i, ∑ a, W i a * (spin s.1 i * spin s.2 a)
      = ∑ a, ∑ i, W i a * (spin s.2 a * spin s.1 i) := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring
  simp only [bipartiteEnergy, Prod.fst_swap, Prod.snd_swap, e]
  ring

end PhysicsMath.StatisticalMechanics.NeuralNetworks
