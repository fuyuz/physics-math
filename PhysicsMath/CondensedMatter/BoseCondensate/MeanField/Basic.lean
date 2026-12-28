module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import PhysicsMath.Mathematics.TensorPowerOperators
public import PhysicsMath.QuantumMechanics.Foundations.NormConservation

/-!
# `N` interacting bosons and the equation of Hartree

`N` bosons move on a finite set `ι` of sites. A state is a vector of `ℂ^(Fin N → ι)` that does not
change if the particles are permuted. The Hamiltonian is
`H_N = ∑_j h_j + (1/(N-1)) ∑_{i<j} w(x_i, x_j)`: every particle moves with the one-particle matrix
`h`, and every pair interacts with the function `w`, weakened by `1/(N-1)` so that the interaction
energy of one particle stays bounded as `N` grows (mean-field scaling). The equation of the
condensate is the equation of Hartree
`iħ φ' x = (h φ) x + (∑_y w x y |φ y|²) φ x`
for one function `φ` on the sites. For `w x y = g δ_xy` it is the discrete equation of Gross and
Pitaevskii `iħ φ' = h φ + g |φ|² φ`, and `H_N` is the Hubbard Hamiltonian of bosons with
`U = g/(N-1)`.

## Physical assumptions
- Quantum mechanics: the Schrödinger equation (`IsSchrodingerEvolution`).
- That the particles are bosons, that is, that their state vector is symmetric.
- The Hamiltonian, with `h` Hermitian and `w` real and symmetric, is an input that describes the
  system. So is the factor `1/(N-1)`.

The equation of Hartree is a predicate (`SolvesHartree`); it is not assumed to describe nature.
`Depletion.lean` proves that it follows from the Schrödinger equation as `N → ∞`.

## Main definitions
- `interaction w`, `nBodyOperator h w`, `nBodyHamiltonian`: `H_N`
- `occupation x`: the number `n_x` of particles at the site `x`
- `contact g`: the interaction `g δ_xy`
- `meanPotential w φ`, `hartreeMatrix h w φ`, `SolvesHartree`

## Main results
- `permFactors_nBodyOperator`: `H_N` commutes with permutations
- `isSymmetricVector_of_schrodinger`: the Schrödinger evolution keeps the symmetry
- `occupation_eq_sum`: `n_x` as a sum of one-particle operators
- `coordMul_interaction_contact`: for `w = g δ` the interaction is
  `(g/(2(N-1))) ∑_x n_x (n_x - 1)`

## Not covered
- A contact interaction in the continuum, with the scattering length (Erdős, Schlein and Yau).
- Infinitely many sites, and unbounded `h` or `w`.

## References
- P. Pickl, *A simple derivation of mean field limits for quantum systems*, Lett. Math. Phys. **97**,
  151 (2011)
- H. Spohn, *Kinetic equations from Hamiltonian dynamics: Markovian limits*, Rev. Mod. Phys. **52**,
  569 (1980)
-/

@[expose] public section

open scoped InnerProductSpace Matrix
open Matrix PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Foundations

namespace PhysicsMath.CondensedMatter.BoseCondensate

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N : ℕ}

/-! ### The Hamiltonian of `N` particles -/

/-- The potential energy `(1/(N-1)) ∑_{i<j} w(x_i, x_j)` of the particles at the sites `x`. -/
noncomputable def interaction (w : ι → ι → ℝ) (x : Fin N → ι) : ℝ :=
  ((N : ℝ) - 1)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, w (x i) (x j)

/-- The Hamiltonian `∑_j h_j + (1/(N-1)) ∑_{i<j} w(x_i, x_j)` of `N` particles, as an operator. -/
noncomputable def nBodyOperator (h : Matrix ι ι ℂ) (w : ι → ι → ℝ) :
    PowerSpace ι N →L[ℂ] PowerSpace ι N :=
  ∑ j, atFactor j h + coordMul (interaction w)

/-- The Hamiltonian of `N` particles as an observable, for a Hermitian `h`. -/
noncomputable def nBodyHamiltonian (N : ℕ) {h : Matrix ι ι ℂ} (hh : h.IsHermitian)
    (w : ι → ι → ℝ) : Observable (PowerSpace ι N) :=
  ⟨nBodyOperator h w, by
    refine IsSelfAdjoint.add ?_ (isSelfAdjoint_coordMul _)
    refine isSelfAdjoint_sum _ fun j _ => ?_
    have hsa : IsSelfAdjoint h := hh
    exact hsa.map (atFactor j)⟩

/-- Twice a sum over the pairs `i < j` of a symmetric quantity is the sum over the ordered pairs of
different particles. -/
theorem two_mul_sum_Ioi (f : Fin N → Fin N → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j = ∑ i, ∑ j, if i = j then 0 else f i j := by
  have h1 : ∑ i, ∑ j ∈ Finset.Ioi i, f i j = ∑ i, ∑ j, if i < j then f i j else 0 :=
    Finset.sum_congr rfl fun i _ => by
      rw [← Finset.sum_filter, Finset.filter_lt_eq_Ioi]
  have h2 : ∑ i, ∑ j, (if i < j then f i j else 0) = ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hf]
  rw [two_mul, h1]
  nth_rewrite 2 [h2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_right h.ne, add_zero]
  · subst h; simp
  · rw [ite_eq_right h.not_gt, ite_eq_left h, ite_eq_right h.ne', zero_add]

omit [Fintype ι] [DecidableEq ι] in
/-- The potential energy does not change if the particles are permuted. -/
theorem interaction_comp_perm {w : ι → ι → ℝ} (hw : ∀ a b, w a b = w b a) (x : Fin N → ι)
    (σ : Equiv.Perm (Fin N)) : interaction w (x ∘ σ) = interaction w x := by
  have h : ∀ y : Fin N → ι, 2 * ∑ i, ∑ j ∈ Finset.Ioi i, w (y i) (y j)
      = ∑ i, ∑ j, if i = j then 0 else w (y i) (y j) := fun y =>
    two_mul_sum_Ioi _ fun _ _ => hw _ _
  have h2 : ∑ i, ∑ j, (if i = j then 0 else w (x (σ i)) (x (σ j)))
      = ∑ i, ∑ j, if i = j then 0 else w (x i) (x j) := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j, if i = j then 0 else w (x i) (x j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp σ (fun j => if σ i = j then 0 else w (x (σ i)) (x j))]
    simp only [σ.injective.eq_iff]
  rw [interaction, interaction]
  refine congrArg _ (mul_left_cancel₀ (two_ne_zero' ℝ) ?_)
  rw [h, h]
  exact h2

/-- **The Hamiltonian commutes with permutations** of the particles. -/
theorem permFactors_nBodyOperator (h : Matrix ι ι ℂ) {w : ι → ι → ℝ} (hw : ∀ a b, w a b = w b a)
    (σ : Equiv.Perm (Fin N)) (ψ : PowerSpace ι N) :
    permFactors σ (nBodyOperator h w ψ) = nBodyOperator h w (permFactors σ ψ) := by
  have h1 : permFactors σ ((∑ j, atFactor j h) ψ) = (∑ j, atFactor j h) (permFactors σ ψ) := by
    simp only [_root_.sum_apply, map_sum, permFactors_atFactor]
    exact Equiv.sum_comp σ fun j => atFactor j h (permFactors σ ψ)
  have h2 : (fun x : Fin N → ι => interaction w (x ∘ σ)) = interaction w :=
    funext fun x => interaction_comp_perm hw x σ
  simp only [nBodyOperator, _root_.add_apply, map_add, h1, permFactors_coordMul, h2]

/-- **The Schrödinger evolution keeps the symmetry**: a state of bosons stays one. -/
theorem isSymmetricVector_of_schrodinger {ħ : ℝ} {h : Matrix ι ι ℂ} {hh : h.IsHermitian}
    {w : ι → ι → ℝ} (hw : ∀ a b, w a b = w b a) {ψ : ℝ → PowerSpace ι N}
    (hψ : IsSchrodingerEvolution ħ (nBodyHamiltonian N hh w) ψ) (h0 : IsSymmetricVector (ψ 0))
    (t : ℝ) : IsSymmetricVector (ψ t) := by
  intro σ
  let U : PowerSpace ι N →L[ℂ] PowerSpace ι N :=
    (permFactors σ).toContinuousLinearEquiv.toContinuousLinearMap
  have hU : ∀ s, HasDerivAt (fun r => U (ψ r) - ψ r) (U (deriv ψ s) - deriv ψ s) s := fun s =>
    (((U.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (hψ.differentiable s).hasDerivAt)).sub (hψ.differentiable s).hasDerivAt
  have hχ : IsSchrodingerEvolution ħ (nBodyHamiltonian N hh w) fun r => U (ψ r) - ψ r := by
    refine ⟨hψ.hbar_pos, fun s => (hU s).differentiableAt, fun s => ?_⟩
    have hs : (Complex.I * ħ) • deriv ψ s = nBodyOperator h w (ψ s) := hψ.schrodinger s
    have hc : U (nBodyOperator h w (ψ s)) = nBodyOperator h w (U (ψ s)) :=
      permFactors_nBodyOperator h hw σ (ψ s)
    change _ = nBodyOperator h w (U (ψ s) - ψ s)
    rw [(hU s).deriv, smul_sub, ← map_smul U, hs, map_sub, hc]
  have h1 := hχ.norm_eq t 0
  have h2 : U (ψ 0) = ψ 0 := h0 σ
  rw [h2, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h1
  exact h1

/-! ### The number of particles at a site -/

/-- The operator `n_x` that counts the particles at the site `x`. -/
noncomputable def occupation (a : ι) : PowerSpace ι N →L[ℂ] PowerSpace ι N :=
  coordMul fun x => (Finset.univ.filter fun j => x j = a).card

/-- `n_a` is the sum over the particles of the projection `|a⟩⟨a|`. -/
theorem occupation_eq_sum (a : ι) :
    occupation (N := N) a = ∑ j, atFactor j (diagonal fun b => ((if b = a then 1 else 0 : ℝ) : ℂ))
    := by
  refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun x => ?_
  simp only [atFactor_diagonal, occupation, _root_.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    coordMul_apply, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, Finset.sum_boole]

/-- The **contact interaction** `w a b = g δ_ab`: particles interact only on the same site. -/
def contact (g : ℝ) (a b : ι) : ℝ := if a = b then g else 0

/-- The potential energy of the contact interaction is `(g/(2(N-1))) ∑_a n_a (n_a - 1)`. -/
theorem interaction_contact (g : ℝ) (x : Fin N → ι) :
    interaction (contact g) x = g / (2 * ((N : ℝ) - 1))
      * ∑ a, ((Finset.univ.filter fun j => x j = a).card : ℝ)
        * ((Finset.univ.filter fun j => x j = a).card - 1) := by
  set n : ι → ℝ := fun a => (Finset.univ.filter fun j => x j = a).card with hn
  have hn' : ∀ a, n a = ∑ j, if x j = a then (1 : ℝ) else 0 := fun a => by
    rw [Finset.sum_boole]
  have h1 : ∑ a, n a = N := by
    simp only [hn']
    rw [Finset.sum_comm]
    simp
  have h2 : ∑ a, n a * n a = ∑ i, ∑ j, if x i = x j then (1 : ℝ) else 0 := by
    have : ∀ a, n a * n a = ∑ i, if x i = a then n a else 0 := fun a => by
      conv_lhs => arg 1; rw [hn' a]
      rw [Finset.sum_mul]
      simp only [ite_mul, one_mul, zero_mul]
    simp only [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), hn']
    simp only [eq_comm]
  have h3 : ∑ i, ∑ j, (if i = j then 0 else contact g (x i) (x j))
      = g * ∑ a, n a * (n a - 1) := by
    have : ∀ i j : Fin N, (if i = j then 0 else contact g (x i) (x j))
        = g * (if x i = x j then 1 else 0) - if i = j then g else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, contact]
    simp only [this, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub, mul_one, h2, h1]
    simp [mul_comm]
  have h4 := two_mul_sum_Ioi (N := N) (fun i j => contact g (x i) (x j)) fun i j => by
    simp [contact, eq_comm]
  rw [h3] at h4
  rw [interaction, div_eq_mul_inv, mul_inv]
  linear_combination ((N : ℝ) - 1)⁻¹ / 2 * h4

/-- **The Hubbard Hamiltonian**: for the contact interaction, the potential part of `H_N` is
`(U/2) ∑_a n_a (n_a - 1)` with `U = g/(N-1)`. -/
theorem coordMul_interaction_contact (g : ℝ) :
    coordMul (N := N) (interaction (contact (ι := ι) g))
      = ((g / (2 * ((N : ℝ) - 1)) : ℝ) : ℂ) • ∑ a, occupation a * (occupation a - 1) := by
  refine ContinuousLinearMap.ext fun ψ => PiLp.ext fun x => ?_
  simp only [occupation, _root_.smul_apply, _root_.sum_apply, mul_apply_eq_comp, _root_.sub_apply,
    one_apply_eq_self, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, coordMul_apply,
    PiLp.sub_apply, smul_eq_mul, interaction_contact]
  rw [Complex.ofReal_mul, Complex.ofReal_sum, mul_assoc, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  rw [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-! ### The equation of the condensate -/

/-- The potential `V x = ∑_y w x y |φ y|²` that a particle feels in a condensate with the wave
function `φ`. -/
noncomputable def meanPotential (w : ι → ι → ℝ) (φ : EuclideanSpace ℂ ι) (a : ι) : ℝ :=
  ∑ b, w a b * ‖φ b‖ ^ 2

/-- The one-particle Hamiltonian `h + V` in a condensate with the wave function `φ`. -/
noncomputable def hartreeMatrix (h : Matrix ι ι ℂ) (w : ι → ι → ℝ) (φ : EuclideanSpace ℂ ι) :
    Matrix ι ι ℂ :=
  h + diagonal fun a => (meanPotential w φ a : ℂ)

/-- The **equation of Hartree** `iħ φ' = h φ + V φ`, `V x = ∑_y w x y |φ y|²`. -/
structure SolvesHartree (ħ : ℝ) (h : Matrix ι ι ℂ) (w : ι → ι → ℝ)
    (φ : ℝ → EuclideanSpace ℂ ι) : Prop where
  /-- The reduced Planck constant is positive. -/
  hbar_pos : 0 < ħ
  /-- The wave function is differentiable in time. -/
  differentiable : Differentiable ℝ φ
  /-- The equation at every time. -/
  eq : ∀ t, (Complex.I * ħ) • deriv φ t = toEuclideanCLM (𝕜 := ℂ) (hartreeMatrix h w (φ t)) (φ t)

theorem isHermitian_hartreeMatrix {h : Matrix ι ι ℂ} (hh : h.IsHermitian) (w : ι → ι → ℝ)
    (φ : EuclideanSpace ℂ ι) : (hartreeMatrix h w φ).IsHermitian := by
  refine hh.add (isHermitian_diagonal_of_self_adjoint _ ?_)
  funext a
  simp

/-- The derivative given by the equation of Hartree. -/
theorem SolvesHartree.hasDerivAt {ħ : ℝ} {h : Matrix ι ι ℂ} {w : ι → ι → ℝ}
    {φ : ℝ → EuclideanSpace ℂ ι} (hφ : SolvesHartree ħ h w φ) (t : ℝ) :
    HasDerivAt φ ((-(Complex.I / ħ)) •
      toEuclideanCLM (𝕜 := ℂ) (hartreeMatrix h w (φ t)) (φ t)) t := by
  have hħ : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hφ.hbar_pos.ne'
  have hc : -(Complex.I / ħ) * (Complex.I * ħ) = 1 := by
    field_simp
    rw [Complex.I_sq, neg_neg]
  rw [← hφ.eq t, smul_smul, hc, one_smul]
  exact (hφ.differentiable t).hasDerivAt

end PhysicsMath.CondensedMatter.BoseCondensate
