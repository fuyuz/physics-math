module

public import PhysicsMath.AtomicPhysics.AtomsInFields.StarkLinear
public import PhysicsMath.AtomicPhysics.AtomsInFields.StarkQuadratic

/-!
# Light emitted by the hydrogen atom: the line Lyman `α`

In the dipole approximation an atom in an excited state emits a photon with the rate that
Fermi's golden rule gives. For the transition `2p → 1s` of hydrogen
`Γ = (2/3)⁸ α⁵ m c²/ħ`, a lifetime of 1.6 ns, while `2s → 1s` is forbidden.

## Physical assumptions
All are inputs that describe the system; no postulate is added.
- The hydrogen atom of `QuantumMechanics/Hydrogen/`, with a nucleus at rest and without spin.
- **The dipole approximation**: light couples to the atom through `-e x · E`.
- **The rate of the golden rule** (`DecayingStates/GoldenRule.lean` shows how such a rate arises for
  one decaying state): the rate into the solid angle `dΩ` with one polarization `ε` is
  `(2π/ħ) |g|² ρ`, with the coupling `|g|² = (ħω/(2 ε₀ V)) e² |ε · ⟨f|x|i⟩|²` to a mode in the
  volume `V` and the density of modes `ρ = V ω²/((2π)³ ħ c³)`. The product is
  `(α ω³/(2π c²)) |ε · ⟨f|x|i⟩|²` with `α = e²/(4π ε₀ ħ c)`. The sum over the two polarizations
  orthogonal to the direction `n` of the photon is `|d|² - |n · d|²`.
  This density and the sum over polarizations are not derived here; the integral over the
  directions is.
- In SI units `a₀ = c/(α ν)` and `ω = (3/8) α² ν` with `ν = m c²/ħ`.

## Main results
- `dipoleElement_one_s_two_p`: **`⟨1s|x_i|2p_j⟩ = δ_ij (128√2/243) a₀`**
- `sum_sq_dipoleElement_two_p`: **`Σ_i |⟨1s|x_i|2p⟩|² = (2¹⁵/3¹⁰) a₀²`** for every `2p` state
- `spontaneousEmissionRate_eq`: **`Γ = (4/3) α ω³ |d|²/c²`**
- `lymanAlphaRate_eq`: **`Γ = (2/3)⁸ α⁵ m c²/ħ`**
- `lymanAlpha_lifetime`: between 1.59 and 1.60 ns
- `dipoleElement_one_s_two_s`: `2s → 1s` is forbidden

## Not covered
The quantized electromagnetic field, the Lamb shift and line width, the recoil, the fine
structure, two-photon decay (which gives `2s` its lifetime).

## References
- P. A. M. Dirac, *The quantum theory of the emission and absorption of radiation*,
  Proc. R. Soc. Lond. A **114**, 243 (1927)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §36
- J. J. Sakurai, *Modern Quantum Mechanics*, §5
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ComplexConjugate Real

namespace PhysicsMath.AtomicPhysics.Transitions

open Mathematics QuantumMechanics.Hydrogen AtomsInFields

/-- **The matrix element of the position** `⟨φ|x_i|ψ⟩`. -/
noncomputable def dipoleElement (φ ψ : L²(ℝ³)) (i : Fin 3) : ℂ :=
  ∫ x : ℝ³, conj (φ x) * ((x i : ℂ) * ψ x)

/-- The state `Σ c_j 2p_j` of the level `2p`. -/
noncomputable def twoPState (c : Fin 3 → ℂ) : L²(ℝ³) := ∑ j, c j • levelTwoState j.succ

private theorem starkZero_ae :
    starkZero =ᵐ[volume] fun x => (groundNorm : ℂ) * (Real.exp (-1 * ‖x‖) : ℂ) := by
  filter_upwards [Lp.coeFn_smul (groundNorm : ℂ)
      (expState isSolidHarmonic_one.isHomogeneous 1),
    expState_ae isSolidHarmonic_one.isHomogeneous 1] with x h1 h2
  rw [starkZero, h1, Pi.smul_apply, h2, radialFun, polyFun_one, expRadial]
  simp

private theorem two_p_ae (j : Fin 3) :
    levelTwoState j.succ =ᵐ[volume] fun x =>
      (normP : ℂ) * (x j : ℂ) * (Real.exp (-(‖x‖ / 2)) : ℂ) := by
  have hl : levelTwoDegree j.succ = 1 := by fin_cases j <;> rfl
  have hh : levelTwoHarmonic j.succ = MvPolynomial.X j := by
    fin_cases j <;> simp [levelTwoHarmonic]
  have hp : levelTwoProfile j.succ = fun r => normP * Real.exp (-(r / 2)) := by
    fin_cases j <;> simp [levelTwoProfile]
  filter_upwards [levelTwoState_ae j.succ] with x h
  rw [h, radialFun, hh, hp, polyFun_X]
  push_cast
  ring

private theorem integrand_ae (i j : Fin 3) :
    (fun x : ℝ³ => conj (starkZero x) * ((x i : ℂ) * levelTwoState j.succ x))
      =ᵐ[volume] fun x => ((x i * x j
        * (groundNorm * normP * Real.exp (-(3 / 2) * ‖x‖)) : ℝ) : ℂ) := by
  filter_upwards [starkZero_ae, two_p_ae j] with x h1 h2
  have he : Real.exp (-(3 / 2) * ‖x‖) = Real.exp (-1 * ‖x‖) * Real.exp (-(‖x‖ / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h1, h2, he, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast
  ring

private theorem integrable_radial_part (i j : Fin 3) :
    Integrable fun x : ℝ³ => x i * x j * (groundNorm * normP * Real.exp (-(3 / 2) * ‖x‖)) := by
  refine ((integrable_coord_mul_coord i j (by norm_num : (0 : ℝ) < 3 / 2) 0).const_mul
    (groundNorm * normP)).congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [pow_zero, one_mul]
  ring

private theorem groundNorm_mul_normP : groundNorm * normP = (π * (4 * √2))⁻¹ := by
  have h : √π * √(32 * π) = π * (4 * √2) := by
    have h32 : √32 = 4 * √2 := by
      rw [show (32 : ℝ) = 4 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [Real.sqrt_mul (by positivity), h32]
    linear_combination (4 * √2) * Real.mul_self_sqrt Real.pi_pos.le
  rw [groundNorm, normP, ← mul_inv, h]

/-- **The dipole matrix elements of Lyman `α`**: `⟨1s|x_i|2p_j⟩ = δ_ij (128√2/243) a₀`. -/
theorem dipoleElement_one_s_two_p (i j : Fin 3) :
    dipoleElement starkZero (levelTwoState j.succ) i
      = if i = j then ((128 * √2 / 243 : ℝ) : ℂ) else 0 := by
  rw [dipoleElement, integral_congr_ae (integrand_ae i j), integral_complex_ofReal,
    integral_coord_sq_radial i j (f := fun r => groundNorm * normP * Real.exp (-(3 / 2) * r))
      (integrable_radial_part i j)]
  have hr : ∫ r in Set.Ioi (0 : ℝ), r ^ 4 * (groundNorm * normP * Real.exp (-(3 / 2) * r))
      = groundNorm * normP * (256 / 81) := by
    have e : ∀ r : ℝ, r ^ 4 * (groundNorm * normP * Real.exp (-(3 / 2) * r))
        = groundNorm * normP * (r ^ 4 * Real.exp (-(3 / 2) * r)) := fun r => by ring
    simp only [e]
    rw [integral_const_mul, integral_pow_exp (by norm_num)]
    norm_num [Nat.factorial]
  rw [hr]
  split_ifs
  · have h : 4 * π / 3 * (groundNorm * normP * (256 / 81)) = 128 * √2 / 243 := by
      have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h2' : √2 ≠ 0 := by positivity
      have hπ := Real.pi_ne_zero
      rw [groundNorm_mul_normP]
      field_simp
      linear_combination (-31104 : ℝ) * h2
    rw [h]
  · rw [zero_mul, Complex.ofReal_zero]

private theorem dipoleElement_twoPState (c : Fin 3 → ℂ) (i : Fin 3) :
    dipoleElement starkZero (twoPState c) i = c i * ((128 * √2 / 243 : ℝ) : ℂ) := by
  have hint : ∀ j, Integrable fun x : ℝ³ =>
      c j * (conj (starkZero x) * ((x i : ℂ) * levelTwoState j.succ x)) := fun j =>
    (((integrable_radial_part i j).ofReal (𝕜 := ℂ)).congr (integrand_ae i j).symm).const_mul _
  have h : dipoleElement starkZero (twoPState c) i
      = ∑ j, c j * dipoleElement starkZero (levelTwoState j.succ) i := by
    simp only [dipoleElement, ← integral_const_mul]
    rw [← integral_finsetSum _ fun j _ => hint j]
    refine integral_congr_ae ?_
    have hs : ∀ᵐ x : ℝ³, twoPState c x = ∑ j, c j * levelTwoState j.succ x := by
      filter_upwards [Lp.coeFn_add (c 0 • levelTwoState (Fin.succ 0)
          + c 1 • levelTwoState (Fin.succ 1)) (c 2 • levelTwoState (Fin.succ 2)),
        Lp.coeFn_add (c 0 • levelTwoState (Fin.succ 0)) (c 1 • levelTwoState (Fin.succ 1)),
        Lp.coeFn_smul (c 0) (levelTwoState (Fin.succ 0)),
        Lp.coeFn_smul (c 1) (levelTwoState (Fin.succ 1)),
        Lp.coeFn_smul (c 2) (levelTwoState (Fin.succ 2))] with x h1 h2 h3 h4 h5
      rw [twoPState, Fin.sum_univ_three, Fin.sum_univ_three, h1, Pi.add_apply, h2, Pi.add_apply,
        h3, h4, h5]
      rfl
    filter_upwards [hs] with x hx
    rw [hx, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h]
  simp only [dipoleElement_one_s_two_p, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_eq_left]

/-- **The strength of Lyman `α`** is the same for all states of the level `2p`, in particular for
`m = 0, ±1`: `Σ_i |⟨1s|x_i|ψ⟩|² = (2¹⁵/3¹⁰) a₀²`. -/
theorem sum_sq_dipoleElement_two_p (c : Fin 3 → ℂ) (hc : ∑ j, ‖c j‖ ^ 2 = 1) :
    ∑ i, ‖dipoleElement starkZero (twoPState c) i‖ ^ 2 = 2 ^ 15 / 3 ^ 10 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have e : ∀ i, ‖dipoleElement starkZero (twoPState c) i‖ ^ 2 = ‖c i‖ ^ 2 * (2 ^ 15 / 3 ^ 10) := by
    intro i
    rw [dipoleElement_twoPState, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      div_pow, mul_pow, h2]
    ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_mul, hc, one_mul]

/-- **`2s → 1s` is forbidden**: the matrix elements of the position vanish. -/
theorem dipoleElement_one_s_two_s (i : Fin 3) :
    dipoleElement starkZero (levelTwoState 0) i = 0 := by
  have h := integral_coord_mul_radial_eq_zero (isSolidHarmonic_levelTwoHarmonic 0)
    isSolidHarmonic_one (l := levelTwoDegree 0) (l' := 0) (by simp [levelTwoDegree])
    (by simp [levelTwoDegree]) (fun r => (levelTwoProfile 0 r : ℂ))
    (fun r => ((groundNorm * Real.exp (-1 * r) : ℝ) : ℂ)) i
  rw [dipoleElement, ← h]
  refine integral_congr_ae ?_
  filter_upwards [starkZero_ae, levelTwoState_ae 0] with x h1 h2
  rw [h1, h2, radialFun, polyFun_one]
  push_cast
  ring_nf

/-- **The rate of spontaneous emission** in the dipole approximation: the integral over the
directions `n` of the photon of the golden-rule rate `(α ω³/(2π c²)) (|d|² - |n · d|²)`, summed
over the two polarizations. -/
noncomputable def spontaneousEmissionRate (α c ω : ℝ) (d : Fin 3 → ℂ) : ℝ :=
  ∫ n, α * ω ^ 3 / (2 * π * c ^ 2) * ((∑ i, ‖d i‖ ^ 2) - ‖∑ i, (n i : ℂ) * d i‖ ^ 2)
    ∂sphereMeasure 3

/-- **The rate of spontaneous emission** is `Γ = (4/3) α ω³ |d|²/c²`. -/
theorem spontaneousEmissionRate_eq (α c ω : ℝ) (d : Fin 3 → ℂ) :
    spontaneousEmissionRate α c ω d = 4 / 3 * α * ω ^ 3 * (∑ i, ‖d i‖ ^ 2) / c ^ 2 := by
  set u : Space3 := fun i => (d i).re with hu
  set v : Space3 := fun i => (d i).im with hv
  have hsum : ∑ i, ‖d i‖ ^ 2 = u ⬝ᵥ u + v ⬝ᵥ v := by
    simp only [dotProduct, ← Finset.sum_add_distrib, hu, hv]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.sq_norm, Complex.normSq_apply]
  have hn : ∀ n : Space3, ‖∑ i, (n i : ℂ) * d i‖ ^ 2 = (n ⬝ᵥ u) ^ 2 + (n ⬝ᵥ v) ^ 2 := by
    intro n
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul, dotProduct, hu, hv]
    ring
  have e : ∀ n : Space3, (∑ i, ‖d i‖ ^ 2) - ‖∑ i, (n i : ℂ) * d i‖ ^ 2
      = (u ⬝ᵥ u - (n ⬝ᵥ u) * (n ⬝ᵥ u)) + (v ⬝ᵥ v - (n ⬝ᵥ v) * (n ⬝ᵥ v)) := by
    intro n
    rw [hsum, hn]
    ring
  have hint : ∀ w : Space3, Integrable (fun n : Space3 => w ⬝ᵥ w - (n ⬝ᵥ w) * (n ⬝ᵥ w))
      (sphereMeasure 3) := by
    intro w
    have h : ∀ n : Space3, (n ⬝ᵥ w) * (n ⬝ᵥ w) = ∑ i, ∑ j, w i * w j * (n i * n j) := by
      intro n
      simp only [dotProduct, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [h]
    exact (integrable_const _).sub (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => (integrable_sphereMeasure_mul i j).const_mul _)
  rw [spontaneousEmissionRate]
  simp only [e]
  rw [integral_const_mul, integral_add (hint u) (hint v), integral_sphereMeasure_transverse,
    integral_sphereMeasure_transverse, hsum]
  have := Real.pi_ne_zero
  field_simp
  ring

/-- The rate of `2p → 1s` in SI units, for `ν = m c²/ħ`: the frequency is `(3/8) α² ν`, the
difference of the energies `-1/8` and `-1/2` in units of `α² m c²`, and the Bohr radius is
`c/(α ν)`. -/
noncomputable def lymanAlphaRate (α c ν : ℝ) (a : Fin 3 → ℂ) : ℝ :=
  spontaneousEmissionRate α c (3 / 8 * α ^ 2 * ν)
    fun i => ((c / (α * ν) : ℝ) : ℂ) * dipoleElement starkZero (twoPState a) i

/-- **The rate of Lyman `α`** is `Γ = (2/3)⁸ α⁵ m c²/ħ`, for every normalized state of the level
`2p`. -/
theorem lymanAlphaRate_eq {α c ν : ℝ} (hα : α ≠ 0) (hc : c ≠ 0) (hν : ν ≠ 0)
    (a : Fin 3 → ℂ) (ha : ∑ j, ‖a j‖ ^ 2 = 1) :
    lymanAlphaRate α c ν a = (2 / 3) ^ 8 * α ^ 5 * ν := by
  have h : ∑ i, ‖((c / (α * ν) : ℝ) : ℂ) * dipoleElement starkZero (twoPState a) i‖ ^ 2
      = (c / (α * ν)) ^ 2 * (2 ^ 15 / 3 ^ 10) := by
    simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← Finset.mul_sum, sum_sq_dipoleElement_two_p a ha]
  rw [lymanAlphaRate, spontaneousEmissionRate_eq, h]
  field_simp
  ring

/-- **The lifetime of the state `2p` of hydrogen is between 1.59 and 1.60 ns**, for
`α = 1/137.035999`, `m c² = 510998.95 eV` and `ħ = 6.582119569·10⁻¹⁶ eV s`. -/
theorem lymanAlpha_lifetime {c : ℝ} (hc : c ≠ 0) (a : Fin 3 → ℂ) (ha : ∑ j, ‖a j‖ ^ 2 = 1) :
    (lymanAlphaRate (1 / 137.035999) c (510998.95 / 6.582119569e-16) a)⁻¹
      ∈ Set.Ioo (1.59e-9 : ℝ) 1.60e-9 := by
  rw [lymanAlphaRate_eq (by norm_num) hc (by norm_num) a ha]
  constructor <;> norm_num

end PhysicsMath.AtomicPhysics.Transitions
