module

public import Mathlib.Analysis.SpecificLimits.Basic
public import PhysicsMath.Optics.Polarization.Stokes

/-!
# Wave plates and polarizers

A thin plate that delays one component of the Jones vector with respect to the other, and a
polarizer that keeps only the component along its axis, act on the amplitude as `2 × 2` matrices.

## Physical assumptions
Those of `Polarization/Stokes.lean`. The action of the elements is an input that describes them: a
**retarder** with its axis along `x` multiplies by `diag(e^{-iδ/2}, e^{iδ/2})`, an ideal
**polarizer** projects onto its axis, and an element whose axis is turned by `α` acts as the turned
matrix. Reflections at the surfaces, losses and the phase that is common to both components are
left out.

Not covered: the dependence of the retardation on frequency and on the angle of incidence, and
reflection at the faces of the plates.

## Main results
- `stokes_retarder`: a retarder turns the sphere of Poincaré by `δ` about the first axis
- `halfWave_linearJones`: a half-wave plate at `α` turns linear polarization at `β` into `2α - β`
- `quarterWave_linearJones`: a quarter-wave plate at `45°` to a linear polarization makes it
  circular
- `intensity_polarizer_linearJones`: **Malus' law** `cos²`
- `intensity_three_polarizers`: a third polarizer between two crossed ones lets light through
- `intensity_polarizerChain`, `tendsto_intensity_polarizerChain`: `N` polarizers that turn the
  direction by `90°` transmit `cos^{2N}(π/2N)`, which tends to `1`

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
- R. C. Jones, *A New Calculus for the Treatment of Optical Systems I*, J. Opt. Soc. Am. **31**,
  488 (1941)
-/

@[expose] public section

open Complex Filter
open scoped Matrix ComplexConjugate Topology Real

namespace PhysicsMath.Optics.Polarization

/-- The matrix that turns the axes by the angle `α`. -/
noncomputable def turn (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos α : ℂ), -(Real.sin α : ℂ); (Real.sin α : ℂ), (Real.cos α : ℂ)]

/-- A **retarder** with its axis along `x`: the phases of `x` and `y` differ by `δ` afterwards. -/
noncomputable def retarder (δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (-(I * δ / 2)), 0; 0, exp (I * δ / 2)]

/-- A **wave plate**: a retarder whose axis is at the angle `α` to the `x` axis. -/
noncomputable def wavePlate (α δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  turn α * retarder δ * turn (-α)

/-- A **polarizer** whose axis is at the angle `α`: the projection onto `(cos α, sin α)`. -/
noncomputable def polarizer (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (linearJones α) (linearJones α)

theorem turn_mulVec_linearJones (α β : ℝ) :
    turn α *ᵥ linearJones β = linearJones (α + β) := by
  funext i
  fin_cases i <;>
    simp [turn, linearJones, -ofReal_cos, -ofReal_sin, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Real.cos_add, Real.sin_add]
  ring

theorem turn_add (α β : ℝ) : turn (α + β) = turn α * turn β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turn, -ofReal_cos, -ofReal_sin, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add,
      Real.sin_add] <;> ring

theorem turn_mulVec (α : ℝ) (ψ : Jones) :
    turn α *ᵥ ψ = ![(Real.cos α : ℂ) * ψ 0 - (Real.sin α : ℂ) * ψ 1,
      (Real.sin α : ℂ) * ψ 0 + (Real.cos α : ℂ) * ψ 1] := by
  funext i
  fin_cases i <;> simp [turn, -ofReal_cos, -ofReal_sin, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, sub_eq_add_neg]

theorem retarder_mulVec (δ : ℝ) (ψ : Jones) :
    retarder δ *ᵥ ψ = ![exp (-(I * δ / 2)) * ψ 0, exp (I * δ / 2) * ψ 1] := by
  funext i
  fin_cases i <;> simp [retarder, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- **A retarder turns the sphere of Poincaré** by the angle `δ` about the first axis. -/
theorem stokes_retarder (δ : ℝ) (ψ : Jones) :
    stokes (retarder δ *ᵥ ψ)
      = ![stokes ψ 0, Real.cos δ * stokes ψ 1 - Real.sin δ * stokes ψ 2,
        Real.sin δ * stokes ψ 1 + Real.cos δ * stokes ψ 2] := by
  have hn : ∀ t : ℝ, normSq (exp (I * t / 2)) = 1 ∧ normSq (exp (-(I * t / 2))) = 1 := by
    intro t
    constructor <;> rw [normSq_eq_norm_sq, norm_exp] <;> simp
  have hc : conj (exp (-(I * δ / 2)) * ψ 0) * (exp (I * δ / 2) * ψ 1)
      = exp (δ * I) * (conj (ψ 0) * ψ 1) := by
    have h : conj (exp (-(I * δ / 2))) = exp (I * δ / 2) := by
      rw [← exp_conj]
      simp [neg_div, map_ofNat]
    have h2 : exp (δ * I) = exp (I * δ / 2) * exp (I * δ / 2) := by
      rw [← exp_add]
      ring_nf
    rw [map_mul, h, h2]
    ring
  rw [retarder_mulVec]
  funext i
  fin_cases i <;>
    simp only [stokes, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, hc]
  · rw [normSq_mul, normSq_mul, (hn δ).1, (hn δ).2, one_mul, one_mul]
  · rw [mul_re (exp _), exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  · rw [mul_im (exp _), exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring

theorem exp_half_pi : exp (-(I * (π : ℝ) / 2)) = -I ∧ exp (I * (π : ℝ) / 2) = I := by
  have h : I * (π : ℝ) / 2 = π / 2 * I := by ring
  refine ⟨?_, by rw [h, exp_pi_div_two_mul_I]⟩
  rw [h, exp_neg, exp_pi_div_two_mul_I, inv_I]

/-- **A half-wave plate** at the angle `α` turns linear polarization at `β` into linear
polarization at `2α - β`. -/
theorem halfWave_linearJones (α β : ℝ) :
    wavePlate α π *ᵥ linearJones β = (-I) • linearJones (2 * α - β) := by
  have h : retarder π *ᵥ linearJones (-α + β) = (-I) • linearJones (α - β) := by
    rw [retarder_mulVec, exp_half_pi.1, exp_half_pi.2]
    have e : -α + β = -(α - β) := by ring
    rw [e]
    funext i
    fin_cases i <;> simp [linearJones, -ofReal_cos, -ofReal_sin, -ofReal_sub, -neg_sub]
  rw [wavePlate, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, turn_mulVec_linearJones, h,
    Matrix.mulVec_smul, turn_mulVec_linearJones]
  congr 2
  ring

/-- **A quarter-wave plate** whose axis is at `45°` to a linear polarization makes it circular. -/
theorem quarterWave_linearJones (β : ℝ) :
    wavePlate (β + π / 4) (π / 2) *ᵥ linearJones β
      = (exp (β * I) * (√2 / 2 : ℝ)) • ![1, -I] := by
  have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  have hl : linearJones (-(β + π / 4) + β) = ((√2 / 2 : ℝ) : ℂ) • ![1, -1] := by
    have e : -(β + π / 4) + β = -(π / 4) := by ring
    rw [e]
    funext i
    fin_cases i <;> simp [linearJones, -ofReal_cos, -ofReal_sin, -ofReal_div]
  have hp : exp (I * ((π / 2 : ℝ) : ℂ) / 2) = ((√2 / 2 : ℝ) : ℂ) * (1 + I) ∧
      exp (-(I * ((π / 2 : ℝ) : ℂ) / 2)) = ((√2 / 2 : ℝ) : ℂ) * (1 - I) := by
    have e : I * ((π / 2 : ℝ) : ℂ) / 2 = ((π / 4 : ℝ) : ℂ) * I := by push_cast; ring
    have e' : -(I * ((π / 2 : ℝ) : ℂ) / 2) = ((-(π / 4) : ℝ) : ℂ) * I := by
      push_cast; ring
    constructor
    · rw [e, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
      ring
    · rw [e', exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg,
        Real.cos_pi_div_four, Real.sin_pi_div_four, ofReal_neg]
      ring
  have h1 : turn (π / 4) *ᵥ (retarder (π / 2) *ᵥ (((√2 / 2 : ℝ) : ℂ) • ![1, -1]))
      = ((√2 / 2 : ℝ) : ℂ) • ![1, -I] := by
    rw [retarder_mulVec, turn_mulVec, Real.cos_pi_div_four, Real.sin_pi_div_four, hp.1, hp.2]
    funext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> push_cast
    · linear_combination (((√2 : ℝ) : ℂ) / 4) * h2
    · linear_combination (-(I * ((√2 : ℝ) : ℂ)) / 4) * h2
  have h3 : turn β *ᵥ ![1, -I] = exp (β * I) • ![1, -I] := by
    rw [turn_mulVec, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
    funext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
    · ring
    · linear_combination ((Real.sin β : ℂ)) * I_sq
  rw [wavePlate, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, turn_mulVec_linearJones, hl,
    turn_add,
    ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h3, smul_smul, mul_comm]

/-! ### Polarizers -/

/-- A polarizer at `α` lets linear polarization at `β` through with the amplitude `cos (α - β)`. -/
theorem polarizer_mulVec_linearJones (α β : ℝ) :
    polarizer α *ᵥ linearJones β = (Real.cos (α - β) : ℂ) • linearJones α := by
  funext i
  fin_cases i <;>
    simp [polarizer, Matrix.vecMulVec, Matrix.mulVec, dotProduct, linearJones, -ofReal_cos,
      -ofReal_sin, -ofReal_sub, Fin.sum_univ_two, Real.cos_sub] <;> push_cast <;> ring

/-- **Malus' law**: behind a polarizer at `α`, light of unit intensity that is polarized at `β`
has the intensity `cos² (α - β)`. -/
theorem intensity_polarizer_linearJones (α β : ℝ) :
    intensity (polarizer α *ᵥ linearJones β) = Real.cos (α - β) ^ 2 := by
  rw [polarizer_mulVec_linearJones, intensity_smul, intensity_linearJones, normSq_ofReal, mul_one,
    sq]

/-- Behind two crossed polarizers no light is left, but with a third one at the angle `θ` between
them the intensity is `sin² 2θ / 4`. -/
theorem intensity_three_polarizers (θ : ℝ) :
    polarizer (π / 2) *ᵥ linearJones 0 = 0 ∧
      intensity (polarizer (π / 2) *ᵥ (polarizer θ *ᵥ linearJones 0))
        = Real.sin (2 * θ) ^ 2 / 4 := by
  constructor
  · rw [polarizer_mulVec_linearJones, sub_zero, Real.cos_pi_div_two, ofReal_zero, zero_smul]
  · rw [polarizer_mulVec_linearJones, Matrix.mulVec_smul, intensity_smul,
      intensity_polarizer_linearJones, normSq_ofReal, sub_zero, Real.cos_pi_div_two_sub,
      Real.sin_two_mul]
    ring

/-- The light behind `n` polarizers at the angles `θ, 2θ, …, nθ`. -/
noncomputable def polarizerChain (θ : ℝ) : ℕ → Jones → Jones
  | 0, ψ => ψ
  | n + 1, ψ => polarizer ((n + 1) * θ) *ᵥ polarizerChain θ n ψ

theorem polarizerChain_linearJones (θ : ℝ) (n : ℕ) :
    polarizerChain θ n (linearJones 0) = (Real.cos θ : ℂ) ^ n • linearJones (n * θ) := by
  induction n with
  | zero => simp [polarizerChain]
  | succ n ih =>
    have h : ((n : ℝ) + 1) * θ - n * θ = θ := by ring
    rw [polarizerChain, ih, Matrix.mulVec_smul, polarizer_mulVec_linearJones, smul_smul, h,
      pow_succ, Nat.cast_add_one]

theorem intensity_polarizerChain (θ : ℝ) (n : ℕ) :
    intensity (polarizerChain θ n (linearJones 0)) = Real.cos θ ^ (2 * n) := by
  rw [polarizerChain_linearJones, intensity_smul, intensity_linearJones, mul_one, map_pow,
    normSq_ofReal, ← sq, pow_mul]

/-- `N` polarizers that together turn the direction by `90°`: the light leaves them polarized at
`90°`, and its intensity `cos^{2N}(π/2N)` tends to `1`. -/
theorem tendsto_intensity_polarizerChain :
    (∀ N : ℕ, N ≠ 0 → polarizerChain (π / (2 * N)) N (linearJones 0)
      = (Real.cos (π / (2 * N)) : ℂ) ^ N • linearJones (π / 2)) ∧
    Tendsto (fun N : ℕ => intensity (polarizerChain (π / (2 * N)) N (linearJones 0)))
      atTop (𝓝 1) := by
  constructor
  · intro N hN
    have h : (N : ℝ) * (π / (2 * N)) = π / 2 := by
      field_simp
    rw [polarizerChain_linearJones, h]
  simp only [intensity_polarizerChain]
  have hl : Tendsto (fun N : ℕ => 1 - π ^ 2 / 4 / (N : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_div_atTop_nhds_zero_nat (π ^ 2 / 4))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_
    (Eventually.of_forall fun N => ?_)
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    set x := π / (2 * N) with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 1 := by
      rw [hx, div_le_one (by positivity)]
      linarith [Real.pi_le_four]
    have hb := one_add_mul_le_pow (a := -(x ^ 2 / 2)) (by nlinarith) (2 * N)
    have hcos := Real.one_sub_sq_div_two_le_cos (x := x)
    refine le_trans (le_of_eq ?_) (hb.trans (pow_le_pow_left₀ (by nlinarith) (by linarith) _))
    rw [hx]
    push_cast
    field_simp
    ring
  · rw [pow_mul]
    exact pow_le_one₀ (sq_nonneg _) (Real.cos_sq_le_one _)

end PhysicsMath.Optics.Polarization
