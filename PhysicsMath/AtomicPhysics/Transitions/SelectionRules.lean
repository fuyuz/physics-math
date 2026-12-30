module

public import PhysicsMath.Mathematics.SolidHarmonicOrthogonality
public import PhysicsMath.QuantumMechanics.Hydrogen.ExcitedStates

/-!
# The selection rule `Δl = ±1` in position space

The matrix elements of the position `x_i`, and so of the electric dipole moment, between two
states `P(x) f(|x|)` and `Q(x) g(|x|)` with solid harmonics of the degrees `l` and `l'` vanish
unless `l' = l ± 1`. In particular light in the dipole approximation connects only hydrogen
states with `|l - l'| = 1`.

## Physical assumptions
The states of a particle in a central potential have the form `P(x) f(|x|)`; this form is an input.
The hydrogen atom is that of `QuantumMechanics/Hydrogen/`. The dipole approximation (the coupling of
light to `x`) is an input, see `LightEmission.lean`.

## Main results
- `integral_coord_mul_radial_eq_zero`: **the selection rule** `Δl = ±1`
- `HydrogenAtom.integral_eigenstate_coord_eq_zero`: the same for the eigenstates of hydrogen
- `HydrogenAtom.integrable_eigenstate_coord`: the integral that defines the matrix element exists

## Not covered
The selection rules for `m` (see `TensorOperators.lean` and `WignerEckart.lean`), parity of states
of several particles and higher multipoles.

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §106, §107
- J. J. Sakurai, *Modern Quantum Mechanics*, §3.11, §5.7
-/

@[expose] public section

open MeasureTheory MvPolynomial
open scoped ComplexConjugate

namespace PhysicsMath.AtomicPhysics.Transitions

open Mathematics QuantumMechanics.Hydrogen

/-- **The selection rule `Δl = ±1`**: `∫ x_i P(x) f(|x|) conj(Q(x) g(|x|)) dx = 0` for solid
harmonics `P`, `Q` of the degrees `l`, `l'`, unless `l' = l + 1` or `l = l' + 1`. This holds for
all radial functions; if the integral does not converge, it is `0` by definition. -/
theorem integral_coord_mul_radial_eq_zero {p q : MvPolynomial (Fin 3) ℂ} {l l' : ℕ}
    (hp : IsSolidHarmonic l p) (hq : IsSolidHarmonic l' q) (h1 : l' ≠ l + 1) (h2 : l ≠ l' + 1)
    (f g : ℝ → ℂ) (i : Fin 3) :
    ∫ x : ℝ³, (x i : ℂ) * (polyFun p x * f ‖x‖) * conj (polyFun q x * g ‖x‖) = 0 := by
  set F : ℝ³ → ℂ := fun x => (x i : ℂ) * polyFun p x * conj (polyFun q x) with hF
  have e : ∀ x : ℝ³, (x i : ℂ) * (polyFun p x * f ‖x‖) * conj (polyFun q x * g ‖x‖)
      = F x * (f ‖x‖ * conj (g ‖x‖)) := fun x => by
    rw [hF, map_mul]
    ring
  simp only [e]
  refine integral_mul_radial_eq_zero (F := F) (m := 1 + l + l') (fun r n _ _ => ?_) ?_
    fun r => f r * conj (g r)
  · simp only [hF, polyFun_smul hp.isHomogeneous, polyFun_smul hq.isHomogeneous, map_mul,
      map_pow, Complex.conj_ofReal, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring
  · exact integral_sphere_coord_mul_eq_zero hp hq h1 h2 i

namespace HydrogenAtom

variable (o : QuantumMechanics.Hydrogen.HydrogenAtom) (hκ : 0 < o.coupling)
  {n n' l l' : ℕ} (hn : 0 < n) (hn' : 0 < n') {p q : MvPolynomial (Fin 3) ℂ}

/-- `conj ψ' x_i ψ` is integrable for two eigenstates of the hydrogen atom: their matrix element of
`x_i` exists. -/
theorem integrable_eigenstate_coord (hp : p.IsHomogeneous l) (hq : q.IsHomogeneous l')
    (i : Fin 3) :
    Integrable fun x : ℝ³ => conj (o.eigenstate hκ hn' hq x)
      * ((x i : ℂ) * o.eigenstate hκ hn hp x) := by
  have hX : (X i * p).IsHomogeneous (1 + l) := (isHomogeneous_X ℂ i).mul hp
  obtain ⟨A, hg⟩ := exists_isDecayingProfile_polynomial_mul_exp (o.radialPolynomial n l)
    (β := o.inverseRadius / n) (div_pos (o.inverseRadius_pos hκ) (Nat.cast_pos.mpr hn))
  have h : MemLp (radialFun (X i * p) (o.radialProfile n l)) 2 := memLp_radialFun hX hg
  refine (L2.integrable_inner (𝕜 := ℂ) (o.eigenstate hκ hn' hq) (h.toLp _)).congr ?_
  filter_upwards [h.coeFn_toLp, o.eigenstate_ae hκ hn hp] with x h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]
  simp only [radialFun, polyFun, map_mul, eval_X]
  ring

/-- **The selection rule for the hydrogen atom**: `⟨ψ_{n'l'} | x_i | ψ_{nl}⟩ = 0` unless
`l' = l ± 1`. -/
theorem integral_eigenstate_coord_eq_zero (hp : IsSolidHarmonic l p)
    (hq : IsSolidHarmonic l' q) (h1 : l' ≠ l + 1) (h2 : l ≠ l' + 1) (i : Fin 3) :
    ∫ x : ℝ³, conj (o.eigenstate hκ hn' hq.isHomogeneous x)
      * ((x i : ℂ) * o.eigenstate hκ hn hp.isHomogeneous x) = 0 := by
  rw [← integral_coord_mul_radial_eq_zero hp hq h1 h2
    (fun r => (o.radialProfile n l r : ℂ)) (fun r => (o.radialProfile n' l' r : ℂ)) i]
  refine integral_congr_ae ?_
  filter_upwards [o.eigenstate_ae hκ hn hp.isHomogeneous,
    o.eigenstate_ae hκ hn' hq.isHomogeneous] with x e1 e2
  rw [e1, e2]
  simp only [radialFun]
  ring

end HydrogenAtom

end PhysicsMath.AtomicPhysics.Transitions
