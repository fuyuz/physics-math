module

public import PhysicsMath.QuantumFieldTheory.ConformalSymmetry.Representations

/-!
# The critical dimension from the second level

In the quantization of the relativistic string the oscillators give a representation of Virasoro's
algebra whose central charge is the number `D` of dimensions of spacetime. **The model is defined**
by the action of Nambu and Gotō and by the conditions on physical states, `(L_0 - 1) ψ = 0` and
`L_n ψ = 0` for `n > 0`; these are the inputs, and the theorems are about this model. No experiment
has confirmed that strings describe nature.

At the second level everything follows from the algebra. Let `χ` be a state with `L_0 χ = -χ` and
`L_n χ = 0` for `n > 0`, and `s = (L_(-2) + (3/2) L_(-1)²) χ`. Then `L_0 s = s` and `L_1 s = 0`,
and `L_2 s = ((c - 26)/2) χ`: the state `s` is physical exactly for `c = 26`, and there its norm
vanishes. If the representation splits into two commuting ones with suitable central charges and
`χ` has a positive norm, there is a physical state of negative norm for `c > 26`.

## Physical assumptions
The conditions on physical states, as above, with the intercept `1`. The form plays the role of the
inner product; it is not positive.

The hypotheses can be satisfied: see `exists_ghost` in `Ghost.lean`.

## Main definitions
- `spuriousState R χ = (L_(-2) + (3/2) L_(-1)²) χ`

## Main results
- `raise_one_spuriousState`, `raise_two_spuriousState`
- `isPrimary_spuriousState_iff`: `s` is physical exactly for `c = 26`
- `norm_spuriousState`: `‖s‖² = ((c - 26)/2) ‖χ‖²`
- `isPrimary_ghostState`, `norm_ghostState`: the physical state of norm
  `c'' (c' - 26) / (2 (c - 26)) ‖χ‖²`, negative for `c > 26`, `c' < 26`, `c'' > 0` if `‖χ‖² > 0`

## Not covered
The absence of states of negative norm for `D ≤ 26` (the no-ghost theorem of Goddard and Thorn and
of Brower), the higher levels, the light cone and the Lorentz algebra.

## References
- M. A. Virasoro, *Subsidiary Conditions and Ghosts in Dual-Resonance Models*, Phys. Rev. D **1**,
  2933 (1970), doi 10.1103/PhysRevD.1.2933
- C. Lovelace, *Pomeron form factors and dual Regge cuts*, Phys. Lett. B **34**, 500 (1971),
  doi 10.1016/0370-2693(71)90665-4
- P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic
  string*, Nucl. Phys. B **56**, 109 (1973), doi 10.1016/0550-3213(73)90223-X
-/

@[expose] public noncomputable section

namespace PhysicsMath.QuantumFieldTheory.StringSpectrum

open PhysicsMath.QuantumFieldTheory.ConformalSymmetry
open scoped ComplexConjugate

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c : ℂ} {R : VirasoroRep V c} {χ : V}
  {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ}

/-- The state `(L_(-2) + (3/2) L_(-1)²) χ`. -/
def spuriousState (R : VirasoroRep V c) (χ : V) : V :=
  R.L (-2) χ + (3 / 2 : ℂ) • R.L (-1) (R.L (-1) χ)

/-- `L_1 s = 0`. -/
theorem raise_one_spuriousState (hχ : IsPrimary R (-1) χ) : R.L 1 (spuriousState R χ) = 0 := by
  have first : R.L 1 (R.L (-2) χ) = (3 : ℂ) • R.L (-1) χ := by
    rw [R.comm_apply, hχ.pos 1 one_pos, map_zero, zero_add,
      virasoroCocycle_of_add_ne_zero _ (by omega), zero_smul, add_zero,
      show (1 : ℤ) + -2 = -1 by rfl]
    norm_num
  have second : R.L 1 (R.L (-1) (R.L (-1) χ)) = (-2 : ℂ) • R.L (-1) χ := by
    rw [raise_lower_lower hχ one_pos, levelNorm]
    congr 1
    push_cast
    ring
  rw [spuriousState, map_add, map_smul, first, second, smul_smul, ← add_smul]
  norm_num

/-- `L_2 s = ((c - 26)/2) χ`. -/
theorem raise_two_spuriousState (hχ : IsPrimary R (-1) χ) :
    R.L 2 (spuriousState R χ) = ((c - 26) / 2) • χ := by
  have first : R.L 2 (R.L (-2) χ) = (-4 + c / 2) • χ := by
    rw [raise_lower hχ two_pos, levelNorm]
    congr 1
    push_cast
    ring
  have second : R.L 2 (R.L (-1) (R.L (-1) χ)) = (-6 : ℂ) • χ := by
    have h := raise_two_lower_lower hχ (n := 1) one_pos
    rw [show (2 * (1 : ℤ)) = 2 by rfl] at h
    rw [h, levelNorm]
    congr 1
    push_cast
    ring
  rw [spuriousState, map_add, map_smul, first, second, smul_smul, ← add_smul]
  congr 1
  ring

/-- `L_0 s = s`: the state is at the second level and on the mass shell. -/
theorem zero_spuriousState (hχ : IsPrimary R (-1) χ) :
    R.L 0 (spuriousState R χ) = spuriousState R χ := by
  have first : R.L 0 (R.L (-2) χ) = R.L (-2) χ := by
    rw [zero_lower hχ]
    norm_num
  have second : R.L 0 (R.L (-1) (R.L (-1) χ)) = R.L (-1) (R.L (-1) χ) := by
    have e : virasoroCocycle c 0 (-1) = 0 := virasoroCocycle_of_add_ne_zero _ (by omega)
    rw [R.comm_apply, zero_lower hχ, e, zero_smul, add_zero, zero_add]
    push_cast
    simp
  rw [spuriousState, map_add, map_smul, first, second]

/-- **The critical dimension**: `s` satisfies the conditions on physical states exactly for
`c = 26`. -/
theorem isPrimary_spuriousState_iff (hχ : IsPrimary R (-1) χ) (h0 : χ ≠ 0) :
    IsPrimary R 1 (spuriousState R χ) ↔ c = 26 := by
  constructor
  · intro h
    have := h.pos 2 two_pos
    rw [raise_two_spuriousState hχ] at this
    have := (smul_eq_zero.1 this).resolve_right h0
    linear_combination 2 * this
  · intro hc
    refine IsPrimary.of_one_two ?_ (raise_one_spuriousState hχ) ?_
    · rw [zero_spuriousState hχ, one_smul]
    · rw [raise_two_spuriousState hχ, hc, sub_self, zero_div, zero_smul]

/-- `⟨s, y⟩ = ⟨χ, (L_2 + (3/2) L_1 L_1) y⟩`. -/
private theorem inner_spuriousState (hB : IsAdjointPair R B) (χ y : V) :
    B (spuriousState R χ) y = B χ (R.L 2 y + (3 / 2 : ℂ) • R.L 1 (R.L 1 y)) := by
  have e : conj (3 / 2 : ℂ) = 3 / 2 := by
    rw [map_div₀, map_ofNat, map_ofNat]
  rw [spuriousState, map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, LinearMap.smul_apply, e,
    hB.lower, hB.lower, hB.lower, map_add, map_smul, smul_eq_mul]

/-- **The norm of `s`**: `‖s‖² = ((c - 26)/2) ‖χ‖²`. For a real `c < 26`, where `s` is not
physical, and `‖χ‖² > 0` it is negative; for `c = 26` it vanishes. -/
theorem norm_spuriousState (hχ : IsPrimary R (-1) χ) (hB : IsAdjointPair R B) :
    B (spuriousState R χ) (spuriousState R χ) = (c - 26) / 2 * B χ χ := by
  rw [inner_spuriousState hB, raise_two_spuriousState hχ, raise_one_spuriousState hχ, map_zero,
    smul_zero, add_zero, map_smul, smul_eq_mul]

/-! ### A state of negative norm for `c > 26`

Two commuting representations with the central charges `c'` and `c''`, in the string the
oscillators along the time and along the other directions. -/

section Ghost

variable {c' c'' : ℂ} {R' : VirasoroRep V c'} {R'' : VirasoroRep V c''}
  {h : ∀ m n, Commute (R'.L m) (R''.L n)}

/-- The state `L''_(-2) χ - (c''/(c - 26)) (L_(-2) + (3/2) L_(-1)²) χ`, where `L = L' + L''`. -/
def ghostState (R' : VirasoroRep V c') (R'' : VirasoroRep V c'')
    (h : ∀ m n, Commute (R'.L m) (R''.L n)) (χ : V) : V :=
  R''.L (-2) χ - (c'' / (c' + c'' - 26)) • spuriousState (R'.add R'' h) χ

private theorem commute_apply (h : ∀ m n, Commute (R'.L m) (R''.L n)) (m n : ℤ) (x : V) :
    R'.L m (R''.L n x) = R''.L n (R'.L m x) :=
  LinearMap.congr_fun (h m n).eq x

private theorem add_apply (R' : VirasoroRep V c') (R'' : VirasoroRep V c'')
    (h : ∀ m n, Commute (R'.L m) (R''.L n)) (n : ℤ) (x : V) :
    (R'.add R'' h).L n x = R'.L n x + R''.L n x :=
  rfl

private theorem isPrimary_add (hχ' : IsPrimary R' (-1) χ) (hχ'' : IsPrimary R'' 0 χ) :
    IsPrimary (R'.add R'' h) (-1) χ := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [add_apply, hχ'.zero, hχ''.zero, zero_smul, add_zero]
  · rw [add_apply, hχ'.pos n hn, hχ''.pos n hn, add_zero]

/-- `L''_2 s = (c''/2) χ`. -/
private theorem raise_two_other (h : ∀ m n, Commute (R'.L m) (R''.L n))
    (hχ'' : IsPrimary R'' 0 χ) (h1 : R''.L (-1) χ = 0) :
    R''.L 2 (spuriousState (R'.add R'' h) χ) = (c'' / 2) • χ := by
  have a : R''.L 2 (R''.L (-2) χ) = (c'' / 2) • χ := by
    rw [raise_lower hχ'' two_pos, levelNorm]
    congr 1
    push_cast
    ring
  have z : R''.L 2 χ = 0 := hχ''.pos 2 two_pos
  have b : (R'.add R'' h).L (-1) ((R'.add R'' h).L (-1) χ) = R'.L (-1) (R'.L (-1) χ) := by
    rw [add_apply, add_apply, h1, add_zero, ← commute_apply h, h1, map_zero, add_zero]
  rw [spuriousState, b, add_apply, map_add, map_add, a, map_smul, ← commute_apply h, z,
    map_zero, zero_add, ← commute_apply h, ← commute_apply h, z, map_zero, map_zero, smul_zero,
    add_zero]

/-- **For `c ≠ 26` the state is physical**: `L_0 ψ = ψ` and `L_n ψ = 0` for `n > 0`. -/
theorem isPrimary_ghostState (hχ' : IsPrimary R' (-1) χ) (hχ'' : IsPrimary R'' 0 χ)
    (h1 : R''.L (-1) χ = 0) (hc : c' + c'' ≠ 26) :
    IsPrimary (R'.add R'' h) 1 (ghostState R' R'' h χ) := by
  have hχ := isPrimary_add (h := h) hχ' hχ''
  have e0 : (R'.add R'' h).L 0 (R''.L (-2) χ) = R''.L (-2) χ := by
    rw [add_apply, commute_apply h, hχ'.zero, map_smul, zero_lower hχ'', ← add_smul]
    norm_num
  have e1 : (R'.add R'' h).L 1 (R''.L (-2) χ) = 0 := by
    have : R''.L 1 (R''.L (-2) χ) = 0 := by
      rw [R''.comm_apply, hχ''.pos 1 one_pos, map_zero, zero_add,
        virasoroCocycle_of_add_ne_zero _ (by omega), zero_smul, add_zero,
        show (1 : ℤ) + -2 = -1 by rfl, h1, smul_zero]
    rw [add_apply, commute_apply h, hχ'.pos 1 one_pos, map_zero, zero_add, this]
  have e2 : (R'.add R'' h).L 2 (R''.L (-2) χ) = (c'' / 2) • χ := by
    rw [add_apply, commute_apply h, hχ'.pos 2 two_pos, map_zero, zero_add,
      raise_lower hχ'' two_pos, levelNorm]
    congr 1
    push_cast
    ring
  refine IsPrimary.of_one_two ?_ ?_ ?_
  · rw [ghostState, map_sub, map_smul, e0, zero_spuriousState hχ, one_smul]
  · rw [ghostState, map_sub, map_smul, e1, raise_one_spuriousState hχ, smul_zero, sub_zero]
  · have d : c' + c'' - 26 ≠ 0 := sub_ne_zero.2 hc
    rw [ghostState, map_sub, map_smul, e2, raise_two_spuriousState hχ, smul_smul, ← sub_smul]
    refine (congrArg (· • χ) ?_).trans (zero_smul ℂ χ)
    field_simp
    ring

/-- **The norm of the state**: `‖ψ‖² = c'' (c' - 26) / (2 (c - 26)) ‖χ‖²`. The factor is negative
for `c = c' + c'' > 26`, `c' < 26` and `c'' > 0`, and so is the norm if `‖χ‖² > 0`. -/
theorem norm_ghostState {c' c'' : ℝ} {R' : VirasoroRep V c'} {R'' : VirasoroRep V c''}
    {h : ∀ m n, Commute (R'.L m) (R''.L n)} (hχ' : IsPrimary R' (-1) χ)
    (hχ'' : IsPrimary R'' 0 χ) (h1 : R''.L (-1) χ = 0) (hc : c' + c'' ≠ 26)
    (hB' : IsAdjointPair R' B) (hB'' : IsAdjointPair R'' B) (hsymm : B.IsSymm) :
    B (ghostState R' R'' h χ) (ghostState R' R'' h χ)
      = ((c'' * (c' - 26) / (2 * (c' + c'' - 26)) : ℝ) : ℂ) * B χ χ := by
  have hB : IsAdjointPair (R'.add R'' h) B := fun n x y => by
    rw [add_apply, add_apply, map_add, LinearMap.add_apply, map_add, hB', hB'']
  have hχ := isPrimary_add (h := h) hχ' hχ''
  have real : conj (B χ χ) = B χ χ := hsymm.eq χ χ
  have ee : B (R''.L (-2) χ) (R''.L (-2) χ) = (c'' / 2 : ℂ) * B χ χ := by
    rw [norm_lower hχ'' hB'' two_pos, levelNorm]
    congr 1
    push_cast
    ring
  have es : B (R''.L (-2) χ) (spuriousState (R'.add R'' h) χ) = (c'' / 2 : ℂ) * B χ χ := by
    rw [hB''.lower, raise_two_other h hχ'' h1, map_smul, smul_eq_mul]
  have se : B (spuriousState (R'.add R'' h) χ) (R''.L (-2) χ) = (c'' / 2 : ℂ) * B χ χ := by
    have := hsymm.eq (R''.L (-2) χ) (spuriousState (R'.add R'' h) χ)
    rw [← this, es, map_mul, real, map_div₀, Complex.conj_ofReal, map_ofNat]
  have d : (c' : ℂ) + c'' - 26 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hc
  have ea : conj ((c'' : ℂ) / (c' + c'' - 26)) = c'' / (c' + c'' - 26) := by
    rw [map_div₀, map_sub, map_add, Complex.conj_ofReal, Complex.conj_ofReal, map_ofNat]
  rw [ghostState]
  simp only [map_sub, LinearMap.map_smulₛₗ, LinearMap.sub_apply, LinearMap.smul_apply, map_smul,
    smul_eq_mul, ea, ee, es, se, norm_spuriousState hχ hB]
  push_cast
  field_simp
  ring

end Ghost

end PhysicsMath.QuantumFieldTheory.StringSpectrum
