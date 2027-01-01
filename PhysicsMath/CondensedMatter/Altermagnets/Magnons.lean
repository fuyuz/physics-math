module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Magnons of an altermagnet

Classical spins on two interpenetrating square lattices, the sites `A` at `n ∈ ℤ²` and the sites
`B` at `n + (½, ½)`. Each spin couples with `J₁ > 0` to its four neighbours on the other
sublattice; inside the sublattice `A` with `J₂` along `x` and `J₂'` along `y`, inside `B` the other
way round. This interchange of the axes is what makes the magnet an altermagnet. With
`H = ∑ J S_i · S_j` over the bonds the equation of motion is `dS_i/dt = ∑_j J_ij S_j × S_i`.

Around the Néel state `S_A = (0, 0, S)`, `S_B = (0, 0, -S)` the transverse components
`a = δS_x + i δS_y` obey linear equations. Their plane waves have

`ω = C(k) ± √(A(k)² - B(k)²)`,

`A = S (4J₁ - (J₂ + J₂')(2 - cos k_x - cos k_y))`, `B = 4J₁S cos(k_x/2) cos(k_y/2)`,
`C = S (J₂ - J₂')(cos k_y - cos k_x)`.

The two directions of precession are split by `2C(k)`, which changes sign under the exchange of
`k_x` and `k_y` like the splitting of the electrons, and vanishes for `J₂ = J₂'`, in the
antiferromagnet. Near `k = 0` both frequencies are linear in `|k|`, as in an antiferromagnet.

## Physical assumptions
Inputs that describe the system: the classical Heisenberg couplings above and the equation of
precession; small transverse deviations, so that the components along the order stay `±S`. No
spin-orbit coupling, no anisotropy, no damping, no quantum corrections.

## Main definitions
- `torqueA`, `torqueB`: the right sides of the equations of motion
- `IsMagnonSolution`: the linearized equations
- `magnonA`, `magnonB`, `magnonC`, `magnonFreq`

## Main results
- `torqueA_transverse`, `torqueB_transverse`: **the linearization** of the torques
- `isMagnonSolution_planeWave_iff`: the equations of a plane wave
- `exists_planeWave_iff`: **the frequencies** `(ω - C)² = A² - B²`
- `sq_magnonB_le_sq_magnonA`: stability for `J₂ + J₂' ≤ 0`
- `tendsto_magnonFreq_div`: **linear dispersion** with the velocity `2S√(J₁(J₁ - J₂ - J₂'))`

## Not covered
The quantum theory (Holstein–Primakoff); the couplings of a real material.

## References
- L. Šmejkal et al., *Chiral magnons in altermagnetic RuO₂*, Phys. Rev. Lett. **131**, 256703
  (2023)
- Z. Liu et al., *Chiral split magnon in altermagnetic MnTe*, Phys. Rev. Lett. **133**, 156702
  (2024)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open Matrix Complex Filter
open scoped Real Topology

variable {J₁ J₂ J₂' S ω : ℝ} {k : Fin 2 → ℝ}

/-- The torque `∑_j J_ij S_j × S_i` on the spin of the sublattice `A` at the site `n`. -/
def torqueA (J₁ J₂ J₂' : ℝ) (SA SB : ℤ × ℤ → Fin 3 → ℝ) (n : ℤ × ℤ) : Fin 3 → ℝ :=
  J₂ • (SA (n + (1, 0)) ⨯₃ SA n + SA (n - (1, 0)) ⨯₃ SA n)
    + J₂' • (SA (n + (0, 1)) ⨯₃ SA n + SA (n - (0, 1)) ⨯₃ SA n)
    + J₁ • (SB n ⨯₃ SA n + SB (n - (1, 0)) ⨯₃ SA n + SB (n - (0, 1)) ⨯₃ SA n
      + SB (n - (1, 1)) ⨯₃ SA n)

/-- The torque on the spin of the sublattice `B` at the site `n + (½, ½)`. -/
def torqueB (J₁ J₂ J₂' : ℝ) (SA SB : ℤ × ℤ → Fin 3 → ℝ) (n : ℤ × ℤ) : Fin 3 → ℝ :=
  J₂' • (SB (n + (1, 0)) ⨯₃ SB n + SB (n - (1, 0)) ⨯₃ SB n)
    + J₂ • (SB (n + (0, 1)) ⨯₃ SB n + SB (n - (0, 1)) ⨯₃ SB n)
    + J₁ • (SA n ⨯₃ SB n + SA (n + (1, 0)) ⨯₃ SB n + SA (n + (0, 1)) ⨯₃ SB n
      + SA (n + (1, 1)) ⨯₃ SB n)

/-- The spin with the transverse part `a` and the component `z` along the order. -/
def spinOf (a : ℂ) (z : ℝ) : Fin 3 → ℝ := ![a.re, a.im, z]

/-- The transverse part `S_x + i S_y`. -/
def transverse (v : Fin 3 → ℝ) : ℂ := ⟨v 0, v 1⟩

/-- The right side of the linearized equation of the sublattice `A`. -/
noncomputable def linearA (J₁ J₂ J₂' S : ℝ) (a b : ℤ × ℤ → ℂ) (n : ℤ × ℤ) : ℂ :=
  I * S * (J₂ * (2 * a n - a (n + (1, 0)) - a (n - (1, 0)))
    + J₂' * (2 * a n - a (n + (0, 1)) - a (n - (0, 1)))
    - J₁ * (4 * a n + (b n + b (n - (1, 0)) + b (n - (0, 1)) + b (n - (1, 1)))))

/-- The right side of the linearized equation of the sublattice `B`. -/
noncomputable def linearB (J₁ J₂ J₂' S : ℝ) (a b : ℤ × ℤ → ℂ) (n : ℤ × ℤ) : ℂ :=
  I * S * (-(J₂' * (2 * b n - b (n + (1, 0)) - b (n - (1, 0))))
    - J₂ * (2 * b n - b (n + (0, 1)) - b (n - (0, 1)))
    + J₁ * (4 * b n + (a n + a (n + (1, 0)) + a (n + (0, 1)) + a (n + (1, 1)))))

/-- The transverse part of `S_j × S_i`: it is linear in the transverse parts. -/
private theorem transverse_cross (a b : ℂ) (z w : ℝ) :
    transverse (spinOf b w ⨯₃ spinOf a z) = I * (w * a - z * b) := by
  apply Complex.ext <;>
    simp [transverse, spinOf, cross_apply] <;> ring

private theorem transverse_add (v w : Fin 3 → ℝ) :
    transverse (v + w) = transverse v + transverse w := by
  apply Complex.ext <;> simp [transverse]

private theorem transverse_smul (c : ℝ) (v : Fin 3 → ℝ) :
    transverse (c • v) = c * transverse v := by
  apply Complex.ext <;> simp [transverse]

/-- **Linearization** on the sublattice `A`: if the components along the order are `S` and `-S`,
the transverse part of the torque is `linearA`, exactly. -/
theorem torqueA_transverse (a b : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    transverse (torqueA J₁ J₂ J₂' (fun m => spinOf (a m) S) (fun m => spinOf (b m) (-S)) n)
      = linearA J₁ J₂ J₂' S a b n := by
  simp only [torqueA, transverse_add, transverse_smul, transverse_cross, linearA]
  push_cast
  ring

/-- **Linearization** on the sublattice `B`. -/
theorem torqueB_transverse (a b : ℤ × ℤ → ℂ) (n : ℤ × ℤ) :
    transverse (torqueB J₁ J₂ J₂' (fun m => spinOf (a m) S) (fun m => spinOf (b m) (-S)) n)
      = linearB J₁ J₂ J₂' S a b n := by
  simp only [torqueB, transverse_add, transverse_smul, transverse_cross, linearB]
  push_cast
  ring

/-- The **linearized equations of motion** for the transverse parts `a`, `b` of the spins. -/
def IsMagnonSolution (J₁ J₂ J₂' S : ℝ) (a b : ℝ → ℤ × ℤ → ℂ) : Prop :=
  ∀ t n, HasDerivAt (fun u => a u n) (linearA J₁ J₂ J₂' S (a t) (b t) n) t
    ∧ HasDerivAt (fun u => b u n) (linearB J₁ J₂ J₂' S (a t) (b t) n) t

/-- A plane wave `α e^{i (k·r + ω t)}` on the sites `r = n + (δ, δ)`. -/
noncomputable def spinWave (α : ℂ) (k : Fin 2 → ℝ) (ω δ t : ℝ) (n : ℤ × ℤ) : ℂ :=
  α * exp ((k 0 * (n.1 + δ) + k 1 * (n.2 + δ) + ω * t : ℝ) * I)

/-- `A(k)`. -/
noncomputable def magnonA (J₁ J₂ J₂' S : ℝ) (k : Fin 2 → ℝ) : ℝ :=
  S * (4 * J₁ - (J₂ + J₂') * (2 - Real.cos (k 0) - Real.cos (k 1)))

/-- `B(k)`. -/
noncomputable def magnonB (J₁ S : ℝ) (k : Fin 2 → ℝ) : ℝ :=
  4 * J₁ * S * Real.cos (k 0 / 2) * Real.cos (k 1 / 2)

/-- `C(k)`, odd under the exchange of the two axes. -/
noncomputable def magnonC (J₂ J₂' S : ℝ) (k : Fin 2 → ℝ) : ℝ :=
  S * (J₂ - J₂') * (Real.cos (k 1) - Real.cos (k 0))

private theorem exp_add_exp_neg (x : ℝ) :
    exp ((x : ℂ) * I) + exp (-((x : ℂ) * I)) = 2 * Real.cos x := by
  rw [ofReal_cos, two_cos, neg_mul]

private theorem spinWave_add (α : ℂ) (k : Fin 2 → ℝ) (ω δ t : ℝ) (n m : ℤ × ℤ) :
    spinWave α k ω δ t (n + m)
      = spinWave α k ω δ t n * exp ((k 0 * m.1 : ℝ) * I) * exp ((k 1 * m.2 : ℝ) * I) := by
  simp only [spinWave, Prod.fst_add, Prod.snd_add, Int.cast_add, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem hasDerivAt_spinWave (α : ℂ) (k : Fin 2 → ℝ) (ω δ t : ℝ) (n : ℤ × ℤ) :
    HasDerivAt (fun u => spinWave α k ω δ u n) (I * ω * spinWave α k ω δ t n) t := by
  have h : HasDerivAt (fun u : ℝ => k 0 * (n.1 + δ) + k 1 * (n.2 + δ) + ω * u) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).const_add (k 0 * (n.1 + δ) + k 1 * (n.2 + δ))
  refine (((h.ofReal_comp.mul_const I).cexp).const_mul α).congr_deriv ?_
  rw [spinWave]
  ring

/-- The wave on `B` at `n` in terms of the wave on `A` at `n`. -/
private theorem spinWave_half (α : ℂ) (k : Fin 2 → ℝ) (ω t : ℝ) (n : ℤ × ℤ) :
    spinWave α k ω (1 / 2) t n
      = spinWave α k ω 0 t n * exp ((k 0 / 2 : ℝ) * I) * exp ((k 1 / 2 : ℝ) * I) := by
  simp only [spinWave, mul_assoc, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem linearA_spinWave (α β : ℂ) (t : ℝ) (n : ℤ × ℤ) :
    linearA J₁ J₂ J₂' S (spinWave α k ω 0 t) (spinWave β k ω (1 / 2) t) n
      = I * spinWave 1 k ω 0 t n
        * (((magnonC J₂ J₂' S k - magnonA J₁ J₂ J₂' S k : ℝ) : ℂ) * α
          - magnonB J₁ S k * β) := by
  have e : ∀ α : ℂ, spinWave α k ω 0 t n = α * spinWave 1 k ω 0 t n := fun α => by
    rw [spinWave, spinWave, one_mul]
  have h0 := exp_add_exp_neg (k 0)
  have h1 := exp_add_exp_neg (k 1)
  have g0 := exp_add_exp_neg (k 0 / 2)
  have g1 := exp_add_exp_neg (k 1 / 2)
  have m0 : exp (((k 0 / 2 : ℝ) : ℂ) * I) * exp (((k 0 * -1 : ℝ) : ℂ) * I)
      = exp (-(((k 0 / 2 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have m1 : exp (((k 1 / 2 : ℝ) : ℂ) * I) * exp (((k 1 * -1 : ℝ) : ℂ) * I)
      = exp (-(((k 1 / 2 : ℝ) : ℂ) * I)) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have n0 : exp (((k 0 * -1 : ℝ) : ℂ) * I) = exp (-((k 0 : ℂ) * I)) := by
    push_cast
    ring_nf
  have n1 : exp (((k 1 * -1 : ℝ) : ℂ) * I) = exp (-((k 1 : ℂ) * I)) := by
    push_cast
    ring_nf
  have z : ∀ x : ℝ, exp (((x * 0 : ℝ) : ℂ) * I) = 1 := fun x => by simp
  simp only [linearA, sub_eq_add_neg n, spinWave_add, spinWave_half, Prod.fst_neg, Prod.snd_neg,
    neg_zero, Int.cast_neg, Int.cast_one, Int.cast_zero, z, mul_one]
  rw [e α, e β]
  simp only [magnonA, magnonB, magnonC]
  set w := spinWave 1 k ω 0 t n
  set p := exp ((k 0 : ℂ) * I)
  set q := exp ((k 1 : ℂ) * I)
  set x := exp (((k 0 / 2 : ℝ) : ℂ) * I) with hx
  set y := exp (((k 1 / 2 : ℝ) : ℂ) * I) with hy
  have bsum : β * w * x * y + β * w * x * y * exp (((k 0 * -1 : ℝ) : ℂ) * I)
      + β * w * x * y * exp (((k 1 * -1 : ℝ) : ℂ) * I)
      + β * w * x * y * exp (((k 0 * -1 : ℝ) : ℂ) * I) * exp (((k 1 * -1 : ℝ) : ℂ) * I)
      = β * w * ((2 * Real.cos (k 0 / 2)) * (2 * Real.cos (k 1 / 2))) := by
    rw [← g0, ← g1, ← m0, ← m1]
    ring
  rw [bsum, n0, n1]
  push_cast at h0 h1 ⊢
  linear_combination (-(I * S * J₂ * α * w)) * h0 - I * S * J₂' * α * w * h1

private theorem linearB_spinWave (α β : ℂ) (t : ℝ) (n : ℤ × ℤ) :
    linearB J₁ J₂ J₂' S (spinWave α k ω 0 t) (spinWave β k ω (1 / 2) t) n
      = I * spinWave 1 k ω (1 / 2) t n
        * ((magnonB J₁ S k : ℂ) * α
          + ((magnonC J₂ J₂' S k + magnonA J₁ J₂ J₂' S k : ℝ) : ℂ) * β) := by
  have e : ∀ α : ℂ, spinWave α k ω 0 t n = α * spinWave 1 k ω 0 t n := fun α => by
    rw [spinWave, spinWave, one_mul]
  have e' : spinWave β k ω (1 / 2) t n = β * spinWave 1 k ω (1 / 2) t n := by
    rw [spinWave, spinWave, one_mul]
  have back : spinWave 1 k ω 0 t n = spinWave 1 k ω (1 / 2) t n
      * exp (-(((k 0 / 2 : ℝ) : ℂ) * I)) * exp (-(((k 1 / 2 : ℝ) : ℂ) * I)) := by
    simp only [spinWave, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  have h0 := exp_add_exp_neg (k 0)
  have h1 := exp_add_exp_neg (k 1)
  have g0 := exp_add_exp_neg (k 0 / 2)
  have g1 := exp_add_exp_neg (k 1 / 2)
  have m0 : exp (-(((k 0 / 2 : ℝ) : ℂ) * I)) * exp (((k 0 * 1 : ℝ) : ℂ) * I)
      = exp (((k 0 / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have m1 : exp (-(((k 1 / 2 : ℝ) : ℂ) * I)) * exp (((k 1 * 1 : ℝ) : ℂ) * I)
      = exp (((k 1 / 2 : ℝ) : ℂ) * I) := by
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  have n0 : exp (((k 0 * -1 : ℝ) : ℂ) * I) = exp (-((k 0 : ℂ) * I)) := by
    push_cast
    ring_nf
  have n1 : exp (((k 1 * -1 : ℝ) : ℂ) * I) = exp (-((k 1 : ℂ) * I)) := by
    push_cast
    ring_nf
  have p0 : exp (((k 0 * 1 : ℝ) : ℂ) * I) = exp ((k 0 : ℂ) * I) := by rw [mul_one]
  have p1 : exp (((k 1 * 1 : ℝ) : ℂ) * I) = exp ((k 1 : ℂ) * I) := by rw [mul_one]
  have z : ∀ x : ℝ, exp (((x * 0 : ℝ) : ℂ) * I) = 1 := fun x => by simp
  simp only [linearB, sub_eq_add_neg n, spinWave_add, Prod.fst_neg, Prod.snd_neg, neg_zero,
    Int.cast_neg, Int.cast_one, Int.cast_zero, z]
  simp only [mul_one]
  rw [e α, e', back]
  simp only [magnonA, magnonB, magnonC]
  set w := spinWave 1 k ω (1 / 2) t n
  set p := exp ((k 0 : ℂ) * I) with hp
  set q := exp ((k 1 : ℂ) * I) with hq
  set x := exp (((k 0 / 2 : ℝ) : ℂ) * I) with hx
  set y := exp (((k 1 / 2 : ℝ) : ℂ) * I) with hy
  set x' := exp (-(((k 0 / 2 : ℝ) : ℂ) * I)) with hx'
  set y' := exp (-(((k 1 / 2 : ℝ) : ℂ) * I)) with hy'
  have m0' : x' * p = x := by rw [← p0]; exact m0
  have m1' : y' * q = y := by rw [← p1]; exact m1
  have asum : α * (w * x' * y') + α * (w * x' * y') * p + α * (w * x' * y') * q
      + α * (w * x' * y') * p * q
      = α * w * ((2 * Real.cos (k 0 / 2)) * (2 * Real.cos (k 1 / 2))) := by
    rw [← g0, ← g1, ← m0', ← m1']
    ring
  rw [asum, n0, n1]
  push_cast at h0 h1 ⊢
  generalize exp (-((k 0 : ℂ) * I)) = p' at h0 ⊢
  generalize exp (-((k 1 : ℂ) * I)) = q' at h1 ⊢
  linear_combination (I * S * J₂' * β * w) * h0 + I * S * J₂ * β * w * h1

/-- **A plane wave solves the linearized equations** exactly if its amplitudes obey
`ω α = (C - A) α - B β` and `ω β = B α + (C + A) β`. -/
theorem isMagnonSolution_planeWave_iff (α β : ℂ) :
    IsMagnonSolution J₁ J₂ J₂' S (fun t => spinWave α k ω 0 t)
        (fun t => spinWave β k ω (1 / 2) t)
      ↔ (ω : ℂ) * α
          = ((magnonC J₂ J₂' S k - magnonA J₁ J₂ J₂' S k : ℝ) : ℂ) * α - magnonB J₁ S k * β
        ∧ (ω : ℂ) * β
          = magnonB J₁ S k * α
            + ((magnonC J₂ J₂' S k + magnonA J₁ J₂ J₂' S k : ℝ) : ℂ) * β := by
  have da : ∀ t n, HasDerivAt (fun u => spinWave α k ω 0 u n)
      (I * spinWave 1 k ω 0 t n * (ω * α)) t := fun t n =>
    (hasDerivAt_spinWave α k ω 0 t n).congr_deriv (by rw [spinWave, spinWave, one_mul]; ring)
  have db : ∀ t n, HasDerivAt (fun u => spinWave β k ω (1 / 2) u n)
      (I * spinWave 1 k ω (1 / 2) t n * (ω * β)) t := fun t n =>
    (hasDerivAt_spinWave β k ω _ t n).congr_deriv (by rw [spinWave, spinWave, one_mul]; ring)
  have ne : ∀ δ t n, I * spinWave 1 k ω δ t n ≠ 0 := fun δ t n =>
    mul_ne_zero I_ne_zero (mul_ne_zero one_ne_zero (Complex.exp_ne_zero _))
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := h 0 0
    rw [linearA_spinWave] at ha
    rw [linearB_spinWave] at hb
    exact ⟨mul_left_cancel₀ (ne _ _ _) ((da 0 0).unique ha),
      mul_left_cancel₀ (ne _ _ _) ((db 0 0).unique hb)⟩
  · rintro ⟨ha, hb⟩ t n
    rw [linearA_spinWave, linearB_spinWave, ← ha, ← hb]
    exact ⟨da t n, db t n⟩

/-- **The frequencies**: a nonzero plane wave with the wave vector `k` and the frequency `ω`
exists exactly if `(ω - C)² = A² - B²`. -/
theorem exists_planeWave_iff :
    (∃ α β : ℂ, (α ≠ 0 ∨ β ≠ 0) ∧ IsMagnonSolution J₁ J₂ J₂' S
        (fun t => spinWave α k ω 0 t) (fun t => spinWave β k ω (1 / 2) t))
      ↔ (ω - magnonC J₂ J₂' S k) ^ 2 = magnonA J₁ J₂ J₂' S k ^ 2 - magnonB J₁ S k ^ 2 := by
  simp only [isMagnonSolution_planeWave_iff]
  set A := magnonA J₁ J₂ J₂' S k
  set B := magnonB J₁ S k
  set C := magnonC J₂ J₂' S k
  set M : Matrix (Fin 2) (Fin 2) ℂ := !![(ω - (C - A : ℝ) : ℂ), B; -B, ω - (C + A : ℝ)]
    with hM
  have det : M.det = (((ω - C) ^ 2 - (A ^ 2 - B ^ 2) : ℝ) : ℂ) := by
    rw [hM, det_fin_two_of]
    push_cast
    ring
  have iff := exists_mulVec_eq_zero_iff (M := M)
  rw [det, ofReal_eq_zero, sub_eq_zero] at iff
  rw [← iff]
  constructor
  · rintro ⟨α, β, hne, ha, hb⟩
    refine ⟨![α, β], fun h => ?_, ?_⟩
    · have a := congrFun h 0
      have b := congrFun h 1
      exact hne.elim (fun n => n a) fun n => n b
    · ext i
      fin_cases i <;> simp [hM, mulVec, dotProduct, Fin.sum_univ_two]
      · linear_combination (norm := (push_cast; ring)) ha
      · linear_combination (norm := (push_cast; ring)) hb
  · rintro ⟨v, hv, h⟩
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [hM, mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    refine ⟨v 0, v 1, ?_, ?_, ?_⟩
    · by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact hv (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    · linear_combination (norm := (push_cast; ring)) h0
    · linear_combination (norm := (push_cast; ring)) h1

/-- The two branches `C ± √(A² - B²)`, with `s = ±1`. -/
noncomputable def magnonFreq (J₁ J₂ J₂' S s : ℝ) (k : Fin 2 → ℝ) : ℝ :=
  magnonC J₂ J₂' S k + s * √(magnonA J₁ J₂ J₂' S k ^ 2 - magnonB J₁ S k ^ 2)

/-- `C` changes sign under the exchange of the axes, `A` and `B` do not: the splitting is a
d-wave. In the antiferromagnet, `J₂ = J₂'`, it vanishes. -/
theorem magnonFreq_swap (s : ℝ) :
    magnonC J₂ J₂' S (k ∘ Equiv.swap 0 1) = -magnonC J₂ J₂' S k
      ∧ magnonA J₁ J₂ J₂' S (k ∘ Equiv.swap 0 1) = magnonA J₁ J₂ J₂' S k
      ∧ magnonB J₁ S (k ∘ Equiv.swap 0 1) = magnonB J₁ S k
      ∧ magnonFreq J₁ J₂ J₂ S s k = s * √(magnonA J₁ J₂ J₂ S k ^ 2 - magnonB J₁ S k ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [magnonC, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · simp only [magnonA, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · simp only [magnonB, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
    ring
  · simp [magnonFreq, magnonC]

/-- **Stability**: if `J₁ ≥ 0` and `J₂ + J₂' ≤ 0`, then `B² ≤ A²`, so that all frequencies are
real. -/
theorem sq_magnonB_le_sq_magnonA (h1 : 0 ≤ J₁) (h2 : J₂ + J₂' ≤ 0) :
    magnonB J₁ S k ^ 2 ≤ magnonA J₁ J₂ J₂' S k ^ 2 := by
  have hA : 4 * J₁ ≤ 4 * J₁ - (J₂ + J₂') * (2 - Real.cos (k 0) - Real.cos (k 1)) := by
    have := mul_nonpos_of_nonpos_of_nonneg h2
      (by linarith [Real.cos_le_one (k 0), Real.cos_le_one (k 1)] :
        0 ≤ 2 - Real.cos (k 0) - Real.cos (k 1))
    linarith
  have hB : |4 * J₁ * Real.cos (k 0 / 2) * Real.cos (k 1 / 2)| ≤ 4 * J₁ := by
    have h4 : 0 ≤ 4 * J₁ := by linarith
    rw [abs_mul, abs_mul, abs_of_nonneg h4]
    calc 4 * J₁ * |Real.cos (k 0 / 2)| * |Real.cos (k 1 / 2)|
        ≤ 4 * J₁ * 1 * 1 := by
          gcongr <;> exact Real.abs_cos_le_one _
      _ = 4 * J₁ := by ring
  have h := sq_le_sq.2 (hB.trans (hA.trans (le_abs_self _)))
  have eB : magnonB J₁ S k = S * (4 * J₁ * Real.cos (k 0 / 2) * Real.cos (k 1 / 2)) := by
    rw [magnonB]
    ring
  rw [eB, magnonA, mul_pow, mul_pow S]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg S)

private theorem one_sub_cos (x : ℝ) : 1 - Real.cos x = x ^ 2 / 2 * Real.sinc (x / 2) ^ 2 := by
  have h : x / 2 * Real.sinc (x / 2) = Real.sin (x / 2) := by
    rcases eq_or_ne (x / 2) 0 with h | h
    · simp [h]
    · rw [Real.sinc_of_ne_zero h, mul_div_cancel₀ _ h]
  have c := Real.cos_two_mul (x / 2)
  rw [mul_div_cancel₀ x two_ne_zero, Real.cos_sq'] at c
  rw [c, ← h]
  ring

/-- **The dispersion near `k = 0` is linear**: if `J₂ + J₂' < J₁`, the frequencies near `k = 0`
are real and `ω/|k| → ±2S√(J₁ (J₁ - J₂ - J₂'))`. -/
theorem tendsto_magnonFreq_div (h1 : 0 < J₁) (h2 : J₂ + J₂' < J₁) (hS : 0 < S) (s : ℝ) :
    (∀ᶠ k in 𝓝[≠] 0, magnonB J₁ S k ^ 2 ≤ magnonA J₁ J₂ J₂' S k ^ 2) ∧
    Tendsto (fun k => magnonFreq J₁ J₂ J₂' S s k / √(k 0 ^ 2 + k 1 ^ 2)) (𝓝[≠] 0)
      (𝓝 (s * (2 * S * √(J₁ * (J₁ - J₂ - J₂'))))) := by
  set p : (Fin 2 → ℝ) → ℝ := fun k =>
    S * (J₁ / 2 * Real.sinc (k 0 / 4) ^ 2 - (J₂ + J₂') / 2 * Real.sinc (k 0 / 2) ^ 2)
  set q : (Fin 2 → ℝ) → ℝ := fun k =>
    S * (J₁ / 2 * Real.cos (k 0 / 2) * Real.sinc (k 1 / 4) ^ 2
      - (J₂ + J₂') / 2 * Real.sinc (k 1 / 2) ^ 2)
  have key : ∀ k, magnonA J₁ J₂ J₂' S k - magnonB J₁ S k = p k * k 0 ^ 2 + q k * k 1 ^ 2 := by
    intro k
    have a := one_sub_cos (k 0)
    have b := one_sub_cos (k 1)
    have c := one_sub_cos (k 0 / 2)
    have d := one_sub_cos (k 1 / 2)
    have e4 : ∀ x : ℝ, x / 2 / 2 = x / 4 := fun x => by ring
    rw [e4] at c d
    simp only [magnonA, magnonB, p, q]
    linear_combination (-(S * (J₂ + J₂'))) * a - S * (J₂ + J₂') * b + 4 * J₁ * S * c
      + 4 * J₁ * S * Real.cos (k 0 / 2) * d
  set L := S * (J₁ - J₂ - J₂') / 2 with hL
  have cp : Tendsto p (𝓝 0) (𝓝 L) := by
    have c : Continuous p := by
      have := Real.continuous_sinc
      fun_prop
    have e : p 0 = L := by
      simp [p, hL]
      ring
    exact e ▸ c.tendsto 0
  have cq : Tendsto q (𝓝 0) (𝓝 L) := by
    have c : Continuous q := by
      have := Real.continuous_sinc
      fun_prop
    have e : q 0 = L := by
      simp [q, hL]
      ring
    exact e ▸ c.tendsto 0
  have hk : ∀ᶠ k : Fin 2 → ℝ in 𝓝[≠] 0, 0 < k 0 ^ 2 + k 1 ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with k hk
    refine lt_of_le_of_ne (by positivity) fun h => hk ?_
    obtain ⟨a, b⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
    funext i
    fin_cases i
    · exact pow_eq_zero_iff two_ne_zero |>.1 a
    · exact pow_eq_zero_iff two_ne_zero |>.1 b
  -- `(A - B)/k² → L`
  have minus : Tendsto (fun k => (magnonA J₁ J₂ J₂' S k - magnonB J₁ S k) / (k 0 ^ 2 + k 1 ^ 2))
      (𝓝[≠] 0) (𝓝 L) := by
    have rest : Tendsto (fun k : Fin 2 → ℝ => (q k - p k) * (k 1 ^ 2 / (k 0 ^ 2 + k 1 ^ 2)))
        (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun k => |q k - p k|) (fun k => ?_) ?_
      · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        refine mul_le_of_le_one_right (abs_nonneg _) ?_
        rw [abs_of_nonneg (by positivity)]
        exact div_le_one_of_le₀ (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)
      · have h := ((cq.sub cp).abs).mono_left (nhdsWithin_le_nhds (s := {(0 : Fin 2 → ℝ)}ᶜ))
        rwa [sub_self, abs_zero] at h
    have h := (cp.mono_left nhdsWithin_le_nhds).add rest
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [hk] with k hk
    rw [key]
    field_simp
    ring
  have plus : Tendsto (fun k => magnonA J₁ J₂ J₂' S k + magnonB J₁ S k) (𝓝[≠] 0)
      (𝓝 (8 * J₁ * S)) := by
    have c : Continuous fun k => magnonA J₁ J₂ J₂' S k + magnonB J₁ S k := by
      unfold magnonA magnonB
      fun_prop
    have e : magnonA J₁ J₂ J₂' S 0 + magnonB J₁ S 0 = 8 * J₁ * S := by
      simp [magnonA, magnonB]
      ring
    exact e ▸ (c.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ⟨?_, ?_⟩
  · have hL0 : 0 < L := by
      have : 0 < J₁ - J₂ - J₂' := by linarith
      positivity
    filter_upwards [hk, minus.eventually_const_lt hL0,
      plus.eventually_const_lt (by positivity : (0 : ℝ) < 8 * J₁ * S)] with k hk hm hp
    have hm' := (div_pos_iff_of_pos_right hk).1 hm
    nlinarith [mul_pos hm' hp]
  have Clim : Tendsto (fun k => magnonC J₂ J₂' S k / √(k 0 ^ 2 + k 1 ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm'
      (a := fun k => |S * (J₂ - J₂')| * √(k 0 ^ 2 + k 1 ^ 2) / 2) ?_ ?_
    · filter_upwards [hk] with k hk
      have hr := Real.sqrt_pos.2 hk
      have hc : |Real.cos (k 1) - Real.cos (k 0)| ≤ (k 0 ^ 2 + k 1 ^ 2) / 2 := by
        rw [abs_le]
        constructor <;>
          linarith [Real.cos_le_one (k 0), Real.cos_le_one (k 1),
            Real.one_sub_sq_div_two_le_cos (x := k 0), Real.one_sub_sq_div_two_le_cos (x := k 1),
            sq_nonneg (k 0), sq_nonneg (k 1)]
      rw [Real.norm_eq_abs, magnonC, abs_div, abs_mul, abs_of_pos hr, div_le_iff₀ hr]
      refine (mul_le_mul_of_nonneg_left hc (abs_nonneg _)).trans_eq ?_
      have e := Real.mul_self_sqrt hk.le
      linear_combination (-(|S * (J₂ - J₂')| / 2)) * e
    · have c : Continuous fun k : Fin 2 → ℝ =>
          |S * (J₂ - J₂')| * √(k 0 ^ 2 + k 1 ^ 2) / 2 := by fun_prop
      have h := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : Fin 2 → ℝ)}ᶜ))
      simpa using h
  have root := (minus.mul plus).sqrt
  have val : √(L * (8 * J₁ * S)) = 2 * S * √(J₁ * (J₁ - J₂ - J₂')) := by
    have e : L * (8 * J₁ * S) = (2 * S) ^ 2 * (J₁ * (J₁ - J₂ - J₂')) := by
      rw [hL]
      ring
    rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg zero_le_two hS.le)]
  rw [val] at root
  have h := Clim.add (root.const_mul s)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [hk] with k hk
  have e : (magnonA J₁ J₂ J₂' S k - magnonB J₁ S k) / (k 0 ^ 2 + k 1 ^ 2)
        * (magnonA J₁ J₂ J₂' S k + magnonB J₁ S k)
      = (magnonA J₁ J₂ J₂' S k ^ 2 - magnonB J₁ S k ^ 2) / (k 0 ^ 2 + k 1 ^ 2) := by
    ring
  rw [magnonFreq, e, Real.sqrt_div' _ hk.le]
  ring

end PhysicsMath.CondensedMatter.Altermagnets
