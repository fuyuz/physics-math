module

public import PhysicsMath.Mathematics.TorusStep
public import PhysicsMath.ClassicalMechanics.Oscillations.NormalModes
public import Mathlib.Data.ZMod.Basic

/-!
# Masses and springs on the periodic cubic lattice

The sites of the lattice are `x ∈ (ZMod N)^d`: a cubic lattice of spacing one in `d` dimensions,
with periodic boundary conditions. At each site sits a mass `m x`, which has **one** displacement
coordinate `q x`, and a spring of constant `K x i` joins it to the neighbour `x + eᵢ`. Then

`T = ½ ∑ₓ m x (q̇ x)²`,  `V = ½ ∑ₓ ∑ᵢ K x i (q (x + eᵢ) - q x)²`.

This is an `OscillatingSystem`, so stationary action gives the equations of motion and there are
normal modes (`ClassicalMechanics/Oscillations/`).

## Physical assumptions
- The principle of stationary action (through `OscillatingSystem`).

The masses and springs are an input, a description of the system.

## Not covered
Anharmonicity, thermal expansion, three displacement components with their longitudinal and
transverse polarizations, lattices other than the cubic one, several atoms in a cell other than
through the choice of `m` and `K`, and phasons.

## Main results
- `latticeSystem`: the oscillating system
- `latticeSystem_stiffness_const`: a translation of the whole crystal costs no energy

## References
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 22
-/

@[expose] public section

open PhysicsMath.ClassicalMechanics.Oscillations

namespace PhysicsMath.CondensedMatter.LatticeVibrations

/-- The sites of the periodic cubic lattice. -/
abbrev Site (d N : ℕ) := Fin d → ZMod N

variable {d N : ℕ}

/-- The step to the neighbouring site in direction `i`. -/
def step (i : Fin d) : Site d N := Mathematics.torusStep i

variable [NeZero N]

/-- Masses `m x` on the sites, joined to their neighbours `x + eᵢ` by springs `K x i`. -/
noncomputable def latticeSystem (m : Site d N → ℝ) (hm : ∀ x, 0 < m x)
    (K : Site d N → Fin d → ℝ) : OscillatingSystem (Site d N → ℝ) where
  mass := (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun v w : Site d N → ℝ => ∑ x, m x * v x * w x)
      (fun a b c => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by rw [Pi.add_apply]; ring)
      (fun r a b => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)
      (fun a b c => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => by rw [Pi.add_apply]; ring)
      (fun r a b => by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ => by
          rw [Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)).toContinuousLinearMap
  mass_symm v w := Finset.sum_congr rfl fun x _ => by ring
  mass_pos v hv := by
    obtain ⟨y, hy⟩ := Function.ne_iff.1 hv
    refine Finset.sum_pos' (fun x _ => ?_) ⟨y, Finset.mem_univ y, ?_⟩
    · change 0 ≤ m x * v x * v x
      rw [mul_assoc]
      exact mul_nonneg (hm x).le (mul_self_nonneg _)
    · change 0 < m y * v y * v y
      rw [mul_assoc]
      exact mul_pos (hm y) (mul_self_pos.2 hy)
  stiffness := (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun v w : Site d N → ℝ =>
        ∑ x, ∑ i, K x i * (v (x + step i) - v x) * (w (x + step i) - w x))
      (fun a b c => by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by
          simp only [Pi.add_apply]; ring)
      (fun r a b => by
        simp only [Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by
          simp only [Pi.smul_apply, smul_eq_mul]; ring)
      (fun a b c => by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by
          simp only [Pi.add_apply]; ring)
      (fun r a b => by
        simp only [Finset.smul_sum]
        exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by
          simp only [Pi.smul_apply, smul_eq_mul]; ring)).toContinuousLinearMap
  stiffness_symm v w :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => by ring

variable (m : Site d N → ℝ) (hm : ∀ x, 0 < m x) (K : Site d N → Fin d → ℝ)

theorem latticeSystem_mass_apply (v w : Site d N → ℝ) :
    (latticeSystem m hm K).mass v w = ∑ x, m x * v x * w x := rfl

theorem latticeSystem_stiffness_apply (v w : Site d N → ℝ) :
    (latticeSystem m hm K).stiffness v w
      = ∑ x, ∑ i, K x i * (v (x + step i) - v x) * (w (x + step i) - w x) := rfl

/-- **Translation invariance**: displacing all masses by the same amount costs no energy. The
corresponding normal mode has frequency zero; it is a uniform motion of the whole crystal. -/
theorem latticeSystem_stiffness_const (a : ℝ) (w : Site d N → ℝ) :
    (latticeSystem m hm K).stiffness (fun _ => a) w = 0 := by
  simp [latticeSystem_stiffness_apply]

end PhysicsMath.CondensedMatter.LatticeVibrations
