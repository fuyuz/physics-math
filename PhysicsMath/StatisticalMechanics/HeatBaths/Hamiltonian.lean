module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.ClassicalMechanics.Hamiltonian.Basic
public import PhysicsMath.StatisticalMechanics.HeatBaths.Basic

/-!
# The equations of a particle in a bath from Hamilton's equations

The configuration is the position `x` of the particle together with the positions `q j` of the
oscillators, and the Hamiltonian is

`H = P² / (2M) + V(x) + ∑ j, (p j² / 2 + ω j² (q j - c j x / ω j²)² / 2)`.

Hamilton's equations for it are the equations of `IsBathMotion` with the force `-V'`.

## Physical assumptions
Hamilton's equations (`PhysicsMath.ClassicalMechanics.SolvesHamilton`). The Hamiltonian above is
an input that describes the system.

## Main definitions
- `bathHamiltonian`

## Main results
- `isBathMotion_of_solvesHamilton`

## References
- G. W. Ford, M. Kac, P. Mazur, *Statistical mechanics of assemblies of coupled oscillators*, J.
  Math. Phys. **6**, 504 (1965)
- R. Zwanzig, *Nonlinear generalized Langevin equations*, J. Stat. Phys. **9**, 215 (1973)
-/

@[expose] public section

open PhysicsMath.ClassicalMechanics ContinuousLinearMap
open scoped ContDiff

namespace PhysicsMath.StatisticalMechanics.HeatBaths

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (B : OscillatorBath ι)

/-- **The Hamiltonian of a particle of mass `M` in the potential `V`, coupled to the bath `B`.**
The configuration is `(x, q)`; the momentum of the particle is `π (1, 0)` and that of the
oscillator `j` is `π (0, e j)`. -/
noncomputable def bathHamiltonian (M : ℝ) (V : ℝ → ℝ) (hV : ContDiff ℝ 2 V) :
    Hamiltonian (ℝ × (ι → ℝ)) where
  toFun _ Q π := π (1, 0) ^ 2 / (2 * M) + V Q.1
    + ∑ j, (π (0, Pi.single j 1) ^ 2 / 2 + B.freq j ^ 2 * displacement B j (Q.2 j) Q.1 ^ 2 / 2)
  domain := Set.univ
  isOpen_domain := isOpen_univ
  contDiffOn := by
    refine ContDiff.contDiffOn ?_
    have hπ : ∀ u : ℝ × (ι → ℝ), ContDiff ℝ 2
        fun z : ℝ × (ℝ × (ι → ℝ)) × StrongDual ℝ (ℝ × (ι → ℝ)) => z.2.2 u := fun u =>
      (contDiff_snd.comp contDiff_snd).clm_apply contDiff_const
    have hx : ContDiff ℝ 2
        fun z : ℝ × (ℝ × (ι → ℝ)) × StrongDual ℝ (ℝ × (ι → ℝ)) => z.2.1.1 := by fun_prop
    have hq : ∀ j, ContDiff ℝ 2
        fun z : ℝ × (ℝ × (ι → ℝ)) × StrongDual ℝ (ℝ × (ι → ℝ)) => z.2.1.2 j := fun j => by
      fun_prop
    refine (((hπ (1, 0)).pow 2).div_const _ |>.add (hV.comp hx)).add (ContDiff.sum fun j _ => ?_)
    refine (((hπ _).pow 2).div_const _).add ((contDiff_const.mul (ContDiff.pow ?_ 2)).div_const _)
    exact (hq j).sub ((contDiff_const.mul hx).div_const _)

/-- **Hamilton's equations give the equations of the particle and of the bath**, with the force
`F = -V'` on the particle. -/
theorem isBathMotion_of_solvesHamilton {M : ℝ} (hM : M ≠ 0) {V : ℝ → ℝ} {hV : ContDiff ℝ 2 V}
    {Q : ℝ → ℝ × (ι → ℝ)} {P : ℝ → StrongDual ℝ (ℝ × (ι → ℝ))}
    (h : SolvesHamilton (bathHamiltonian B M V hV) Q P) :
    IsBathMotion B M (fun x => -deriv V x) (fun t => (Q t).1) (fun t => P t (1, 0) / M)
      (fun j t => (Q t).2 j) (fun j t => P t (0, Pi.single j 1)) := by
  -- the derivative of `H` with respect to the momenta
  have hmom : ∀ t (π : StrongDual ℝ (ℝ × (ι → ℝ))),
      π (deriv Q t) = P t (1, 0) / M * π (1, 0)
        + ∑ j, P t (0, Pi.single j 1) * π (0, Pi.single j 1) := by
    intro t π
    have happ : ∀ u : ℝ × (ι → ℝ), HasFDerivAt (fun π : StrongDual ℝ (ℝ × (ι → ℝ)) => π u)
        (apply ℝ ℝ u) (P t) := fun u => (apply ℝ ℝ u).hasFDerivAt
    have hd := ((((happ (1, 0)).pow 2).mul_const (2 * M)⁻¹).add_const (V (Q t).1)).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (((happ (0, Pi.single j 1)).pow 2).mul_const (2 : ℝ)⁻¹).add_const
          (B.freq j ^ 2 * displacement B j ((Q t).2 j) (Q t).1 ^ 2 / 2))
    have hf : (bathHamiltonian B M V hV).momentumDeriv t (Q t) (P t) = _ := hd.fderiv
    rw [← h.velocity_eq t π, hf]
    simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply, apply_apply, smul_eq_mul,
      Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, nsmul_eq_mul]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  have hx : ∀ t, HasDerivAt (fun t => (Q t).1) (P t (1, 0) / M) t := by
    intro t
    have hd := (fst ℝ ℝ (ι → ℝ)).hasFDerivAt.comp_hasDerivAt t
      (h.differentiable_position t).hasDerivAt
    refine hd.congr_deriv ?_
    simpa using hmom t (fst ℝ ℝ (ι → ℝ))
  have hq : ∀ k t, HasDerivAt (fun t => (Q t).2 k) (P t (0, Pi.single k 1)) t := by
    intro k t
    have hd := ((proj (R := ℝ) (φ := fun _ : ι => ℝ) k).comp
      (snd ℝ ℝ (ι → ℝ))).hasFDerivAt.comp_hasDerivAt t (h.differentiable_position t).hasDerivAt
    refine hd.congr_deriv ?_
    rw [hmom]
    simp [Pi.single_apply]
  -- the derivative of `H` with respect to the positions
  have hpos : ∀ t (u : ℝ × (ι → ℝ)),
      (bathHamiltonian B M V hV).positionDeriv t (Q t) (P t) u
        = deriv V (Q t).1 * u.1 + ∑ j, B.freq j ^ 2 * displacement B j ((Q t).2 j) (Q t).1
          * (u.2 j - B.coupling j * u.1 / B.freq j ^ 2) := by
    intro t u
    have hfst : HasFDerivAt (fun Q : ℝ × (ι → ℝ) => Q.1) (fst ℝ ℝ (ι → ℝ)) (Q t) :=
      (fst ℝ ℝ (ι → ℝ)).hasFDerivAt
    have hsnd : ∀ j, HasFDerivAt (fun Q : ℝ × (ι → ℝ) => Q.2 j)
        ((proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp (snd ℝ ℝ (ι → ℝ))) (Q t) := fun j =>
      ((proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp (snd ℝ ℝ (ι → ℝ))).hasFDerivAt
    have hVd : HasFDerivAt (fun Q : ℝ × (ι → ℝ) => V Q.1)
        (deriv V (Q t).1 • fst ℝ ℝ (ι → ℝ)) (Q t) :=
      ((hV.differentiable two_ne_zero (Q t).1).hasDerivAt.comp_hasFDerivAt (Q t) hfst :)
    have hd := (hVd.const_add (P t (1, 0) ^ 2 / (2 * M))).add
      (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        (((((hsnd j).sub ((hfst.const_mul (B.coupling j)).mul_const (B.freq j ^ 2)⁻¹)).pow
          2).const_mul (B.freq j ^ 2)).mul_const (2 : ℝ)⁻¹).const_add
            (P t (0, Pi.single j 1) ^ 2 / 2))
    have hf : (bathHamiltonian B M V hV).positionDeriv t (Q t) (P t) = _ := hd.fderiv
    rw [hf]
    simp only [_root_.add_apply, _root_.sub_apply, _root_.sum_apply, _root_.smul_apply,
      comp_apply, proj_apply, coe_fst', coe_snd', smul_eq_mul, Nat.cast_ofNat,
      Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Pi.sub_apply, displacement]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hP : ∀ u t, HasDerivAt (fun t => P t u)
      (-(bathHamiltonian B M V hV).positionDeriv t (Q t) (P t) u) t := fun u t => by
    have hd := (apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt_momentum t)
    exact hd.congr_deriv (by simp)
  refine ⟨hx, fun t => ?_, hq, fun k t => ?_⟩
  · simp only [mul_div_cancel₀ _ hM]
    refine (hP (1, 0) t).congr_deriv ?_
    rw [hpos]
    have hsum : ∑ j, B.freq j ^ 2 * displacement B j ((Q t).2 j) (Q t).1
          * ((0 : ι → ℝ) j - B.coupling j * 1 / B.freq j ^ 2)
        = -∑ j, B.coupling j * displacement B j ((Q t).2 j) (Q t).1 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have := (B.freq_pos j).ne'
      rw [Pi.zero_apply]
      field_simp
      ring
    rw [hsum]
    ring
  · refine (hP _ t).congr_deriv ?_
    have := (B.freq_pos k).ne'
    rw [hpos]
    simp only [Pi.single_apply, mul_zero, zero_div, sub_zero, mul_ite, mul_one, zero_add,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, displacement]
    field_simp
    ring

end PhysicsMath.StatisticalMechanics.HeatBaths
