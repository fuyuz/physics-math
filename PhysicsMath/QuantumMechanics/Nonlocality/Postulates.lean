module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PhysicsMath.QuantumMechanics.Composite.Postulates
public import PhysicsMath.QuantumMechanics.MixedStates.Basic
public import PhysicsMath.QuantumMechanics.Nonlocality.Basic

/-!
# Assumptions about the origin of correlations

Each predicate is a different physical assumption about where the correlations of a two-party
experiment come from. They are alternatives that are compared with each other; no theorem assumes
all of them.

## Physical assumptions
- `IsNoSignalling`: the distribution of one party's outcome does not depend on the setting of the
  other. Otherwise the other party could send a message by choosing its setting.
- `IsLocalHiddenVariableModel`: there is a hidden variable `λ`, a property of each run that need not
  be observable, with a probability distribution `μ` that does not depend on the settings
  (*measurement independence*), and each outcome has a probability that depends only on `λ` and the
  setting on the same side, independently of the other side when `λ` is given (*locality*).
  `IsTripartiteLocalModel` is the same for three parties.
- `IsQuantumModel`: the two parties hold the two parts of a quantum system in the state `ρ` and
  perform local projective measurements. Probabilities are given by the Born rule, `Tr (ρ P)`,
  which follows from the Born rule of pure states (`MixedStates/Born`); that the joint measurement
  has the projections `P i ⊗ Q j` is the composition postulate `IsJointLocalMeasurement`.
- `IsNoncontextualValuation`: every observable has a value in every run, that does not depend on
  which other observables are measured with it, and values respect products of commuting
  observables.

## Not covered
- Experimental loopholes: detector inefficiency, settings that are not chosen independently or
  fast enough, finite statistics.
- Infinite-dimensional quantum systems.
- Models in which observables of the two parties only commute, on one Hilbert space, instead of
  acting on different tensor factors. The two notions of quantum correlations differ in infinite
  dimensions (Z. Ji et al., arXiv:2001.04383; not proved here).

The theorems of this directory say which assumptions cannot all hold together. They do not decide
which one nature gives up.

## References
- J. S. Bell, *On the Einstein Podolsky Rosen paradox*, Physics 1, 195 (1964)
- A. Fine, *Hidden variables, joint probability, and the Bell inequalities*, Phys. Rev. Lett. 48,
  291 (1982)
- S. Popescu, D. Rohrlich, *Quantum nonlocality as an axiom*, Found. Phys. 24, 379 (1994)
- S. Kochen, E. P. Specker, *The Problem of Hidden Variables in Quantum Mechanics*, J. Math. Mech.
  17, 59 (1967)
-/

@[expose] public section

open MeasureTheory
open scoped TensorProduct

namespace PhysicsMath.QuantumMechanics.Nonlocality

open Foundations Composite MixedStates

universe u v w z

variable {A : Type u} {B : Type v} {X : Type w} {Y : Type z}

/-- **No-signalling**: the marginal distribution of each party does not depend on the setting of
the other. -/
structure IsNoSignalling [Fintype A] [Fintype B] (p : Behaviour A B X Y) : Prop where
  /-- The first party's statistics do not depend on the second party's setting. -/
  fst : ∀ a x y y', marginalFst p a x y = marginalFst p a x y'
  /-- The second party's statistics do not depend on the first party's setting. -/
  snd : ∀ b x x' y, marginalSnd p b x y = marginalSnd p b x' y

/-- **Local hidden variables**: `p` arises from a hidden variable `l` with distribution `μ`, where
the first party obtains `a` with probability `PA a x l` and the second obtains `b` with probability
`PB b y l`. That `μ` does not depend on `x`, `y` is *measurement independence*; that `PA` does not
depend on `y`, nor `PB` on `x`, and that the joint probability given `l` is the product, is
*locality*. -/
structure IsLocalHiddenVariableModel [Fintype A] [Fintype B] {Λ : Type*} [MeasurableSpace Λ]
    (μ : Measure Λ) (PA : A → X → Λ → ℝ) (PB : B → Y → Λ → ℝ) (p : Behaviour A B X Y) : Prop where
  /-- `μ` is a probability distribution. -/
  isProbability : IsProbabilityMeasure μ
  /-- The response probabilities of the first party are measurable in the hidden variable. -/
  measurable_fst : ∀ a x, Measurable (PA a x)
  /-- The response probabilities of the second party are measurable in the hidden variable. -/
  measurable_snd : ∀ b y, Measurable (PB b y)
  /-- Response probabilities of the first party are nonnegative. -/
  nonneg_fst : ∀ a x l, 0 ≤ PA a x l
  /-- Response probabilities of the second party are nonnegative. -/
  nonneg_snd : ∀ b y l, 0 ≤ PB b y l
  /-- The first party obtains some outcome. -/
  sum_fst : ∀ x l, ∑ a, PA a x l = 1
  /-- The second party obtains some outcome. -/
  sum_snd : ∀ y l, ∑ b, PB b y l = 1
  /-- The observed probabilities are the averages over the hidden variable. -/
  eq_integral : ∀ a b x y, p a b x y = ∫ l, PA a x l * PB b y l ∂μ

/-- `p` can be explained by local hidden variables. By `IsLocalHiddenVariableModel.isLocal`, the
universe of the hidden variable chosen here is no restriction. -/
def IsLocal [Fintype A] [Fintype B] (p : Behaviour A B X Y) : Prop :=
  ∃ (Λ : Type (max u v w z)) (_ : MeasurableSpace Λ) (μ : Measure Λ) (PA : A → X → Λ → ℝ)
    (PB : B → Y → Λ → ℝ), IsLocalHiddenVariableModel μ PA PB p

/-- Local hidden variables for three parties with two settings and two outcomes each:
`p a b c x y z` is the average over the hidden variable of the product of the three response
probabilities. -/
structure IsTripartiteLocalModel {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    (PA PB PC : Fin 2 → Fin 2 → Λ → ℝ)
    (p : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) : Prop where
  /-- `μ` is a probability distribution. -/
  isProbability : IsProbabilityMeasure μ
  /-- The response probabilities are measurable in the hidden variable. -/
  measurable : ∀ a x, Measurable (PA a x) ∧ Measurable (PB a x) ∧ Measurable (PC a x)
  /-- Response probabilities are nonnegative. -/
  nonneg : ∀ a x l, 0 ≤ PA a x l ∧ 0 ≤ PB a x l ∧ 0 ≤ PC a x l
  /-- Each party obtains some outcome. -/
  sum : ∀ x l, ∑ a, PA a x l = 1 ∧ ∑ a, PB a x l = 1 ∧ ∑ a, PC a x l = 1
  /-- The observed probabilities are the averages over the hidden variable. -/
  eq_integral : ∀ a b c x y z, p a b c x y z = ∫ l, PA a x l * PB b y l * PC c z l ∂μ

section Quantum

variable [Fintype A] [Fintype B]
variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [CompleteSpace H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [CompleteSpace H₂]

/-- **Quantum model**: `p` arises from the state `ρ` of a composite system, the measurements `M x`
of the first part and `N y` of the second, by the composition postulate and the Born rule. -/
structure IsQuantumModel (ρ : DensityOperator (H₁ ⊗[ℂ] H₂))
    (M : X → ProjectiveMeasurement H₁ A) (N : Y → ProjectiveMeasurement H₂ B)
    (p : Behaviour A B X Y) : Prop where
  /-- For each pair of settings there is the joint local measurement, and the probabilities are
  `Tr (ρ P)` for its projections. -/
  born : ∀ x y, ∃ J : ProjectiveMeasurement (H₁ ⊗[ℂ] H₂) (A × B),
    IsJointLocalMeasurement (M x) (N y) J ∧ ∀ a b, p a b x y = ρ.expectation (J.proj (a, b))

/-- `p` can be explained by quantum mechanics with finite-dimensional systems. The Hilbert spaces
are taken in the lowest universe; every finite-dimensional space is isomorphic to such a one. The
theorems about `IsQuantumModel` hold in every universe. -/
def IsQuantum (p : Behaviour A B X Y) : Prop :=
  ∃ (H₁ H₂ : Type) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁)
    (_ : FiniteDimensional ℂ H₁) (_ : CompleteSpace H₁) (_ : NormedAddCommGroup H₂)
    (_ : InnerProductSpace ℂ H₂) (_ : FiniteDimensional ℂ H₂) (_ : CompleteSpace H₂)
    (ρ : DensityOperator (H₁ ⊗[ℂ] H₂)) (M : X → ProjectiveMeasurement H₁ A)
    (N : Y → ProjectiveMeasurement H₂ B), IsQuantumModel ρ M N p

end Quantum

/-- **Noncontextual value assignment**: `val T` is the value that the observable `T` has in a run.
It is one number for each observable, whatever is measured with it; the constant observable `-1` has
the value `-1`; and on commuting observables the value of the product is the product of the values.
That the observable `1` has the value `1` follows (`IsNoncontextualValuation.map_one`). -/
structure IsNoncontextualValuation {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (val : (H →L[ℂ] H) → ℝ) : Prop where
  /-- The constant observable `-1` has the value `-1`. -/
  map_neg_one : val (-1) = -1
  /-- Values respect products of commuting observables. -/
  map_mul : ∀ S T : H →L[ℂ] H, IsSelfAdjoint S → IsSelfAdjoint T → Commute S T →
    val (S * T) = val S * val T

end PhysicsMath.QuantumMechanics.Nonlocality
