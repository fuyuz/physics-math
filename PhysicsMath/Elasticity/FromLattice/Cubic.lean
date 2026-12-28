module

public import PhysicsMath.Elasticity.FromLattice.EnergyLimit
public import PhysicsMath.Elasticity.Linear.StationaryAction
public import PhysicsMath.Mathematics.Slices

/-!
# The simple cubic lattice

Springs to the six nearest neighbours, of stiffness `a κ₁`, and to the twelve next nearest
neighbours (the diagonals of the faces), of stiffness `a κ₂`, in a simple cubic lattice with the
spacing `a`. The elastic constants are
`C_ijkl = κ₂ (δ_ij δ_kl + δ_ik δ_jl + δ_il δ_jk) + (κ₁ - κ₂) δ_ijkl`, in Voigt's notation
`C₁₁ = κ₁ + 2κ₂` and `C₁₂ = C₄₄ = κ₂`. In terms of the stiffnesses `K_n = a κ_n` these are
`C₁₁ = (K₁ + 2K₂)/a` and `C₁₂ = C₄₄ = K₂/a`.

For `κ₁ = κ₂ = κ` the solid is isotropic with `lam = mu = κ`, and its equation of motion is the
Navier–Cauchy equation of `Elasticity/Linear/`.

## Physical assumptions
- None beyond the description of the lattice.

## Main results
- `elasticTensor_cubic`
- `elasticOperator_cubic_isotropic`: the force per volume of Hooke's law with `lam = mu = κ`
- `isContinuumSolution_of_solvesNavierCauchy`: the convergence theorems of `Convergence.lean` and
  `EnergyLimit.lean` apply to periodic `C⁴` solutions of the Navier–Cauchy equation

## References
- M. Born, K. Huang, *Dynamical Theory of Crystal Lattices*, Ch. III
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics PhysicsMath.Elasticity.Linear
open scoped ContDiff

namespace PhysicsMath.Elasticity.FromLattice

/-- A sign `±1`. -/
def signStep (s : Bool) : ℤ := if s then 1 else -1

/-- The bond vectors of the simple cubic lattice: `±e_i`, and `±e_(i+1) ± e_(i+2)`. -/
def cubicStep : (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool) → Fin 3 → ℤ
  | .inl (i, s) => Pi.single i (signStep s)
  | .inr (i, s, s') => Pi.single (i + 1) (signStep s) + Pi.single (i + 2) (signStep s')

/-- The springs of the simple cubic lattice. -/
def cubicSprings (κ₁ κ₂ : ℝ) : Springs 3 ((Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool)) where
  bond b j := cubicStep b j
  stiffness := Sum.elim (fun _ => κ₁) fun _ => κ₂
  reverse := Equiv.sumCongr
    (Equiv.prodCongr (Equiv.refl _) ⟨not, not, Bool.not_not, Bool.not_not⟩)
    (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr
      ⟨not, not, Bool.not_not, Bool.not_not⟩ ⟨not, not, Bool.not_not, Bool.not_not⟩))
  bond_reverse b := by
    have h : ∀ s, signStep (!s) = -signStep s := fun s => by cases s <;> rfl
    have e : cubicStep (Equiv.sumCongr
          (Equiv.prodCongr (Equiv.refl (Fin 3)) ⟨not, not, Bool.not_not, Bool.not_not⟩)
          (Equiv.prodCongr (Equiv.refl (Fin 3)) (Equiv.prodCongr
            ⟨not, not, Bool.not_not, Bool.not_not⟩ ⟨not, not, Bool.not_not, Bool.not_not⟩)) b)
        = -cubicStep b := by
      rcases b with ⟨i, s⟩ | ⟨i, s, s'⟩
      · simp [cubicStep, h, Pi.single_neg]
      · simp [cubicStep, h, Pi.single_neg, add_comm]
    funext j
    rw [e]
    simp
  stiffness_reverse b := by cases b <;> rfl

theorem cubicSprings_bond (κ₁ κ₂ : ℝ) (b : (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool)) (j : Fin 3) :
    (cubicSprings κ₁ κ₂).bond b j = cubicStep b j := rfl

theorem cubicSprings_stiffness_nonneg {κ₁ κ₂ : ℝ} (h₁ : 0 ≤ κ₁) (h₂ : 0 ≤ κ₂)
    (b : (Fin 3 × Bool) ⊕ (Fin 3 × Bool × Bool)) : 0 ≤ (cubicSprings κ₁ κ₂).stiffness b := by
  cases b <;> assumption

/-- The Kronecker delta. -/
def delta (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- **The elastic constants of the simple cubic lattice**. -/
theorem elasticTensor_cubic (κ₁ κ₂ : ℝ) (i j k l : Fin 3) :
    (cubicSprings κ₁ κ₂).elasticTensor i j k l
      = κ₂ * (delta i j * delta k l + delta i k * delta j l + delta i l * delta j k)
        + (κ₁ - κ₂) * (delta i j * delta j k * delta k l) := by
  have h1 : ∀ (m : Fin 3) (s : Bool),
      (cubicSprings κ₁ κ₂).coefficient (.inl (m, s)) = κ₁ := by
    intro m s
    have : ∑ x, (cubicSprings κ₁ κ₂).bond (.inl (m, s)) x ^ 2 = 1 := by
      fin_cases m <;> cases s <;>
        simp [cubicSprings, cubicStep, signStep, Pi.single_apply]
    rw [Springs.coefficient, this, div_one]
    rfl
  have h2 : ∀ (m : Fin 3) (s s' : Bool),
      (cubicSprings κ₁ κ₂).coefficient (.inr (m, s, s')) = κ₂ / 2 := by
    intro m s s'
    have : ∑ x, (cubicSprings κ₁ κ₂).bond (.inr (m, s, s')) x ^ 2 = 2 := by
      fin_cases m <;> cases s <;> cases s' <;>
        simp [cubicSprings, cubicStep, signStep, Fin.sum_univ_three, Pi.single_apply] <;> norm_num
    rw [Springs.coefficient, this]
    rfl
  simp only [Springs.elasticTensor, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.sum_univ_three, h1, h2, cubicSprings_bond]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [cubicStep, signStep, delta] <;> ring

/-- **The isotropic case** `κ₁ = κ₂ = κ`: the force per volume of the continuum is that of Hooke's
law with the Lamé coefficients `lam = mu = κ`. -/
theorem elasticOperator_cubic_isotropic (κ : ℝ) {f : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ) (i : Fin 3) :
    (cubicSprings κ κ).elasticOperator f x i
      = (κ + κ) * partialDeriv i (fun y => ∑ k, partialDeriv k (fun z => f z k) y) x
        + κ * ∑ j, partialDeriv j (partialDeriv j fun y => f y i) x := by
  have hfk : ∀ k, ContDiff ℝ 2 fun y => f y k := contDiff_pi.1 hf
  have hdiv : partialDeriv i (fun y => ∑ k, partialDeriv k (fun z => f z k) y) x
      = ∑ k, partialDeriv i (partialDeriv k fun z => f z k) x :=
    partialDeriv_sum fun k _ =>
      (contDiff_partialDeriv (n := 1) (hfk k)).differentiable one_ne_zero x
  have comm : ∀ j k l : Fin 3, partialDeriv j (partialDeriv l fun y => f y k) x
      = partialDeriv l (partialDeriv j fun y => f y k) x :=
    fun j k l => partialDeriv_comm (hfk k) j l x
  rw [(cubicSprings κ κ).elasticOperator_eq_sum_elasticTensor hf, hdiv]
  simp only [elasticTensor_cubic, sub_self, zero_mul, add_zero, delta, Fin.sum_univ_three]
  fin_cases i <;> simp [comm _ _ 0, comm 2 _ 1] <;> ring

/-- A periodic `C⁴` solution of the Navier–Cauchy equation with `lam = mu = κ` and without body
force is a solution of the continuum equation of the cubic lattice with `κ₁ = κ₂ = κ`. -/
theorem isContinuumSolution_of_solvesNavierCauchy {ρ κ : ℝ} {u : VectorField}
    (h : SolvesNavierCauchy ρ κ κ 0 u) (hu : ContDiff ℝ 4 u)
    (hp : ∀ t, IsPeriodic fun y => u (event t y)) :
    IsContinuumSolution (cubicSprings κ κ) ρ fun t y => u (event t y) := by
  have hev : ContDiff ℝ 4 fun p : ℝ × (Fin 3 → ℝ) => event p.1 p.2 := by
    refine contDiff_pi.2 fun μ => ?_
    refine Fin.cases ?_ (fun j => ?_) μ
    · exact contDiff_fst
    · exact (contDiff_pi.1 (contDiff_id (E := Fin 3 → ℝ)) j).comp contDiff_snd
  have hslice : ContDiff ℝ 4 fun p : ℝ × (Fin 3 → ℝ) => u (event p.1 p.2) := hu.comp hev
  refine ⟨hslice, hp, fun t x i => ?_⟩
  have hui : ContDiff ℝ 2 fun p => u p i := (contDiff_pi.1 hu i).of_le (by norm_num)
  have huk : ∀ k, ContDiff ℝ 2 fun p => u p k := fun k =>
    (contDiff_pi.1 hu k).of_le (by norm_num)
  have hf : ContDiff ℝ 2 fun y => u (event t y) :=
    (hslice.comp (contDiff_const.prodMk contDiff_id)).of_le (by norm_num)
  have hd1 : ∀ (k : Fin 3) (μ : Fin 4),
      Differentiable ℝ (partialDeriv μ fun p => u p k) := fun k μ =>
    (contDiff_partialDeriv (n := 1) (huk k)).differentiable one_ne_zero
  -- time derivatives
  have htime : iteratedDeriv 2 (fun s => u (event s x) i) t
      = partialDeriv 0 (partialDeriv 0 fun p => u p i) (event t x) := by
    have h1 : deriv (fun s => u (event s x) i)
        = fun s => partialDeriv 0 (fun p => u p i) (event s x) :=
      funext fun s => (partialDeriv_zero_eq_slice (G := fun p => u p i) (p := event s x)
        (hui.differentiable two_ne_zero _)).symm
    rw [iteratedDeriv_succ, iteratedDeriv_one, h1]
    exact (partialDeriv_zero_eq_slice (p := event t x) (hd1 i 0 _)).symm
  -- space derivatives
  have hspace : ∀ (k : Fin 3) (j : Fin 3) (y : Fin 3 → ℝ),
      partialDeriv j (fun z => u (event t z) k) y
        = partialDeriv j.succ (fun p => u p k) (event t y) := fun k j y =>
    (partialDeriv_succ_eq_slice (G := fun p => u p k) (p := event t y)
      ((huk k).differentiable two_ne_zero _) j).symm
  have hspace2 : ∀ (k : Fin 3) (μ : Fin 4) (j : Fin 3),
      partialDeriv j (fun z => partialDeriv μ (fun p => u p k) (event t z)) x
        = partialDeriv j.succ (partialDeriv μ fun p => u p k) (event t x) := fun k μ j =>
    (partialDeriv_succ_eq_slice (p := event t x) (hd1 k μ _) j).symm
  have hdiv : partialDeriv i (fun y => ∑ k, partialDeriv k (fun z => u (event t z) k) y) x
      = partialDeriv i.succ (spatialDiv u) (event t x) := by
    have e1 : (fun y => ∑ k, partialDeriv k (fun z => u (event t z) k) y)
        = fun y => spatialDiv u (event t y) := by
      funext y
      exact Finset.sum_congr rfl fun k _ => hspace k k y
    have hdd : Differentiable ℝ (spatialDiv u) := by
      unfold spatialDiv
      exact Differentiable.fun_sum fun k _ => hd1 k k.succ
    rw [e1]
    exact (partialDeriv_succ_eq_slice (p := event t x) (hdd _) i).symm
  have hlap : ∑ j, partialDeriv j (partialDeriv j fun y => u (event t y) i) x
      = spatialLaplacian (fun p => u p i) (event t x) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (partialDeriv j fun y => u (event t y) i)
        = fun y => partialDeriv j.succ (fun p => u p i) (event t y) from
      funext fun y => hspace i j y]
    exact hspace2 i j.succ j
  rw [htime, elasticOperator_cubic_isotropic κ hf, hdiv, hlap]
  have := h.eq (event t x) i
  simpa using this

/-- The force per volume of the isotropic cubic lattice tends to `∇·σ`, the force of the stress of
Hooke's law with `lam = mu = κ`. -/
theorem tendsto_latticeForceDensity_cubic (κ : ℝ) {u : VectorField} (hu : ContDiff ℝ 2 u) (t : ℝ)
    (x : Fin 3 → ℝ) (i : Fin 3) :
    Filter.Tendsto (fun a => (cubicSprings κ κ).latticeForceDensity a (fun y => u (event t y)) x i)
      (nhdsWithin 0 {0}ᶜ) (nhds (tensorDivergence (stress κ κ u) (event t x) i)) := by
  have hev : ContDiff ℝ 2 fun y : Fin 3 → ℝ => event t y := by
    refine contDiff_pi.2 fun μ => ?_
    refine Fin.cases ?_ (fun j => ?_) μ
    · exact contDiff_const
    · exact contDiff_pi.1 contDiff_id j
  have hf : ContDiff ℝ 2 fun y => u (event t y) := hu.comp hev
  have h := (cubicSprings κ κ).tendsto_latticeForceDensity hf x i
  have huk : ∀ k, ContDiff ℝ 2 fun p => u p k := contDiff_pi.1 hu
  have hd1 : ∀ (k : Fin 3) (μ : Fin 4),
      Differentiable ℝ (partialDeriv μ fun p => u p k) := fun k μ =>
    (contDiff_partialDeriv (n := 1) (huk k)).differentiable one_ne_zero
  have hspace : ∀ (k j : Fin 3) (y : Fin 3 → ℝ),
      partialDeriv j (fun z => u (event t z) k) y
        = partialDeriv j.succ (fun p => u p k) (event t y) := fun k j y =>
    (partialDeriv_succ_eq_slice (G := fun p => u p k) (p := event t y)
      ((huk k).differentiable two_ne_zero _) j).symm
  have e : (cubicSprings κ κ).elasticOperator (fun y => u (event t y)) x i
      = tensorDivergence (stress κ κ u) (event t x) i := by
    rw [elasticOperator_cubic_isotropic κ hf, tensorDivergence_stress hu]
    have e1 : (fun y => ∑ k, partialDeriv k (fun z => u (event t z) k) y)
        = fun y => spatialDiv u (event t y) := by
      funext y
      exact Finset.sum_congr rfl fun k _ => hspace k k y
    have hdd : Differentiable ℝ (spatialDiv u) := by
      unfold spatialDiv
      exact Differentiable.fun_sum fun k _ => hd1 k k.succ
    have hdiv : partialDeriv i (fun y => spatialDiv u (event t y)) x
        = partialDeriv i.succ (spatialDiv u) (event t x) :=
      (partialDeriv_succ_eq_slice (p := event t x) (hdd _) i).symm
    have hlap : ∑ j, partialDeriv j (partialDeriv j fun y => u (event t y) i) x
        = spatialLaplacian (fun p => u p i) (event t x) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show (partialDeriv j fun y => u (event t y) i)
          = fun y => partialDeriv j.succ (fun p => u p i) (event t y) from
        funext fun y => hspace i j y]
      exact (partialDeriv_succ_eq_slice (p := event t x) (hd1 i j.succ _) j).symm
    rw [e1, hdiv, hlap]
  rwa [e] at h

/-- **The cubic lattice converges to the isotropic elastic body** with second order in the spacing:
for a periodic `C⁴` solution `u` of the Navier–Cauchy equation with `lam = mu = κ` there is a
constant `C` such that the lattice solutions with the same initial data differ from `u` by at most
`C a²` on `[0, T]` in the discrete energy norm. `sqrt_latticeEnergy_error_le` gives `C` explicitly.
-/
theorem exists_bound_error_cubic {ρ κ : ℝ} (hρ : 0 < ρ) (hκ : 0 ≤ κ) {u : VectorField}
    (h : SolvesNavierCauchy ρ κ κ 0 u) (hu : ContDiff ℝ 4 u)
    (hp : ∀ t, IsPeriodic fun y => u (event t y)) (T : ℝ) :
    ∃ C, ∀ (N : ℕ) [NeZero N] (w v : ℝ → Site 3 N → Fin 3 → ℝ),
      IsLatticeMotion (cubicSprings κ κ) cubicStep ρ w v →
      w 0 = sample (fun t y => u (event t y)) 0 →
      v 0 = sampleVelocity (fun t y => u (event t y)) 0 → ∀ t ∈ Set.Icc 0 T,
        √(latticeEnergy (cubicSprings κ κ) cubicStep ρ
            (w t - sample (fun t y => u (event t y)) t)
            (v t - sampleVelocity (fun t y => u (event t y)) t))
          ≤ C * (1 / N) ^ 2 :=
  exists_bound_error (cubicSprings_bond κ κ) (cubicSprings_stiffness_nonneg hκ hκ) hρ
    (isContinuumSolution_of_solvesNavierCauchy h hu hp) T

end PhysicsMath.Elasticity.FromLattice
