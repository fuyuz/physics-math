module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.Measure
public import PhysicsMath.ContinuumMechanics.Foundations.AngularMomentum
public import PhysicsMath.ContinuumMechanics.FromParticles.Postulates
public import PhysicsMath.Mathematics.Slices
public import PhysicsMath.Mathematics.TimeSpaceSplit

/-!
# Balance of mass, momentum and angular momentum from Newton's laws

The averaged fields of a system of particles satisfy the postulates of
`ContinuumMechanics/Foundations/Postulates.lean` exactly, for every weight function and every number
of particles. No limit and no statistical assumption is involved.

## Physical assumptions
- Newton's laws for the particles (`IsParticleMotion`); for angular momentum also central forces
  (`IsCentral`).

## Main results
- `isMassConserved`, `solvesContinuity`: `∂_t ρ + ∇·(ρ v) = 0`
- `isMomentumBalanced`, `solvesMomentum`: the balance of momentum, with the stress of Irving,
  Kirkwood and Hardy and the body force `f / ρ` per mass
- `isSymm_stress`, `isAngularMomentumBalanced`
- `integral_density`: the total mass

## What this does **not** show
How the stress `σ` depends on the averaged fields. `σ` still depends on the positions and velocities
of all particles, so the equations are not closed: neither Hooke's law nor Newton's law of
viscosity, nor any equation of state, follows here.

The balance of angular momentum is that of the moment `x × ρv` of the averaged momentum, taken at
the point of observation `x`. The average of the moments `x_k × m_k v_k` of the particles differs
from it by the moment of momentum relative to `x`, about which nothing is said.

## References
- J. H. Irving, J. G. Kirkwood, *The statistical mechanical theory of transport processes. IV. The
  equations of hydrodynamics*, J. Chem. Phys. **18** (1950) 817
- R. J. Hardy, *Formulas for determining local properties in molecular-dynamics simulations: shock
  waves*, J. Chem. Phys. **76** (1982) 622
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.ContinuumMechanics.FromParticles

/-! ### Time and position of an event -/

theorem event_space (p : Event) : event (p 0) (space p) = p := event_eta p

@[simp]
theorem space_event (t : ℝ) (x : Fin 3 → ℝ) : space (event t x) = x := rfl

theorem contDiff_space {n : ℕ∞ω} : ContDiff ℝ n space :=
  contDiff_pi.2 fun i => contDiff_pi.1 (contDiff_id (E := Event)) i.succ

/-! ### The weight of one particle -/

variable {ι : Type*} [Fintype ι] {w : (Fin 3 → ℝ) → ℝ} {m : ι → ℝ} {X : ι → ℝ → Fin 3 → ℝ}
  {F : ι → ι → ℝ → Fin 3 → ℝ} {b : VectorField}

omit [Fintype ι] in
theorem contDiff_position_time {n : ℕ∞ω} (hX : ∀ k, ContDiff ℝ n (X k)) (k : ι) :
    ContDiff ℝ n fun p : Event => X k (p 0) :=
  (hX k).comp contDiff_time

omit [Fintype ι] in
theorem contDiff_kernel {n : ℕ∞ω} (hw : ContDiff ℝ n w) (hX : ∀ k, ContDiff ℝ n (X k)) (k : ι) :
    ContDiff ℝ n (kernel w X k) :=
  hw.comp (contDiff_space.sub (contDiff_position_time hX k))

omit [Fintype ι] in
/-- `∂_j w(x - x_k) = (∂_j w)(x - x_k)`. -/
theorem partialDeriv_succ_kernel (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 1 (X k)) (k : ι)
    (j : Fin 3) (p : Event) :
    partialDeriv j.succ (kernel w X k) p = partialDeriv j w (space p - X k (p 0)) := by
  rw [partialDeriv_succ_eq_slice ((contDiff_kernel hw hX k).differentiable one_ne_zero p)]
  have h : HasFDerivAt (fun x : Fin 3 → ℝ => w (x - X k (p 0)))
      (fderiv ℝ w (space p - X k (p 0))) (space p) := by
    have h1 := (hw.differentiable one_ne_zero (space p - X k (p 0))).hasFDerivAt
    exact h1.comp (space p) ((hasFDerivAt_id (space p)).sub_const (X k (p 0)))
  change fderiv ℝ (fun x => w (x - X k (p 0))) (space p) (Pi.single j 1) = _
  rw [h.fderiv]
  rfl

omit [Fintype ι] in
/-- `∂_t w(x - x_k(t)) = -v_k · ∇w`. -/
theorem partialDeriv_zero_kernel (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 1 (X k)) (k : ι)
    (p : Event) :
    partialDeriv 0 (kernel w X k) p
      = -∑ j, deriv (X k) (p 0) j * partialDeriv j w (space p - X k (p 0)) := by
  rw [partialDeriv_zero_eq_slice ((contDiff_kernel hw hX k).differentiable one_ne_zero p)]
  have h1 := (hw.differentiable one_ne_zero (space p - X k (p 0))).hasFDerivAt
  have h2 : HasDerivAt (fun s => space p - X k s) (-deriv (X k) (p 0)) (p 0) :=
    ((hX k).differentiable one_ne_zero (p 0)).hasDerivAt.const_sub (space p)
  have h : HasDerivAt (fun s => w (space p - X k s))
      (fderiv ℝ w (space p - X k (p 0)) (-deriv (X k) (p 0))) (p 0) :=
    h1.comp_hasDerivAt (p 0) h2
  change deriv (fun s => w (space p - X k s)) (p 0) = _
  simp only [h.deriv, map_neg, fderiv_apply_eq_sum, smul_eq_mul]

/-! ### Sums of particle fields -/

/-- `∂_j ∑ c_k(t) w(x - x_k) = ∑ c_k ∂_j w`. -/
theorem partialDeriv_succ_sum (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 1 (X k))
    {c : ι → ℝ → ℝ} (hc : ∀ k, ContDiff ℝ 1 (c k)) (j : Fin 3) (p : Event) :
    partialDeriv j.succ (fun q => ∑ k, c k (q 0) * kernel w X k q) p
      = ∑ k, c k (p 0) * partialDeriv j w (space p - X k (p 0)) := by
  have hck : ∀ k, ContDiff ℝ 1 fun q : Event => c k (q 0) := fun k => (hc k).comp contDiff_time
  rw [partialDeriv_sum (f := fun k q => c k (q 0) * kernel w X k q) fun k _ =>
    ((hck k).mul (contDiff_kernel hw hX k)).differentiable one_ne_zero p]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : partialDeriv j.succ (fun q : Event => c k (q 0)) p = 0 := by
    rw [partialDeriv_succ_eq_slice ((hck k).differentiable one_ne_zero p)]
    exact partialDeriv_const j (c k (p 0)) (space p)
  rw [partialDeriv_mul ((hck k).differentiable one_ne_zero p)
    ((contDiff_kernel hw hX k).differentiable one_ne_zero p), h0,
    partialDeriv_succ_kernel hw hX]
  ring

/-- `∂_t ∑ c_k(t) w(x - x_k(t)) = ∑ (c_k' w - c_k v_k · ∇w)`. -/
theorem partialDeriv_zero_sum (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 1 (X k))
    {c : ι → ℝ → ℝ} (hc : ∀ k, ContDiff ℝ 1 (c k)) (p : Event) :
    partialDeriv 0 (fun q => ∑ k, c k (q 0) * kernel w X k q) p
      = ∑ k, (deriv (c k) (p 0) * kernel w X k p
        - c k (p 0) * ∑ j, deriv (X k) (p 0) j * partialDeriv j w (space p - X k (p 0))) := by
  have hck : ∀ k, ContDiff ℝ 1 fun q : Event => c k (q 0) := fun k => (hc k).comp contDiff_time
  rw [partialDeriv_sum (f := fun k q => c k (q 0) * kernel w X k q) fun k _ =>
    ((hck k).mul (contDiff_kernel hw hX k)).differentiable one_ne_zero p]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h0 : partialDeriv 0 (fun q : Event => c k (q 0)) p = deriv (c k) (p 0) := by
    rw [partialDeriv_zero_eq_slice ((hck k).differentiable one_ne_zero p)]
    rfl
  rw [partialDeriv_mul ((hck k).differentiable one_ne_zero p)
    ((contDiff_kernel hw hX k).differentiable one_ne_zero p), h0,
    partialDeriv_zero_kernel hw hX]
  ring

theorem contDiff_sum_kernel (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 1 (X k))
    {c : ι → ℝ → ℝ} (hc : ∀ k, ContDiff ℝ 1 (c k)) :
    ContDiff ℝ 1 fun q : Event => ∑ k, c k (q 0) * kernel w X k q :=
  ContDiff.sum fun k _ => ((hc k).comp contDiff_time).mul (contDiff_kernel hw hX k)

/-! ### Density and mean velocity -/

theorem density_pos [Nonempty ι] (hw : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k) (p : Event) :
    0 < density w m X p :=
  Finset.sum_pos (fun k _ => mul_pos (hm k) (hw _)) Finset.univ_nonempty

/-- `ρ` times an average is the sum. -/
theorem density_mul_div (hw : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k) (c : ι → ℝ) (p : Event) :
    density w m X p * ((∑ k, c k * kernel w X k p) / density w m X p)
      = ∑ k, c k * kernel w X k p := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [density]
  · exact mul_div_cancel₀ _ (density_pos hw hm p).ne'

theorem density_mul_velocity (hw : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k) (p : Event) (i : Fin 3) :
    density w m X p * velocityField w m X p i = momentumDensity w m X p i :=
  density_mul_div hw hm (fun k => m k * deriv (X k) (p 0) i) p

theorem density_mul_meanBodyForce (hw : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k) (p : Event)
    (i : Fin 3) :
    density w m X p * meanBodyForce w m X b p i = forceDensity w m X b p i :=
  density_mul_div hw hm (fun k => m k * b (event (p 0) (X k (p 0))) i) p

omit [Fintype ι] in
theorem contDiff_deriv_position (hX : ∀ k, ContDiff ℝ 2 (X k)) (k : ι) (i : Fin 3) :
    ContDiff ℝ 1 fun t => deriv (X k) t i :=
  contDiff_pi.1 (ContDiff.deriv' (n := 1) (hX k)) i

omit [Fintype ι] in
/-- `(x_k')' = x_k''`, component by component. -/
theorem deriv_deriv_apply (hX : ∀ k, ContDiff ℝ 2 (X k)) (k : ι) (i : Fin 3) (t : ℝ) :
    deriv (fun s => deriv (X k) s i) t = deriv (deriv (X k)) t i := by
  have h := ((ContDiff.deriv' (n := 1) (hX k)).differentiable one_ne_zero t).hasDerivAt
  exact (hasDerivAt_pi.1 h i).deriv

theorem contDiff_density (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 1 (X k)) :
    ContDiff ℝ 1 (density w m X) :=
  contDiff_sum_kernel (c := fun k _ => m k) hw hX fun _ => contDiff_const

theorem contDiff_momentumDensity (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 2 (X k)) :
    ContDiff ℝ 1 (momentumDensity w m X) :=
  contDiff_pi.2 fun i => contDiff_sum_kernel (c := fun k t => m k * deriv (X k) t i) hw
    (fun k => (hX k).of_le one_le_two)
    fun k => contDiff_const.mul (contDiff_deriv_position hX k i)

/-- An average `∑ c_k w(x - x_k) / ρ` over the particles of smooth quantities is smooth. Without
particles it vanishes. -/
theorem contDiff_average (hw : ContDiff ℝ 1 w) (hw0 : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k)
    (hX : ∀ k, ContDiff ℝ 1 (X k)) {c : ι → ScalarField} (hc : ∀ k, ContDiff ℝ 1 (c k)) :
    ContDiff ℝ 1 fun p => (∑ k, c k p * kernel w X k p) / density w m X p := by
  rcases isEmpty_or_nonempty ι with h | h
  · simpa using contDiff_const
  · exact (ContDiff.sum fun k _ => (hc k).mul (contDiff_kernel hw hX k)).div
      (contDiff_density hw hX) fun p => (density_pos hw0 hm p).ne'

/-- An average over the particles of continuous quantities is continuous. -/
theorem continuous_average (hw : ContDiff ℝ 1 w) (hw0 : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k)
    (hX : ∀ k, ContDiff ℝ 1 (X k)) {c : ι → ScalarField} (hc : ∀ k, Continuous (c k)) :
    Continuous fun p => (∑ k, c k p * kernel w X k p) / density w m X p := by
  rcases isEmpty_or_nonempty ι with h | h
  · simpa using continuous_const
  · exact (continuous_finsetSum _ fun k _ => (hc k).mul (contDiff_kernel hw hX k).continuous).div
      (contDiff_density hw hX).continuous fun p => (density_pos hw0 hm p).ne'

theorem contDiff_velocityField (hw : ContDiff ℝ 1 w) (hw0 : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k)
    (hX : ∀ k, ContDiff ℝ 2 (X k)) : ContDiff ℝ 1 (velocityField w m X) :=
  contDiff_pi.2 fun i => contDiff_average hw hw0 hm (fun k => (hX k).of_le one_le_two)
    fun k => contDiff_const.mul ((contDiff_deriv_position hX k i).comp contDiff_time)

/-! ### Conservation of mass -/

variable (A : Averaging)

theorem contDiff_weight : ContDiff ℝ 1 A.weight := A.contDiff.of_le (by exact_mod_cast le_top)

variable {A}

/-- **Conservation of mass** for the averaged fields. Only the smoothness of the trajectories is
used, not the equations of motion. -/
theorem isMassConserved (hm : ∀ k, 0 < m k) (hX : ∀ k, ContDiff ℝ 2 (X k)) :
    IsMassConserved (density A.weight m X) (velocityField A.weight m X) := by
  have hw := contDiff_weight A
  have hX1 : ∀ k, ContDiff ℝ 1 (X k) := fun k => (hX k).of_le one_le_two
  have hflux : (fun x j => density A.weight m X x * velocityField A.weight m X x j)
      = momentumDensity A.weight m X := by
    funext x j
    exact density_mul_velocity A.pos hm x j
  rw [IsMassConserved, hflux, isBalanced_iff (s := 0) (contDiff_density hw hX1)
    (contDiff_momentumDensity hw hX) continuous_const]
  intro p
  have h0 : partialDeriv 0 (density A.weight m X) p
      = -∑ k, m k * ∑ j, deriv (X k) (p 0) j
          * partialDeriv j A.weight (space p - X k (p 0)) := by
    have := partialDeriv_zero_sum (c := fun k _ => m k) hw hX1 (fun _ => contDiff_const) p
    simp only [deriv_const', zero_mul, zero_sub, Finset.sum_neg_distrib] at this
    exact this
  have hj : ∀ j : Fin 3, partialDeriv j.succ (fun y => momentumDensity A.weight m X y j) p
      = ∑ k, m k * deriv (X k) (p 0) j * partialDeriv j A.weight (space p - X k (p 0)) :=
    fun j => partialDeriv_succ_sum (c := fun k t => m k * deriv (X k) t j) hw hX1
      (fun k => contDiff_const.mul (contDiff_deriv_position hX k j)) j p
  simp only [spatialDiv, hj, h0, Pi.zero_apply]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, mul_assoc, neg_add_cancel]

/-- The **continuity equation** `∂_t ρ + ∇·(ρv) = 0`. -/
theorem solvesContinuity (hm : ∀ k, 0 < m k) (hX : ∀ k, ContDiff ℝ 2 (X k)) :
    SolvesContinuity (density A.weight m X) (velocityField A.weight m X) :=
  (isMassConserved_iff
    (contDiff_density (contDiff_weight A) fun k => (hX k).of_le one_le_two)
    (contDiff_velocityField (contDiff_weight A) A.pos hm hX)).1 (isMassConserved hm hX)

/-! ### The interaction stress -/

omit [Fintype ι] in
theorem contDiff_bondWeight (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 1 (X k)) (k l : ι) :
    ContDiff ℝ 1 (bondWeight w X k l) :=
  contDiff_segmentAverage (n := 1) hw (contDiff_position_time hX k)
    (contDiff_position_time hX l) contDiff_space

theorem contDiff_interactionStress (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 1 (X k))
    (hF : ∀ k l, ContDiff ℝ 1 (F k l)) (i j : Fin 3) :
    ContDiff ℝ 1 fun p => interactionStress w X F p i j := by
  refine contDiff_const.mul (ContDiff.sum fun k _ => ContDiff.sum fun l _ => ?_)
  refine ((?_ : ContDiff ℝ 1 fun p : Event => F k l (p 0) i).mul ?_).mul
    (contDiff_bondWeight hw hX k l)
  · exact (contDiff_pi.1 (hF k l) i).comp contDiff_time
  · exact (contDiff_pi.1 (contDiff_position_time hX k) j).sub
      (contDiff_pi.1 (contDiff_position_time hX l) j)

/-- The divergence of a flux `∑ c_kl (x_k - x_l) B_kl` along the bonds between the particles,
with antisymmetric rates `c_kl = -c_lk`, is `-2 ∑ c_kl w(x - x_k)`. -/
theorem spatialDiv_bondFlux (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 1 (X k))
    {c : ι → ι → ℝ → ℝ} (hc : ∀ k l, ContDiff ℝ 1 (c k l)) (hanti : ∀ k l t, c k l t = -c l k t)
    (p : Event) :
    spatialDiv (fun q j => ∑ k, ∑ l, c k l (q 0) * (X k (q 0) j - X l (q 0) j)
        * bondWeight w X k l q) p
      = -2 * ∑ k, (∑ l, c k l (p 0)) * kernel w X k p := by
  have hB : ∀ k l : ι, DifferentiableAt ℝ (bondWeight w X k l) p := fun k l =>
    (contDiff_bondWeight hw hX k l).differentiable one_ne_zero p
  have hcd : ∀ k l j, ContDiff ℝ 1 fun q : Event => c k l (q 0) * (X k (q 0) j - X l (q 0) j) :=
    fun k l j => ((hc k l).comp contDiff_time).mul
      ((contDiff_pi.1 (contDiff_position_time hX k) j).sub
        (contDiff_pi.1 (contDiff_position_time hX l) j))
  have hj : ∀ j : Fin 3, partialDeriv j.succ (fun q : Event =>
        ∑ k, ∑ l, c k l (q 0) * (X k (q 0) j - X l (q 0) j) * bondWeight w X k l q) p
      = ∑ k, ∑ l, c k l (p 0) * (X k (p 0) j - X l (p 0) j)
          * partialDeriv j (segmentAverage w (X k (p 0)) (X l (p 0))) (space p) := by
    intro j
    have hterm : ∀ k l : ι, DifferentiableAt ℝ (fun q : Event =>
        c k l (q 0) * (X k (q 0) j - X l (q 0) j) * bondWeight w X k l q) p := fun k l =>
      ((hcd k l j).differentiable one_ne_zero p).mul (hB k l)
    rw [partialDeriv_sum fun k _ => DifferentiableAt.fun_sum fun l _ => hterm k l]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialDeriv_sum fun l _ => hterm k l]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h0 : partialDeriv j.succ (fun q : Event => c k l (q 0) * (X k (q 0) j - X l (q 0) j)) p
        = 0 := by
      rw [partialDeriv_succ_eq_slice ((hcd k l j).differentiable one_ne_zero p)]
      exact partialDeriv_const j (c k l (p 0) * (X k (p 0) j - X l (p 0) j)) (space p)
    rw [partialDeriv_mul ((hcd k l j).differentiable one_ne_zero p) (hB k l), h0,
      partialDeriv_succ_eq_slice (hB k l), zero_mul, zero_add]
    rfl
  have hbond : ∀ k l : ι, ∑ j, c k l (p 0) * (X k (p 0) j - X l (p 0) j)
        * partialDeriv j (segmentAverage w (X k (p 0)) (X l (p 0))) (space p)
      = c k l (p 0) * (kernel w X l p - kernel w X k p) := by
    intro k l
    have h := sum_mul_partialDeriv_segmentAverage hw (X k (p 0)) (X l (p 0)) (space p)
    simp only [kernel, ← h, Finset.mul_sum, mul_assoc, Pi.sub_apply]
  have hswap : ∑ k, ∑ l, c k l (p 0) * kernel w X l p
      = -∑ k, ∑ l, c k l (p 0) * kernel w X k p := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hanti l k, neg_mul]
  have hsum : ∑ j : Fin 3, ∑ k, ∑ l, c k l (p 0) * (X k (p 0) j - X l (p 0) j)
        * partialDeriv j (segmentAverage w (X k (p 0)) (X l (p 0))) (space p)
      = ∑ k, ∑ l, c k l (p 0) * (kernel w X l p - kernel w X k p) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => hbond k l
  simp only [spatialDiv, hj]
  rw [hsum]
  simp only [mul_sub, Finset.sum_sub_distrib, hswap, Finset.sum_mul]
  ring

/-- The divergence of the interaction stress is the sum of the internal forces, each at the place of
the particle on which it acts. This uses only Newton's third law. -/
theorem tensorDivergence_interactionStress (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 1 (X k))
    (hF : ∀ k l, ContDiff ℝ 1 (F k l)) (h3 : ∀ k l t, F k l t = -F l k t) (p : Event)
    (i : Fin 3) :
    tensorDivergence (interactionStress w X F) p i
      = ∑ k, (∑ l, F k l (p 0) i) * kernel w X k p := by
  have h := spatialDiv_bondFlux (w := w) (X := X) (c := fun k l t => F k l t i) hw hX
    (fun k l => contDiff_pi.1 (hF k l) i) (fun k l t => by rw [h3 k l, Pi.neg_apply]) p
  have hd : ∀ j : Fin 3, DifferentiableAt ℝ (fun q : Event =>
      ∑ k, ∑ l, F k l (q 0) i * (X k (q 0) j - X l (q 0) j) * bondWeight w X k l q) p := by
    intro j
    refine (ContDiff.sum fun k _ => ContDiff.sum fun l _ => ?_ : ContDiff ℝ 1 _).differentiable
      one_ne_zero p
    exact (((contDiff_pi.1 (hF k l) i).comp contDiff_time).mul
      ((contDiff_pi.1 (contDiff_position_time hX k) j).sub
        (contDiff_pi.1 (contDiff_position_time hX l) j))).mul (contDiff_bondWeight hw hX k l)
  have e : tensorDivergence (interactionStress w X F) p i
      = -(1 / 2) * spatialDiv (fun q j => ∑ k, ∑ l, F k l (q 0) i * (X k (q 0) j - X l (q 0) j)
          * bondWeight w X k l q) p := by
    rw [spatialDiv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => partialDeriv_const_mul _ (hd j)
  rw [e, h]
  ring

/-! ### Balance of momentum -/

/-- The flux of momentum is that carried by all particles minus the interaction stress. -/
theorem momentumFlux_eq (hw : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k) (p : Event) (i j : Fin 3) :
    density w m X p * velocityField w m X p i * velocityField w m X p j - stress w m X F p i j
      = (∑ k, m k * deriv (X k) (p 0) i * deriv (X k) (p 0) j * kernel w X k p)
        - interactionStress w X F p i j := by
  have hi := density_mul_velocity (X := X) hw hm p i
  have hj := density_mul_velocity (X := X) hw hm p j
  have hkin : kineticStress w m X p i j
      = -(∑ k, m k * deriv (X k) (p 0) i * deriv (X k) (p 0) j * kernel w X k p)
        + velocityField w m X p j * momentumDensity w m X p i
        + velocityField w m X p i * momentumDensity w m X p j
        - velocityField w m X p i * velocityField w m X p j * density w m X p := by
    simp only [kineticStress, Matrix.of_apply, momentumDensity, density, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [stress, Matrix.add_apply, hkin, ← hi, ← hj]
  ring

theorem contDiff_stress (h : IsParticleMotion m X F b) (i j : Fin 3) :
    ContDiff ℝ 1 fun p => stress A.weight m X F p i j := by
  have hw := contDiff_weight A
  have hX1 : ∀ k, ContDiff ℝ 1 (X k) := fun k => (h.contDiff_position k).of_le one_le_two
  have hv := contDiff_velocityField hw A.pos h.mass_pos h.contDiff_position
  refine ContDiff.add ?_ (contDiff_interactionStress hw hX1 h.contDiff_force i j)
  refine (ContDiff.sum fun k _ => ?_).neg
  have hu : ∀ i, ContDiff ℝ 1 fun p : Event => deriv (X k) (p 0) i := fun i =>
    (contDiff_deriv_position h.contDiff_position k i).comp contDiff_time
  exact ((contDiff_const.mul ((hu i).sub (contDiff_pi.1 hv i))).mul
    ((hu j).sub (contDiff_pi.1 hv j))).mul (contDiff_kernel hw hX1 k)

theorem continuous_forceDensity (hw : Continuous w) (hX : ∀ k, Continuous (X k))
    (hb : Continuous b) : Continuous (forceDensity w m X b) := by
  refine continuous_pi fun i => continuous_finsetSum _ fun k _ => ?_
  have ht : Continuous fun p : Event => p 0 := continuous_apply 0
  refine (continuous_const.mul ((continuous_apply i).comp
    (hb.comp (ht.event ((hX k).comp ht))))).mul ?_
  exact hw.comp (contDiff_space.continuous (n := 0) |>.sub ((hX k).comp ht))

theorem continuous_meanBodyForce (hm : ∀ k, 0 < m k) (hX : ∀ k, ContDiff ℝ 1 (X k))
    (hb : Continuous b) : Continuous (meanBodyForce A.weight m X b) := by
  have ht : Continuous fun p : Event => p 0 := continuous_apply 0
  exact continuous_pi fun i => continuous_average (contDiff_weight A) A.pos hm hX fun k =>
    continuous_const.mul ((continuous_apply i).comp
      (hb.comp (ht.event ((hX k).continuous.comp ht))))

/-- **Balance of momentum** for the averaged fields, with the stress of the particles and the body
force `f / ρ` per mass. -/
theorem isMomentumBalanced (h : IsParticleMotion m X F b) :
    IsMomentumBalanced (density A.weight m X) (velocityField A.weight m X)
      (stress A.weight m X F) (meanBodyForce A.weight m X b) := by
  intro i
  have hw := contDiff_weight A
  have hm := h.mass_pos
  have hX := h.contDiff_position
  have hX1 : ∀ k, ContDiff ℝ 1 (X k) := fun k => (hX k).of_le one_le_two
  have hP : (fun x => density A.weight m X x * velocityField A.weight m X x i)
      = fun x => momentumDensity A.weight m X x i := by
    funext x
    exact density_mul_velocity A.pos hm x i
  have hQ : (fun x j => density A.weight m X x * velocityField A.weight m X x i
        * velocityField A.weight m X x j - stress A.weight m X F x i j)
      = fun x j => (∑ k, m k * deriv (X k) (x 0) i * deriv (X k) (x 0) j * kernel A.weight X k x)
        - interactionStress A.weight X F x i j := by
    funext x j
    exact momentumFlux_eq A.pos hm x i j
  have hS : (fun x => density A.weight m X x * meanBodyForce A.weight m X b x i)
      = fun x => forceDensity A.weight m X b x i := by
    funext x
    exact density_mul_meanBodyForce A.pos hm x i
  have hcoef : ∀ j : Fin 3, ∀ k, ContDiff ℝ 1 fun t => m k * deriv (X k) t i * deriv (X k) t j :=
    fun j k => (contDiff_const.mul (contDiff_deriv_position hX k i)).mul
      (contDiff_deriv_position hX k j)
  have hQ1 : ∀ j : Fin 3, ContDiff ℝ 1 fun x : Event =>
      ∑ k, m k * deriv (X k) (x 0) i * deriv (X k) (x 0) j * kernel A.weight X k x := fun j =>
    contDiff_sum_kernel (c := fun k t => m k * deriv (X k) t i * deriv (X k) t j) hw hX1 (hcoef j)
  have hI := fun j => contDiff_interactionStress hw hX1 h.contDiff_force i j
  rw [hP, hQ, hS, isBalanced_iff (s := fun x => forceDensity A.weight m X b x i)
    (contDiff_pi.1 (contDiff_momentumDensity hw hX) i)
    (contDiff_pi.2 fun j => (hQ1 j).sub (hI j))
    ((continuous_apply i).comp (continuous_forceDensity A.contDiff.continuous
      (fun k => (hX k).continuous) h.continuous_bodyForce))]
  intro p
  have h0 : partialDeriv 0 (fun x => momentumDensity A.weight m X x i) p
      = ∑ k, (m k * deriv (deriv (X k)) (p 0) i * kernel A.weight X k p
        - m k * deriv (X k) (p 0) i * ∑ j, deriv (X k) (p 0) j
          * partialDeriv j A.weight (space p - X k (p 0))) := by
    refine (partialDeriv_zero_sum (c := fun k t => m k * deriv (X k) t i) hw hX1
      (fun k => contDiff_const.mul (contDiff_deriv_position hX k i)) p).trans ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [deriv_const_mul _ ((contDiff_deriv_position hX k i).differentiable one_ne_zero _),
      deriv_deriv_apply hX]
  have hj : ∀ j : Fin 3, partialDeriv j.succ (fun x =>
        (∑ k, m k * deriv (X k) (x 0) i * deriv (X k) (x 0) j * kernel A.weight X k x)
          - interactionStress A.weight X F x i j) p
      = (∑ k, m k * deriv (X k) (p 0) i * deriv (X k) (p 0) j
          * partialDeriv j A.weight (space p - X k (p 0)))
        - partialDeriv j.succ (fun x => interactionStress A.weight X F x i j) p := by
    intro j
    rw [partialDeriv_sub ((hQ1 j).differentiable one_ne_zero p)
      ((hI j).differentiable one_ne_zero p)]
    congr 1
    exact partialDeriv_succ_sum (c := fun k t => m k * deriv (X k) t i * deriv (X k) t j) hw hX1
      (hcoef j) j p
  have hint := tensorDivergence_interactionStress hw hX1 h.contDiff_force h.third_law p i
  unfold tensorDivergence at hint
  have hcarried : ∑ j : Fin 3, ∑ k, m k * deriv (X k) (p 0) i * deriv (X k) (p 0) j
        * partialDeriv j A.weight (space p - X k (p 0))
      = ∑ k, m k * deriv (X k) (p 0) i * ∑ j, deriv (X k) (p 0) j
        * partialDeriv j A.weight (space p - X k (p 0)) := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_assoc]
  have hnewton : ∀ k, m k * deriv (deriv (X k)) (p 0) i
      = (∑ l, F k l (p 0) i) + m k * b (event (p 0) (X k (p 0))) i := by
    intro k
    simpa [Finset.sum_apply] using congrFun (h.second_law k (p 0)) i
  simp only [spatialDiv, hj, h0, Finset.sum_sub_distrib, hcarried, hint, hnewton, add_mul,
    Finset.sum_add_distrib, forceDensity]
  ring

/-- **Cauchy's equation of motion** `ρ Dv/Dt = ∇·σ + f` for the averaged fields. -/
theorem solvesMomentum (h : IsParticleMotion m X F b) :
    SolvesMomentum (density A.weight m X) (velocityField A.weight m X)
      (stress A.weight m X F) (meanBodyForce A.weight m X b) := by
  have hw := contDiff_weight A
  have hX1 : ∀ k, ContDiff ℝ 1 (X k) := fun k => (h.contDiff_position k).of_le one_le_two
  exact (isMomentumBalanced_iff (contDiff_density hw hX1)
    (contDiff_velocityField hw A.pos h.mass_pos h.contDiff_position) (contDiff_stress h)
    (continuous_meanBodyForce h.mass_pos hX1 h.continuous_bodyForce)
    (isMassConserved h.mass_pos h.contDiff_position)).1 (isMomentumBalanced h)

/-! ### Angular momentum -/

/-- For central forces the stress is symmetric. -/
theorem isSymm_stress (hc : IsCentral X F) (p : Event) : (stress w m X F p).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  simp only [stress, Matrix.add_apply, kineticStress, interactionStress, Matrix.of_apply]
  congr 1
  · congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · congr 1
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    obtain ⟨c, hc⟩ := hc k l (p 0)
    simp only [hc, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring

/-- **Balance of angular momentum** for the averaged fields, for central forces. -/
theorem isAngularMomentumBalanced (h : IsParticleMotion m X F b) (hc : IsCentral X F) :
    IsAngularMomentumBalanced (density A.weight m X) (velocityField A.weight m X)
      (stress A.weight m X F) (meanBodyForce A.weight m X b) := by
  have hw := contDiff_weight A
  have hX1 : ∀ k, ContDiff ℝ 1 (X k) := fun k => (h.contDiff_position k).of_le one_le_two
  exact (isAngularMomentumBalanced_iff_isSymm (contDiff_density hw hX1)
    (contDiff_velocityField hw A.pos h.mass_pos h.contDiff_position) (contDiff_stress h)
    (continuous_meanBodyForce h.mass_pos hX1 h.continuous_bodyForce)
    (isMomentumBalanced h)).2 (isSymm_stress hc)

/-! ### Total mass -/

/-- The integral of the density over space is the total mass. -/
theorem integral_density (t : ℝ) :
    ∫ x, density A.weight m X (event t x) = ∑ k, m k := by
  simp only [density, kernel, space_event, event_zero]
  rw [integral_finsetSum _ fun k _ => (A.integrable.comp_sub_right (X k t)).const_mul (m k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, integral_sub_right_eq_self A.weight (X k t), A.integral_eq_one, mul_one]

end PhysicsMath.ContinuumMechanics.FromParticles
