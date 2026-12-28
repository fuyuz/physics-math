module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.ContinuumMechanics.FromParticles.BalanceLaws
public import PhysicsMath.ContinuumMechanics.Thermodynamics.Balance

/-!
# Balance of energy from Newton's laws

For particles with pair potentials the averaged energy satisfies the first law in the form of
`ContinuumMechanics/Thermodynamics/`, exactly. The potential energy of a pair is assigned half to
each of the two particles; another assignment would give another internal energy and heat flux.

## Physical assumptions
- Newton's laws (`IsParticleMotion`) and pair potentials (`IsPairPotential`).

## Main definitions
- `energyDensity`, `internalEnergy`, `heatFlux`, `heatSupply`

## Main results
- `isEnergyBalanced`: the balance of energy
- `energyEquation`: `ρ De/Dt = ∑ σ_ij ∂_j v_i - ∂_j q_j + ρ r`
- `density_mul_internalEnergy`, `heatFlux_eq`: the internal energy and the heat flux in terms of the
  velocities relative to the mean velocity

The heat supply `r` is the power of the fluctuations of the body force. It vanishes for a body force
that is the same for all particles, such as uniform gravity (`heatSupply_eq_zero`).

## What this does **not** show
The second law, a temperature, or Fourier's law: how `q` depends on the averaged fields is not
determined.

## References
- J. H. Irving, J. G. Kirkwood, J. Chem. Phys. **18** (1950) 817
- R. J. Hardy, J. Chem. Phys. **76** (1982) 622
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
  PhysicsMath.ContinuumMechanics.Thermodynamics
open scoped ContDiff

namespace PhysicsMath.ContinuumMechanics.FromParticles

variable {ι : Type*} [Fintype ι] (w : (Fin 3 → ℝ) → ℝ) (m : ι → ℝ) (X : ι → ℝ → Fin 3 → ℝ)
  (F : ι → ι → ℝ → Fin 3 → ℝ) (V : ι → ι → (Fin 3 → ℝ) → ℝ) (b : VectorField)

/-- The potential energy `½ ∑_l V_kl (x_k - x_l)` assigned to the particle `k`. -/
noncomputable def particlePotential (k : ι) (t : ℝ) : ℝ :=
  1 / 2 * ∑ l, V k l (X k t - X l t)

/-- The energy of the particle `k`, kinetic and potential. -/
noncomputable def particleEnergy (k : ι) (t : ℝ) : ℝ :=
  m k / 2 * (∑ i, deriv (X k) t i ^ 2) + particlePotential X V k t

/-- The energy per volume, `∑ ε_k w(x - x_k)`. -/
noncomputable def energyDensity : ScalarField :=
  fun p => ∑ k, particleEnergy m X V k (p 0) * kernel w X k p

/-- The internal energy per mass: energy per mass minus the kinetic energy `½|v|²` of the mean
motion. -/
noncomputable def internalEnergy : ScalarField :=
  fun p => energyDensity w m X V p / density w m X p
    - 1 / 2 * ∑ i, velocityField w m X p i ^ 2

/-- The work per time `F_kl · (v_k + v_l)/2` that is passed from the particle `l` to `k`. -/
noncomputable def pairPower (k l : ι) (t : ℝ) : ℝ :=
  ∑ i, F k l t i * ((deriv (X k) t i + deriv (X l) t i) / 2)

/-- The flux of energy: carried by the particles, and passed on by the forces between them. -/
noncomputable def energyFlux : VectorField :=
  fun p j => (∑ k, particleEnergy m X V k (p 0) * deriv (X k) (p 0) j * kernel w X k p)
    + 1 / 2 * ∑ k, ∑ l, pairPower X F k l (p 0) * (X k (p 0) j - X l (p 0) j)
      * bondWeight w X k l p

/-- The **heat flux**: the flux of energy without the transport `ρ (e + ½|v|²) v` and without the
work of the stress. -/
noncomputable def heatFlux : VectorField :=
  fun p j => energyFlux w m X F V p j - energyDensity w m X V p * velocityField w m X p j
    + ∑ i, velocityField w m X p i * stress w m X F p i j

/-- The **heat supply** per mass: the power of the body force on the motion relative to the mean
velocity. -/
noncomputable def heatSupply : ScalarField :=
  fun p => (∑ k, (m k * ∑ i, (deriv (X k) (p 0) i - velocityField w m X p i)
      * (b (event (p 0) (X k (p 0))) i - meanBodyForce w m X b p i)) * kernel w X k p)
    / density w m X p

variable {w m X F V b}

/-- The relative momenta add up to zero. -/
theorem sum_relative_momentum (hw : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k) (p : Event) (i : Fin 3) :
    ∑ k, m k * (deriv (X k) (p 0) i - velocityField w m X p i) * kernel w X k p = 0 := by
  have h := density_mul_velocity (X := X) hw hm p i
  have e : ∑ k, m k * (deriv (X k) (p 0) i - velocityField w m X p i) * kernel w X k p
      = momentumDensity w m X p i - density w m X p * velocityField w m X p i := by
    simp only [momentumDensity, density, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e, h, sub_self]

/-- `ρ e = ∑ (½ m_k |v_k - v|² + U_k) w`: the internal energy is the kinetic energy of the motion
relative to the mean velocity, plus the potential energy. -/
theorem density_mul_internalEnergy (hw : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k) (p : Event) :
    density w m X p * internalEnergy w m X V p
      = ∑ k, (m k / 2 * (∑ i, (deriv (X k) (p 0) i - velocityField w m X p i) ^ 2)
        + particlePotential X V k (p 0)) * kernel w X k p := by
  have hE : density w m X p * (energyDensity w m X V p / density w m X p)
      = energyDensity w m X V p := density_mul_div hw hm _ p
  have h0 := fun i => sum_relative_momentum (X := X) hw hm p i
  have h1 := fun i => density_mul_velocity (X := X) hw hm p i
  have hsplit : ∑ k, (m k / 2 * (∑ i, (deriv (X k) (p 0) i - velocityField w m X p i) ^ 2)
        + particlePotential X V k (p 0)) * kernel w X k p
      = energyDensity w m X V p
        - (∑ i, velocityField w m X p i * momentumDensity w m X p i)
        + density w m X p * (1 / 2 * ∑ i, velocityField w m X p i ^ 2) := by
    simp only [energyDensity, particleEnergy, momentumDensity, density, Fin.sum_univ_three,
      Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, internalEnergy, mul_sub, hE]
  simp only [← h1, Fin.sum_univ_three]
  ring

/-- The **heat flux** of Irving and Kirkwood: the energy of the relative motion and the potential
energy carried with the relative velocity, plus the work of the forces on the relative motion. -/
theorem heatFlux_eq (hw : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k) (p : Event) (j : Fin 3) :
    heatFlux w m X F V p j
      = (∑ k, (m k / 2 * (∑ i, (deriv (X k) (p 0) i - velocityField w m X p i) ^ 2)
          + particlePotential X V k (p 0))
          * (deriv (X k) (p 0) j - velocityField w m X p j) * kernel w X k p)
        + 1 / 2 * ∑ k, ∑ l, (∑ i, F k l (p 0) i
            * ((deriv (X k) (p 0) i + deriv (X l) (p 0) i) / 2 - velocityField w m X p i))
          * (X k (p 0) j - X l (p 0) j) * bondWeight w X k l p := by
  have h0 := sum_relative_momentum (X := X) hw hm p j
  -- the parts that are carried by the particles
  have hcarried : (∑ k, (m k / 2 * (∑ i, (deriv (X k) (p 0) i - velocityField w m X p i) ^ 2)
          + particlePotential X V k (p 0))
          * (deriv (X k) (p 0) j - velocityField w m X p j) * kernel w X k p)
      = (∑ k, particleEnergy m X V k (p 0) * deriv (X k) (p 0) j * kernel w X k p)
        - energyDensity w m X V p * velocityField w m X p j
        - (∑ i, velocityField w m X p i * ∑ k, m k
            * (deriv (X k) (p 0) i - velocityField w m X p i)
            * (deriv (X k) (p 0) j - velocityField w m X p j) * kernel w X k p)
        - (1 / 2 * ∑ i, velocityField w m X p i ^ 2)
          * ∑ k, m k * (deriv (X k) (p 0) j - velocityField w m X p j) * kernel w X k p := by
    simp only [energyDensity, particleEnergy, Fin.sum_univ_three, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- the parts that come from the forces
  have hforce : (∑ k, ∑ l, (∑ i, F k l (p 0) i
          * ((deriv (X k) (p 0) i + deriv (X l) (p 0) i) / 2 - velocityField w m X p i))
          * (X k (p 0) j - X l (p 0) j) * bondWeight w X k l p)
      = (∑ k, ∑ l, pairPower X F k l (p 0) * (X k (p 0) j - X l (p 0) j)
          * bondWeight w X k l p)
        - ∑ i, velocityField w m X p i * ∑ k, ∑ l, F k l (p 0) i
          * (X k (p 0) j - X l (p 0) j) * bondWeight w X k l p := by
    simp only [pairPower, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hstress : ∑ i, velocityField w m X p i * stress w m X F p i j
      = -(∑ i, velocityField w m X p i * ∑ k, m k
            * (deriv (X k) (p 0) i - velocityField w m X p i)
            * (deriv (X k) (p 0) j - velocityField w m X p j) * kernel w X k p)
        - 1 / 2 * ∑ i, velocityField w m X p i * ∑ k, ∑ l, F k l (p 0) i
          * (X k (p 0) j - X l (p 0) j) * bondWeight w X k l p := by
    simp only [stress, Matrix.add_apply, kineticStress, interactionStress, Matrix.of_apply,
      Fin.sum_univ_three]
    ring
  rw [heatFlux, energyFlux, hcarried, hforce, hstress, h0]
  ring

/-- A body force that is the same for all particles supplies no heat. -/
theorem heatSupply_eq_zero (hw : ∀ r, 0 < w r) (hm : ∀ k, 0 < m k) {g : ℝ → Fin 3 → ℝ}
    (hb : ∀ x, b x = g (x 0)) (p : Event) : heatSupply w m X b p = 0 := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [heatSupply]
  have hmean : ∀ i, meanBodyForce w m X b p i = g (p 0) i := by
    intro i
    have hf : forceDensity w m X b p i = density w m X p * g (p 0) i := by
      simp only [forceDensity, hb, event_zero, density, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [meanBodyForce, hf, mul_div_cancel_left₀ _ (density_pos hw hm p).ne']
  simp [heatSupply, hb, hmean]

/-! ### Smoothness -/

omit [Fintype ι] in
theorem contDiff_relativePosition (hX : ∀ k, ContDiff ℝ 2 (X k)) (k l : ι) :
    ContDiff ℝ 2 fun t => X k t - X l t :=
  (hX k).sub (hX l)

theorem contDiff_particleEnergy (hX : ∀ k, ContDiff ℝ 2 (X k))
    (hV : ∀ k l, ContDiff ℝ 2 (V k l)) (k : ι) : ContDiff ℝ 1 (particleEnergy m X V k) := by
  refine (contDiff_const.mul (ContDiff.sum fun i _ =>
    (contDiff_deriv_position hX k i).pow 2)).add (contDiff_const.mul
    (ContDiff.sum fun l _ => ?_))
  exact ((hV k l).comp (contDiff_relativePosition hX k l)).of_le one_le_two

/-- The rate of change of the energy of one particle: the work passed on from the others and the
work of the body force. -/
theorem deriv_particleEnergy (h : IsParticleMotion m X F b) (hV : IsPairPotential X F V) (k : ι)
    (t : ℝ) :
    deriv (particleEnergy m X V k) t
      = (∑ l, pairPower X F k l t)
        + m k * ∑ i, deriv (X k) t i * b (event t (X k t)) i := by
  have hX := h.contDiff_position
  have hkin : HasDerivAt (fun s => ∑ i, deriv (X k) s i ^ 2)
      (∑ i, 2 * deriv (X k) t i * deriv (deriv (X k)) t i) t := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have hd := ((contDiff_deriv_position hX k i).differentiable one_ne_zero t).hasDerivAt
    rw [deriv_deriv_apply hX] at hd
    have := hd.fun_pow 2
    simpa using this
  have hpot : ∀ l, HasDerivAt (fun s => V k l (X k s - X l s))
      (-∑ i, F k l t i * (deriv (X k) t i - deriv (X l) t i)) t := by
    intro l
    have h1 := ((hV.contDiff k l).differentiable two_ne_zero (X k t - X l t)).hasFDerivAt
    have h2 : HasDerivAt (fun s => X k s - X l s) (deriv (X k) t - deriv (X l) t) t :=
      (((hX k).differentiable two_ne_zero t).hasDerivAt).sub
        (((hX l).differentiable two_ne_zero t).hasDerivAt)
    have h3 := h1.comp_hasDerivAt t h2
    have e : fderiv ℝ (V k l) (X k t - X l t) (deriv (X k) t - deriv (X l) t)
        = -∑ i, F k l t i * (deriv (X k) t i - deriv (X l) t i) := by
      simp only [fderiv_apply_eq_sum, smul_eq_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hV.force_eq, Pi.sub_apply]
      ring
    rw [e] at h3
    exact h3
  have htot : HasDerivAt (particleEnergy m X V k)
      (m k / 2 * (∑ i, 2 * deriv (X k) t i * deriv (deriv (X k)) t i)
        + 1 / 2 * ∑ l, -∑ i, F k l t i * (deriv (X k) t i - deriv (X l) t i)) t :=
    (hkin.const_mul (m k / 2)).add ((HasDerivAt.fun_sum fun l _ => hpot l).const_mul (1 / 2))
  have hnewton : ∀ i, m k * deriv (deriv (X k)) t i
      = (∑ l, F k l t i) + m k * b (event t (X k t)) i := by
    intro i
    simpa [Finset.sum_apply] using congrFun (h.second_law k t) i
  have hmass : m k / 2 * (∑ i, 2 * deriv (X k) t i * deriv (deriv (X k)) t i)
      = ∑ i, deriv (X k) t i * ((∑ l, F k l t i) + m k * b (event t (X k t)) i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hnewton]
    ring
  rw [htot.deriv, hmass]
  simp only [pairPower, Fin.sum_univ_three, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [add_right_comm]
  congr 1
  · simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  · ring

omit [Fintype ι] in
theorem contDiff_pairPower (hX : ∀ k, ContDiff ℝ 2 (X k)) (hF : ∀ k l, ContDiff ℝ 1 (F k l))
    (k l : ι) : ContDiff ℝ 1 (pairPower X F k l) :=
  ContDiff.sum fun i _ => (contDiff_pi.1 (hF k l) i).mul
    (((contDiff_deriv_position hX k i).add (contDiff_deriv_position hX l i)).div_const 2)

/-- The divergence of the flux of energy passed on by the forces is minus the work that the
particles receive, each at its own place. -/
theorem divergence_pairFlux (hw : ContDiff ℝ 1 w) (hX : ∀ k, ContDiff ℝ 2 (X k))
    (hF : ∀ k l, ContDiff ℝ 1 (F k l)) (h3 : ∀ k l t, F k l t = -F l k t) (p : Event) :
    spatialDiv (fun q j => 1 / 2 * ∑ k, ∑ l, pairPower X F k l (q 0)
        * (X k (q 0) j - X l (q 0) j) * bondWeight w X k l q) p
      = -∑ k, (∑ l, pairPower X F k l (p 0)) * kernel w X k p := by
  have hX1 : ∀ k, ContDiff ℝ 1 (X k) := fun k => (hX k).of_le one_le_two
  have hB : ∀ k l : ι, DifferentiableAt ℝ (bondWeight w X k l) p := fun k l =>
    (contDiff_bondWeight hw hX1 k l).differentiable one_ne_zero p
  set c : ι → ι → Fin 3 → ℝ → ℝ := fun k l j t => pairPower X F k l t * (X k t j - X l t j)
    with hc
  have hcd : ∀ k l j, ContDiff ℝ 1 fun q : Event => c k l j (q 0) := fun k l j =>
    ((contDiff_pairPower hX hF k l).comp contDiff_time).mul
      ((contDiff_pi.1 (contDiff_position_time hX1 k) j).sub
        (contDiff_pi.1 (contDiff_position_time hX1 l) j))
  have hj : ∀ j : Fin 3, partialDeriv j.succ
        (fun q : Event => 1 / 2 * ∑ k, ∑ l, c k l j (q 0) * bondWeight w X k l q) p
      = 1 / 2 * ∑ k, ∑ l, c k l j (p 0)
          * partialDeriv j (segmentAverage w (X k (p 0)) (X l (p 0))) (space p) := by
    intro j
    have hterm : ∀ k l : ι, DifferentiableAt ℝ
        (fun q : Event => c k l j (q 0) * bondWeight w X k l q) p := fun k l =>
      ((hcd k l j).differentiable one_ne_zero p).mul (hB k l)
    have hsum : ∀ k : ι, DifferentiableAt ℝ
        (fun q : Event => ∑ l, c k l j (q 0) * bondWeight w X k l q) p := fun k =>
      DifferentiableAt.fun_sum fun l _ => hterm k l
    rw [partialDeriv_const_mul _ (DifferentiableAt.fun_sum fun k _ => hsum k),
      partialDeriv_sum fun k _ => hsum k]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [partialDeriv_sum fun l _ => hterm k l]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h0 : partialDeriv j.succ (fun q : Event => c k l j (q 0)) p = 0 := by
      rw [partialDeriv_succ_eq_slice ((hcd k l j).differentiable one_ne_zero p)]
      exact partialDeriv_const j (c k l j (p 0)) (space p)
    rw [partialDeriv_mul ((hcd k l j).differentiable one_ne_zero p) (hB k l), h0,
      partialDeriv_succ_eq_slice (hB k l), zero_mul, zero_add]
    rfl
  have hbond : ∀ k l : ι, ∑ j, c k l j (p 0)
        * partialDeriv j (segmentAverage w (X k (p 0)) (X l (p 0))) (space p)
      = pairPower X F k l (p 0) * (kernel w X l p - kernel w X k p) := by
    intro k l
    have h := sum_mul_partialDeriv_segmentAverage hw (X k (p 0)) (X l (p 0)) (space p)
    simp only [kernel, ← h, Finset.mul_sum, hc, mul_assoc, Pi.sub_apply]
  have hanti : ∀ k l, pairPower X F k l (p 0) = -pairPower X F l k (p 0) := by
    intro k l
    rw [pairPower, pairPower, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h3 k l, Pi.neg_apply]
    ring
  have hswap : ∑ k, ∑ l, pairPower X F k l (p 0) * kernel w X l p
      = -∑ k, ∑ l, pairPower X F k l (p 0) * kernel w X k p := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [hanti l k, neg_mul]
  have hfun : ∀ j : Fin 3, (fun q : Event => 1 / 2 * ∑ k, ∑ l, pairPower X F k l (q 0)
        * (X k (q 0) j - X l (q 0) j) * bondWeight w X k l q)
      = fun q => 1 / 2 * ∑ k, ∑ l, c k l j (q 0) * bondWeight w X k l q := fun _ => rfl
  simp only [spatialDiv, hfun, hj, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ k : ι, ∑ j : Fin 3, ∑ l, c k l j (p 0)
        * partialDeriv j (segmentAverage w (X k (p 0)) (X l (p 0))) (space p)
      = ∑ l, pairPower X F k l (p 0) * (kernel w X l p - kernel w X k p) := by
    intro k
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => hbond k l
  simp only [this, mul_sub, Finset.sum_sub_distrib, hswap, Finset.sum_mul]
  ring

/-! ### The balance of energy -/

variable {A : Averaging}

theorem contDiff_energyDensity (h : IsParticleMotion m X F b) (hV : IsPairPotential X F V) :
    ContDiff ℝ 1 (energyDensity A.weight m X V) :=
  contDiff_sum_kernel (contDiff_weight A) (fun k => (h.contDiff_position k).of_le one_le_two)
    fun k => contDiff_particleEnergy h.contDiff_position hV.contDiff k

theorem contDiff_energyFlux (h : IsParticleMotion m X F b) (hV : IsPairPotential X F V)
    (j : Fin 3) : ContDiff ℝ 1 fun p => energyFlux A.weight m X F V p j := by
  have hw := contDiff_weight A
  have hX := h.contDiff_position
  have hX1 : ∀ k, ContDiff ℝ 1 (X k) := fun k => (hX k).of_le one_le_two
  refine (contDiff_sum_kernel
    (c := fun k t => particleEnergy m X V k t * deriv (X k) t j) hw hX1 fun k =>
    (contDiff_particleEnergy hX hV.contDiff k).mul (contDiff_deriv_position hX k j)).add
    (contDiff_const.mul (ContDiff.sum fun k _ => ContDiff.sum fun l _ => ?_))
  refine (((contDiff_pairPower hX h.contDiff_force k l).comp contDiff_time).mul ?_).mul
    (contDiff_bondWeight hw hX1 k l)
  exact (contDiff_pi.1 (contDiff_position_time hX1 k) j).sub
    (contDiff_pi.1 (contDiff_position_time hX1 l) j)

/-- The energy density is balanced by the energy flux and the power of the body force. -/
theorem isBalanced_energy (h : IsParticleMotion m X F b) (hV : IsPairPotential X F V) :
    IsBalanced (energyDensity A.weight m X V) (energyFlux A.weight m X F V)
      (fun p => ∑ k, (m k * ∑ i, deriv (X k) (p 0) i * b (event (p 0) (X k (p 0))) i)
        * kernel A.weight X k p) := by
  have hw := contDiff_weight A
  have hX := h.contDiff_position
  have hX1 : ∀ k, ContDiff ℝ 1 (X k) := fun k => (hX k).of_le one_le_two
  have hE := contDiff_particleEnergy (m := m) hX hV.contDiff
  have hsource : Continuous fun p : Event =>
      ∑ k, (m k * ∑ i, deriv (X k) (p 0) i * b (event (p 0) (X k (p 0))) i)
        * kernel A.weight X k p := by
    refine continuous_finsetSum _ fun k _ => ?_
    have ht : Continuous fun p : Event => p 0 := continuous_apply 0
    have hk : Continuous fun p : Event => event (p 0) (X k (p 0)) :=
      continuous_pi fun μ => Fin.cases (motive := fun μ => Continuous fun p : Event =>
        event (p 0) (X k (p 0)) μ) ht
        (fun j => (continuous_apply j).comp ((hX k).continuous.comp ht)) μ
    refine (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)).mul
      (contDiff_kernel hw hX1 k).continuous
    exact ((contDiff_deriv_position hX k i).continuous.comp ht).mul
      ((continuous_apply i).comp (h.continuous_bodyForce.comp hk))
  rw [isBalanced_iff (contDiff_energyDensity h hV)
    (contDiff_pi.2 fun j => contDiff_energyFlux h hV j) hsource]
  intro p
  have h0 : partialDeriv 0 (energyDensity A.weight m X V) p
      = ∑ k, (deriv (particleEnergy m X V k) (p 0) * kernel A.weight X k p
        - particleEnergy m X V k (p 0) * ∑ j, deriv (X k) (p 0) j
          * partialDeriv j A.weight (space p - X k (p 0))) :=
    partialDeriv_zero_sum (c := particleEnergy m X V) hw hX1 hE p
  have hcoef : ∀ j : Fin 3, ∀ k,
      ContDiff ℝ 1 fun t => particleEnergy m X V k t * deriv (X k) t j :=
    fun j k => (hE k).mul (contDiff_deriv_position hX k j)
  have hC : ∀ j : Fin 3, ContDiff ℝ 1 fun q : Event =>
      ∑ k, particleEnergy m X V k (q 0) * deriv (X k) (q 0) j * kernel A.weight X k q := fun j =>
    contDiff_sum_kernel (c := fun k t => particleEnergy m X V k t * deriv (X k) t j) hw hX1
      (hcoef j)
  have hP : ∀ j : Fin 3, ContDiff ℝ 1 fun q : Event =>
      1 / 2 * ∑ k, ∑ l, pairPower X F k l (q 0) * (X k (q 0) j - X l (q 0) j)
        * bondWeight A.weight X k l q := by
    intro j
    refine contDiff_const.mul (ContDiff.sum fun k _ => ContDiff.sum fun l _ => ?_)
    refine (((contDiff_pairPower hX h.contDiff_force k l).comp contDiff_time).mul ?_).mul
      (contDiff_bondWeight hw hX1 k l)
    exact (contDiff_pi.1 (contDiff_position_time hX1 k) j).sub
      (contDiff_pi.1 (contDiff_position_time hX1 l) j)
  have hflux : spatialDiv (energyFlux A.weight m X F V) p
      = (∑ k, particleEnergy m X V k (p 0) * ∑ j, deriv (X k) (p 0) j
          * partialDeriv j A.weight (space p - X k (p 0)))
        - ∑ k, (∑ l, pairPower X F k l (p 0)) * kernel A.weight X k p := by
    have hsplit : spatialDiv (energyFlux A.weight m X F V) p
        = (∑ j : Fin 3, partialDeriv j.succ (fun q : Event => ∑ k, particleEnergy m X V k (q 0)
              * deriv (X k) (q 0) j * kernel A.weight X k q) p)
          + spatialDiv (fun q j => 1 / 2 * ∑ k, ∑ l, pairPower X F k l (q 0)
              * (X k (q 0) j - X l (q 0) j) * bondWeight A.weight X k l q) p := by
      rw [spatialDiv, spatialDiv, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => partialDeriv_add
        ((hC j).differentiable one_ne_zero p) ((hP j).differentiable one_ne_zero p)
    have hcar : ∀ j : Fin 3, partialDeriv j.succ (fun q : Event => ∑ k,
          particleEnergy m X V k (q 0) * deriv (X k) (q 0) j * kernel A.weight X k q) p
        = ∑ k, particleEnergy m X V k (p 0) * deriv (X k) (p 0) j
            * partialDeriv j A.weight (space p - X k (p 0)) := fun j =>
      partialDeriv_succ_sum (c := fun k t => particleEnergy m X V k t * deriv (X k) t j) hw hX1
        (hcoef j) j p
    rw [hsplit, divergence_pairFlux hw hX h.contDiff_force h.third_law, ← sub_eq_add_neg]
    simp only [hcar]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum, mul_assoc]
  rw [h0, hflux]
  simp only [deriv_particleEnergy h hV, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- **Balance of energy** (first law) for the averaged fields. -/
theorem isEnergyBalanced (h : IsParticleMotion m X F b) (hV : IsPairPotential X F V) :
    IsEnergyBalanced (density A.weight m X) (internalEnergy A.weight m X V)
      (velocityField A.weight m X) (stress A.weight m X F) (heatFlux A.weight m X F V)
      (meanBodyForce A.weight m X b) (heatSupply A.weight m X b) := by
  have hm := h.mass_pos
  have hE : (fun x => density A.weight m X x * (internalEnergy A.weight m X V x
        + 1 / 2 * ∑ i, velocityField A.weight m X x i ^ 2))
      = energyDensity A.weight m X V := by
    funext x
    rw [internalEnergy, sub_add_cancel]
    exact density_mul_div A.pos hm _ x
  have hQ : (fun x j => density A.weight m X x * (internalEnergy A.weight m X V x
        + 1 / 2 * ∑ i, velocityField A.weight m X x i ^ 2) * velocityField A.weight m X x j
        - (∑ i, velocityField A.weight m X x i * stress A.weight m X F x i j)
        + heatFlux A.weight m X F V x j)
      = energyFlux A.weight m X F V := by
    funext x j
    rw [congrFun hE x, heatFlux]
    ring
  have hS : (fun x => density A.weight m X x
        * (∑ i, meanBodyForce A.weight m X b x i * velocityField A.weight m X x i)
        + density A.weight m X x * heatSupply A.weight m X b x)
      = fun p => ∑ k, (m k * ∑ i, deriv (X k) (p 0) i * b (event (p 0) (X k (p 0))) i)
        * kernel A.weight X k p := by
    funext p
    have hr : density A.weight m X p * heatSupply A.weight m X b p
        = ∑ k, (m k * ∑ i, (deriv (X k) (p 0) i - velocityField A.weight m X p i)
          * (b (event (p 0) (X k (p 0))) i - meanBodyForce A.weight m X b p i))
          * kernel A.weight X k p := density_mul_div A.pos hm _ p
    have hf : density A.weight m X p
          * (∑ i, meanBodyForce A.weight m X b p i * velocityField A.weight m X p i)
        = ∑ i, velocityField A.weight m X p i * forceDensity A.weight m X b p i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← density_mul_meanBodyForce A.pos hm p i]
      ring
    have h0 := fun i => sum_relative_momentum (X := X) A.pos hm p i
    have hsplit : ∑ k, (m k * ∑ i, (deriv (X k) (p 0) i - velocityField A.weight m X p i)
          * (b (event (p 0) (X k (p 0))) i - meanBodyForce A.weight m X b p i))
          * kernel A.weight X k p
        = (∑ k, (m k * ∑ i, deriv (X k) (p 0) i * b (event (p 0) (X k (p 0))) i)
              * kernel A.weight X k p)
          - (∑ i, velocityField A.weight m X p i * forceDensity A.weight m X b p i)
          - ∑ i, meanBodyForce A.weight m X b p i * ∑ k, m k
            * (deriv (X k) (p 0) i - velocityField A.weight m X p i) * kernel A.weight X k p := by
      simp only [forceDensity, Fin.sum_univ_three, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hf, hr, hsplit]
    simp only [h0, mul_zero, Finset.sum_const_zero, sub_zero]
    ring
  rw [IsEnergyBalanced, hE, hQ, hS]
  exact isBalanced_energy h hV

/-- The first law as a differential equation: `ρ De/Dt = ∑ σ_ij ∂_j v_i - ∂_j q_j + ρ r`. -/
theorem energyEquation (h : IsParticleMotion m X F b) (hV : IsPairPotential X F V)
    (x : Event) :
    density A.weight m X x * materialDeriv (velocityField A.weight m X)
        (internalEnergy A.weight m X V) x
      = stressPower (stress A.weight m X F) (velocityField A.weight m X) x
        - spatialDiv (heatFlux A.weight m X F V) x
        + density A.weight m X x * heatSupply A.weight m X b x := by
  have hw := contDiff_weight A
  have hm := h.mass_pos
  have hX := h.contDiff_position
  have hX1 : ∀ k, ContDiff ℝ 1 (X k) := fun k => (hX k).of_le one_le_two
  have hρ := contDiff_density (m := m) hw hX1
  have hv := contDiff_velocityField hw A.pos hm hX
  have hvi : ∀ i, ContDiff ℝ 1 fun p => velocityField A.weight m X p i := contDiff_pi.1 hv
  have hσ := contDiff_stress (A := A) h
  have hed := contDiff_energyDensity (A := A) h hV
  have hb := continuous_meanBodyForce (A := A) (m := m) hm hX1 h.continuous_bodyForce
  have he : ContDiff ℝ 1 (internalEnergy A.weight m X V) := by
    refine ContDiff.sub ?_ (contDiff_const.mul (ContDiff.sum fun i _ => (hvi i).pow 2))
    rcases isEmpty_or_nonempty ι with hi | hi
    · have : (fun p => energyDensity A.weight m X V p / density A.weight m X p) = fun _ => 0 := by
        funext p
        simp [energyDensity]
      rw [this]
      exact contDiff_const
    · exact hed.div hρ fun p => (density_pos A.pos hm p).ne'
  have hq : ContDiff ℝ 1 (heatFlux A.weight m X F V) :=
    contDiff_pi.2 fun j => ((contDiff_energyFlux h hV j).sub (hed.mul (hvi j))).add
      (ContDiff.sum fun i _ => (hvi i).mul (hσ i j))
  have hr : Continuous (heatSupply A.weight m X b) := by
    rcases isEmpty_or_nonempty ι with hi | hi
    · have : heatSupply A.weight m X b = fun _ => 0 := by
        funext p
        simp [heatSupply]
      rw [this]
      exact continuous_const
    refine Continuous.div (continuous_finsetSum _ fun k _ => ?_) hρ.continuous
      fun p => (density_pos A.pos hm p).ne'
    have ht : Continuous fun p : Event => p 0 := continuous_apply 0
    have hk : Continuous fun p : Event => event (p 0) (X k (p 0)) :=
      continuous_pi fun μ => Fin.cases (motive := fun μ => Continuous fun p : Event =>
        event (p 0) (X k (p 0)) μ) ht
        (fun j => (continuous_apply j).comp ((hX k).continuous.comp ht)) μ
    refine (continuous_const.mul (continuous_finsetSum _ fun i _ => ?_)).mul
      (contDiff_kernel hw hX1 k).continuous
    exact (((contDiff_deriv_position hX k i).continuous.comp ht).sub (hvi i).continuous).mul
      (((continuous_apply i).comp (h.continuous_bodyForce.comp hk)).sub
        ((continuous_apply i).comp hb))
  exact (isEnergyBalanced_iff hρ he hv hσ hq hb hr (isMassConserved hm hX)
    (isMomentumBalanced h)).1 (isEnergyBalanced h hV) x

end PhysicsMath.ContinuumMechanics.FromParticles
