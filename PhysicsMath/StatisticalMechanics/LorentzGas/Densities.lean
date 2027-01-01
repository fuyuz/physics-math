module

public import PhysicsMath.StatisticalMechanics.LorentzGas.BackwardEquation
public import PhysicsMath.StatisticalMechanics.LorentzGas.Convergence

/-!
# The linear Boltzmann equation

Let the initial position and velocity of the particle have the density `f₀`. For spheres of a
given configuration the density at the time `t` is `f₀(T⁻ᵗ(x, v))`: the value of `f₀` at the state
that moves to `(x, v)` in the time `t`. The motion is reversible, so this state is found by running
the particle from `(x, -v)` for the time `t` and turning its velocity around.

Averaged over the positions of the spheres, the density converges in the Boltzmann–Grad limit to
the solution of the **linear Boltzmann equation**

`∂_t f + v·∇_x f = λ ∫ (v·m)₊ (f(x, v - 2 (v·m) m) - f(x, v)) dm`.

## Physical assumptions
Those of `Postulates.lean` (`IsBilliardMotion`).

## Main results
- `IsRegular.exists_preimage`: `(X, -V)`, computed from the motion that starts at `(x, -v)`, moves
  to `(x, v)`
- `tendsto_obstacleAverage_density`: **the averaged density converges to `densitySolution`**
- `hasDerivAt_densitySolution`: `densitySolution` solves the linear Boltzmann equation
- `hasDerivAt_densitySolution_characteristic`: the same along the free flight, for continuous `f₀`

## References
- G. Gallavotti, *Divergences and the approach to equilibrium in the Lorentz and the wind-tree
  models*, Phys. Rev. **185** (1969) 308
- H. Spohn, *The Lorentz process converges to a random flight process*, Commun. Math. Phys. **60**
  (1978) 277
-/

@[expose] public section

open MeasureTheory Set Filter Real PhysicsMath.Mathematics
open scoped ENNReal Topology ContDiff

namespace PhysicsMath.StatisticalMechanics.LorentzGas

variable {lam ε t M : ℝ} {x y w v : Space3} {n : ℕ}

theorem radius_neg_space3 (v : Space3) : radius (-v) = radius v := by
  simp only [radius, radiusSq_eq_dotProduct_self, neg_dotProduct_neg]

/-! ## Reversibility -/

/-- A clear path of positive duration ends outside all spheres. -/
theorem IsClearPath.lt_radiusSq_end {C : Set Space3} {p : Collisions n} {T : ℝ}
    (h : IsClearPath ε C n p y w T) (hT : 0 < T) :
    ∀ c ∈ C, ε ^ 2 < radiusSq ((pathState n p y w T).1 - c) := by
  induction n generalizing y w T with
  | zero =>
    intro c hc
    simpa [pathState] using h T ⟨hT, le_rfl⟩ c hc
  | succ n ih =>
    simp only [pathState, ite_eq_right (not_lt.2 h.2.1.le)]
    exact ih h.2.2.2.2.2.2.2 (sub_pos.2 h.2.1)

/-- **The state `T⁻ᵗ(x, v)`.** Let `(X, V)` be the state at the time `t` of the particle that
starts at `x` with the velocity `-v`. Then the particle that starts at `X` with the velocity `-V`
is at `x` with the velocity `v` at the time `t`. -/
theorem IsRegular.exists_preimage (hε : 0 < ε) (ht : 0 ≤ t) {c : Configuration Space3}
    (h : IsRegular ε x (-v) t c) :
    ∃ x' v' : ℝ → Space3, IsBilliardMotion ε (range c.2) t x' v' ∧
      x' 0 = (regularState ε x (-v) t c).1 ∧ v' 0 = -(regularState ε x (-v) t c).2 ∧
      x' t = x ∧ v' t = v := by
  obtain ⟨n, p, e, h⟩ := h
  obtain ⟨hm, h0, -⟩ := h.motion hε ht
  have hclear := h.isClearPath hε
  set X := fun s => (pathState n p x (-v) s).1 with hX
  set V := fun s => (pathState n p x (-v) s).2 with hV
  have hx0 : X 0 = x := congrArg Prod.fst h0
  have hv0 : V 0 = -v := congrArg Prod.snd h0
  have hstart : ∀ d ∈ range c.2, radiusSq (X 0 - d) ≠ ε ^ 2 := by
    intro d hd
    rw [hx0]
    obtain ⟨i, rfl⟩ := hd
    refine ne_of_gt ?_
    by_cases hi : i ∈ range e
    · obtain ⟨j, rfl⟩ := hi
      rw [show c.2 (e j) = centres ε n p x (-v) j from congrFun h.centres_eq j]
      exact h.good.lt_radiusSq_sub_centres hε h.admissible j
    · have ha := h.others i hi
      cases n with
      | zero => simpa [AvoidsPath, SegmentClear] using ha 0 ⟨le_rfl, zero_le_one⟩
      | succ n => simpa using ha.1 0 ⟨le_rfl, zero_le_one⟩
  have hin : incomingVelocity X V t = V t := by
    rcases ht.eq_or_lt with h | h
    · subst h
      rw [incomingVelocity, dite_eq_right_of_eq_false (eq_false fun h => lt_irrefl 0 h.1)]
    · obtain ⟨u, hu⟩ := hm.free_before t ⟨h, le_rfl⟩
      rw [incomingVelocity_eq h hu]
      exact (hm.velocity_of_no_contact t ⟨h, le_rfl⟩ u hu fun d hd =>
        (hclear.lt_radiusSq_end h d hd).ne').symm
  refine ⟨_, _, hm.reverse hstart, ?_, ?_, ?_, ?_⟩
  · rw [regularState_eq hε h, sub_zero]
  · rw [regularState_eq hε h, sub_zero, hin]
  · rw [sub_self, hx0]
  · rw [sub_self, incomingVelocity, dite_eq_right_of_eq_false
      (eq_false fun h => lt_irrefl 0 h.1), hv0, neg_neg]

/-! ## The limit of the density -/

/-- The density at the time `t`, averaged over the positions of the spheres. -/
noncomputable def averagedDensity (lam ε : ℝ) (f₀ : Space3 × Space3 → ℝ) (t : ℝ)
    (x v : Space3) : ℝ :=
  ∫ c, f₀ ((regularState ε x (-v) t c).1, -(regularState ε x (-v) t c).2)
    ∂obstacleLaw lam ε x (radius v * t + ε)

/-- The initial values with the velocity turned around. -/
def flipVelocity (f₀ : Space3 × Space3 → ℝ) : Space3 × Space3 → ℝ :=
  fun z => f₀ (z.1, -z.2)

theorem continuous_flipVelocity {f₀ : Space3 × Space3 → ℝ} (hf : Continuous f₀) :
    Continuous (flipVelocity f₀) :=
  hf.comp (by fun_prop : Continuous fun z : Space3 × Space3 => (z.1, -z.2))

/-- The solution of the linear Boltzmann equation with the initial values `f₀`. -/
noncomputable def densitySolution (lam : ℝ) (f₀ : Space3 × Space3 → ℝ) (t : ℝ) (x v : Space3) :
    ℝ :=
  flightExpectation lam (flipVelocity f₀) t x (-v)

theorem densitySolution_zero {f₀ : Space3 × Space3 → ℝ} (hlam : 0 ≤ lam) (hf : Continuous f₀)
    (hfM : ∀ z, |f₀ z| ≤ M) (x v : Space3) : densitySolution lam f₀ 0 x v = f₀ (x, v) := by
  rw [densitySolution, (flightExpectation_isFlightSolution hlam (continuous_flipVelocity hf)
    (fun z => hfM _)).zero_time]
  simp [flipVelocity]

/-- **The averaged density converges to the solution of the linear Boltzmann equation.** -/
theorem tendsto_obstacleAverage_density {f₀ : Space3 × Space3 → ℝ} (hlam : 0 ≤ lam)
    (hv : v ≠ 0) (ht : 0 ≤ t) (hf : Continuous f₀) (hfM : ∀ z, |f₀ z| ≤ M) (x : Space3) :
    Tendsto (fun ε => averagedDensity lam ε f₀ t x v) (𝓝[>] 0)
      (𝓝 (densitySolution lam f₀ t x v)) := by
  have h := tendsto_integral_regularState (lam := lam) (y := x) (w := -v) (t := t) hlam
    (neg_ne_zero.2 hv) ht (R := fun ε => radius v * t + ε)
    (fun ε _ => by rw [radius_neg_space3]) (continuous_flipVelocity hf).measurable
    (M := M) (fun z => hfM _)
  rwa [integral_flightLaw hlam ht (continuous_flipVelocity hf) (M := M) (fun z => hfM _)] at h

/-! ## The equation -/

theorem reflect_neg (m v : Space3) : reflect m (-v) = -reflect m v := by
  simp only [reflect, neg_dotProduct, mul_neg, neg_smul, sub_neg_eq_add]
  abel

/-- The collision term of the flight with the velocity `-v` is the one of the density. -/
theorem collisionTerm'_neg (hlam : 0 ≤ lam) {g : Space3 → ℝ} (hg : Continuous g) (v : Space3) :
    collisionTerm' lam g (-v)
      = lam * ∫ m, max (v ⬝ᵥ m) 0 * (g (-reflect m v) - g (-v)) ∂sphereMeasure 3 := by
  rw [collisionTerm'_eq_integral hlam hg]
  simp only [neg_dotProduct, neg_neg, reflect_neg]

/-- **The linear Boltzmann equation**:
`∂_t f = -v·∇_x f + λ ∫ (v·m)₊ (f(x, v') - f(x, v)) dm`. -/
theorem hasDerivAt_densitySolution {f₀ : Space3 × Space3 → ℝ} (hlam : 0 ≤ lam) (ht : 0 < t)
    (hf : ContDiff ℝ 1 f₀) (hfM : ∀ z, |f₀ z| ≤ M) {M' : ℝ} (hfM' : ∀ z, ‖fderiv ℝ f₀ z‖ ≤ M')
    (x v : Space3) :
    HasDerivAt (fun s => densitySolution lam f₀ s x v)
      (-(fderiv ℝ (fun x => densitySolution lam f₀ t x v) x v)
        + lam * ∫ m, max (v ⬝ᵥ m) 0 * (densitySolution lam f₀ t x (reflect m v)
          - densitySolution lam f₀ t x v) ∂sphereMeasure 3) t := by
  -- the reflection of the velocity is a continuous linear map
  set L : Space3 × Space3 →L[ℝ] Space3 × Space3 :=
    (ContinuousLinearMap.fst ℝ Space3 Space3).prod (-ContinuousLinearMap.snd ℝ Space3 Space3)
    with hL
  have hflip : flipVelocity f₀ = f₀ ∘ L := rfl
  have hg : ContDiff ℝ 1 (flipVelocity f₀) := hflip ▸ hf.comp L.contDiff
  have hgM : ∀ z, |flipVelocity f₀ z| ≤ M := fun z => hfM _
  have hLn : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]
    exact le_of_eq (by simp [hL, Prod.norm_def])
  have hgM' : ∀ z, ‖fderiv ℝ (flipVelocity f₀) z‖ ≤ M' := by
    intro z
    rw [hflip, fderiv_comp z ((hf.differentiable one_ne_zero) _) L.differentiableAt, L.fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (hfM' _) hLn (norm_nonneg _)
      ((norm_nonneg _).trans (hfM' 0))).trans_eq (mul_one _)
  have h := hasDerivAt_flightExpectation hlam ht hg hgM hgM' x (-v)
  have hcont : Continuous fun u => flightExpectation lam (flipVelocity f₀) t x u :=
    (continuousOn_flightExpectation hlam hg.continuous hgM).comp_continuous
      (by fun_prop : Continuous fun u : Space3 => (t, x, u)) fun _ => ⟨ht.le, mem_univ _⟩
  rw [collisionTerm'_neg hlam hcont, map_neg] at h
  exact h

/-- The linear Boltzmann equation along the free flight, for continuous initial values:
`d/dt f(t, z + t v, v)` is the collision term. -/
theorem hasDerivAt_densitySolution_characteristic {f₀ : Space3 × Space3 → ℝ} (hlam : 0 ≤ lam)
    (ht : 0 < t) (hf : Continuous f₀) (hfM : ∀ z, |f₀ z| ≤ M) (z v : Space3) :
    HasDerivAt (fun s => densitySolution lam f₀ s (z + s • v) v)
      (lam * ∫ m, max (v ⬝ᵥ m) 0 * (densitySolution lam f₀ t (z + t • v) (reflect m v)
        - densitySolution lam f₀ t (z + t • v) v) ∂sphereMeasure 3) t := by
  have hg := continuous_flipVelocity hf
  have hgM : ∀ z, |flipVelocity f₀ z| ≤ M := fun z => hfM _
  have h := (flightExpectation_isFlightSolution hlam hg hgM).hasDerivAt_characteristic
    (continuousOn_flightExpectation hlam hg hgM) ht z (-v)
  have hcont : Continuous fun u => flightExpectation lam (flipVelocity f₀) t (z - t • -v) u :=
    (continuousOn_flightExpectation hlam hg hgM).comp_continuous
      (by fun_prop : Continuous fun u : Space3 => (t, z - t • -v, u)) fun _ => ⟨ht.le, mem_univ _⟩
  rw [collisionTerm'_neg hlam hcont] at h
  simp only [smul_neg, sub_neg_eq_add] at h
  exact h

end PhysicsMath.StatisticalMechanics.LorentzGas
