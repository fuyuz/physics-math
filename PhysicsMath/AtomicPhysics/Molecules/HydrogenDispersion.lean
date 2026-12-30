module

public import PhysicsMath.AtomicPhysics.AtomsInFields.HydrogenStates
public import PhysicsMath.Mathematics.YukawaFourier
public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The attraction between two hydrogen atoms far apart

Two hydrogen atoms with nuclei at the distance `R`, in atomic units, with the leading term of the
interaction, that of the two dipoles: `V = (x₁x₂ + y₁y₂ - 2 z₁z₂)/R³`. In the product of the
ground states `ψ₀` the mean value of `V` vanishes, so there is no force in first order. The trial
state `(1 - V) ψ₀` has the energy `-1 - (6/R⁶)/(1 + 6/R⁶)`: the atoms attract, with a potential
at least as strong as `-6/R⁶`.

## Physical assumptions
The inputs describe the system; no postulate is added: two electrons, each bound to its own nucleus
at rest by the Coulomb force, and the dipole interaction `V`. The exclusion principle, the spin and
the higher multipoles are left out; this is meant for large `R`. The energy is taken in the form
`∫ (|∇₁ψ|² + |∇₂ψ|²)/2 - (1/r₁ + 1/r₂) ψ² + V ψ²` for real `ψ`.

The statement is about a trial state: by the variational principle it bounds the ground state energy
of this Hamiltonian from above. The principle is not proved here for this form. The operator
`H + V` with the dipole term alone is not bounded below (`V` grows without bound), so it has no
ground state in the strict sense; London's result is the second order of perturbation theory, whose
coefficient is `C₆ = 6.499…`.

## Main results
- `integral_dipole_productState`: **`⟨ψ₀, V ψ₀⟩ = 0`**
- `integral_sq_dipole_productState`: `⟨ψ₀, V² ψ₀⟩ = 6/R⁶`
- `dipoleEnergy_trialState`: **the energy of `(1 - V)ψ₀` divided by its norm is
  `-1 - (6/R⁶)/(1 + 6/R⁶)`**

## Not covered
The exact coefficient `C₆`, the upper bound `C₆ ≤ 8`, the exchange forces (the Heitler–London
theory of `H₂`).

## References
- R. Eisenschitz, F. London, *Über das Verhältnis der van der Waalsschen Kräfte zu den
  homöopolaren Bindungskräften*, Z. Phys. **60**, 491 (1930)
- J. C. Slater, J. G. Kirkwood, *The Van Der Waals Forces in Gases*, Phys. Rev. **37**, 682 (1931)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §89
-/

@[expose] public section

open MeasureTheory Set
open scoped Real InnerProductSpace

namespace PhysicsMath.AtomicPhysics.Molecules

open Mathematics AtomsInFields

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- The weights `(1, 1, -2)` of the dipole interaction along the axis `z`. -/
def dipoleWeight : Fin 3 → ℝ := ![1, 1, -2]

/-- The interaction of the dipoles `V = (x₁x₂ + y₁y₂ - 2 z₁z₂)/R³`. -/
noncomputable def dipolePotential (R : ℝ) (p : E₃ × E₃) : ℝ :=
  (∑ i, dipoleWeight i * (p.1 i * p.2 i)) / R ^ 3

/-- The density of the energy of two hydrogen atoms with the interaction `V`, atomic units. -/
noncomputable def dipoleEnergyDensity (R : ℝ) (ψ : E₃ × E₃ → ℝ) (p : E₃ × E₃) : ℝ :=
  (‖fderiv ℝ (fun x => ψ (x, p.2)) p.1‖ ^ 2 + ‖fderiv ℝ (fun y => ψ (p.1, y)) p.2‖ ^ 2) / 2
    - (1 / ‖p.1‖ + 1 / ‖p.2‖) * ψ p ^ 2 + dipolePotential R p * ψ p ^ 2

/-- The ground state `e^{-r}/√π` of one atom. -/
noncomputable def atomState (x : E₃) : ℝ := (√π)⁻¹ * Real.exp (-‖x‖)

/-- The product `ψ₀` of the ground states of the two atoms. -/
noncomputable def productState (p : E₃ × E₃) : ℝ := atomState p.1 * atomState p.2

/-- The trial state `(1 - V) ψ₀`. -/
noncomputable def trialState (R : ℝ) (p : E₃ × E₃) : ℝ :=
  (1 - dipolePotential R p) * productState p

/-! ### Moments of one atom -/

private noncomputable def u (x : E₃) : ℝ := atomState x ^ 2

private noncomputable def w (x : E₃) : ℝ := atomState x ^ 2 / ‖x‖

private theorem u_eq (x : E₃) : u x = π⁻¹ * Real.exp (-2 * ‖x‖) := by
  rw [u, atomState, mul_pow, inv_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.exp_natCast_mul]
  congr 2
  push_cast
  ring

private theorem integrable_norm_pow_u (k : ℕ) : Integrable fun x : E₃ => ‖x‖ ^ k * u x := by
  refine ((integrable_norm_pow_exp two_pos k).const_mul π⁻¹).congr
    (Filter.Eventually.of_forall fun x => ?_)
  simp only [u_eq]
  ring

private theorem integrable_norm_pow_w (k : ℕ) : Integrable fun x : E₃ => ‖x‖ ^ k * w x := by
  rcases k with _ | k
  · refine ((integrable_exp_neg_div_norm (two_pos (α := ℝ))).const_mul π⁻¹).congr
      (Filter.Eventually.of_forall fun x => ?_)
    have h := u_eq x
    rw [u] at h
    simp only [w, h, pow_zero, one_mul, neg_mul]
    ring
  refine (integrable_norm_pow_u k).congr ?_
  filter_upwards [volume.ae_ne (0 : E₃)] with x hx
  have := norm_ne_zero_iff.2 hx
  rw [u, w, pow_succ]
  field_simp
  ring

private theorem integral_u : ∫ x : E₃, u x = 1 := by
  simp only [u_eq]
  rw [integral_radial (fun r => π⁻¹ * Real.exp (-2 * r))]
  have e : ∀ r : ℝ, r ^ 2 * (π⁻¹ * Real.exp (-2 * r)) = π⁻¹ * (r ^ 2 * Real.exp (-2 * r)) :=
    fun r => by ring
  simp only [e]
  rw [integral_const_mul, integral_pow_exp two_pos]
  have := Real.pi_ne_zero
  norm_num [Nat.factorial]
  field_simp

private theorem integral_w : ∫ x : E₃, w x = 1 := by
  have h : ∀ x : E₃, w x = π⁻¹ * Real.exp (-2 * ‖x‖) / ‖x‖ := fun x => by rw [← u_eq]; rfl
  simp only [h]
  rw [integral_radial (fun r => π⁻¹ * Real.exp (-2 * r) / r)]
  have e : Set.EqOn (fun r : ℝ => r ^ 2 * (π⁻¹ * Real.exp (-2 * r) / r))
      (fun r => π⁻¹ * (r ^ 1 * Real.exp (-2 * r))) (Ioi 0) := fun r (hr : 0 < r) => by
    have := hr.ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_pow_exp two_pos]
  have := Real.pi_ne_zero
  norm_num [Nat.factorial]
  field_simp

/-- A function `g` of one electron with all moments. -/
private def HasMoments (g : E₃ → ℝ) : Prop :=
  (∀ k : ℕ, Integrable fun x => ‖x‖ ^ k * g x) ∧ (∀ x, 0 ≤ g x)

private theorem hasMoments_u : HasMoments u :=
  ⟨integrable_norm_pow_u, fun _ => sq_nonneg _⟩

private theorem hasMoments_w : HasMoments w :=
  ⟨integrable_norm_pow_w, fun _ => div_nonneg (sq_nonneg _) (norm_nonneg _)⟩

private theorem HasMoments.integrable_coord {g : E₃ → ℝ} (h : HasMoments g) (i : Fin 3) :
    Integrable fun x => x i * g x := by
  have h0 : Integrable g := by simpa using h.1 0
  refine (h.1 1).mono' ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable.mul
    h0.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_of_nonneg (h.2 x), pow_one]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (h.2 x)

private theorem HasMoments.integrable_coord_coord {g : E₃ → ℝ} (h : HasMoments g) (i j : Fin 3) :
    Integrable fun x => x i * x j * g x := by
  have h0 : Integrable g := by simpa using h.1 0
  refine (h.1 2).mono' (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous).aestronglyMeasurable.mul
    h0.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (h.2 x), sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j)
    (norm_nonneg _) (norm_nonneg _)) (h.2 x)

private theorem integral_coord_coord_u (i j : Fin 3) :
    ∫ x : E₃, x i * x j * u x = if i = j then 1 else 0 := by
  have hi := hasMoments_u.integrable_coord_coord i j
  simp only [u_eq] at hi ⊢
  rw [integral_coord_sq_radial i j (f := fun r => π⁻¹ * Real.exp (-2 * r)) hi]
  have e : ∀ r : ℝ, r ^ 4 * (π⁻¹ * Real.exp (-2 * r)) = π⁻¹ * (r ^ 4 * Real.exp (-2 * r)) :=
    fun r => by ring
  simp only [e]
  rw [integral_const_mul, integral_pow_exp two_pos]
  have := Real.pi_ne_zero
  split_ifs
  · norm_num [Nat.factorial]
    field_simp
  · rw [zero_mul]

private theorem integral_coord_coord_w (i j : Fin 3) :
    ∫ x : E₃, x i * x j * w x = if i = j then 1 / 2 else 0 := by
  have hw : ∀ x : E₃, w x = π⁻¹ * Real.exp (-2 * ‖x‖) / ‖x‖ := fun x => by rw [← u_eq]; rfl
  have hi := hasMoments_w.integrable_coord_coord i j
  simp only [hw] at hi ⊢
  rw [integral_coord_sq_radial i j (f := fun r => π⁻¹ * Real.exp (-2 * r) / r) hi]
  have e : Set.EqOn (fun r : ℝ => r ^ 4 * (π⁻¹ * Real.exp (-2 * r) / r))
      (fun r => π⁻¹ * (r ^ 3 * Real.exp (-2 * r))) (Ioi 0) := fun r (hr : 0 < r) => by
    have := hr.ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, integral_pow_exp two_pos]
  have := Real.pi_ne_zero
  split_ifs
  · norm_num [Nat.factorial]
    field_simp
    ring
  · rw [zero_mul]

/-! ### Integrals of powers of `V` -/

private theorem integral_prod (f g : E₃ → ℝ) :
    ∫ p : E₃ × E₃, f p.1 * g p.2 = (∫ x, f x) * ∫ x, g x := by
  rw [Measure.volume_eq_prod, integral_prod_mul]

private theorem abs_dipolePotential_le (R : ℝ) (p : E₃ × E₃) :
    |dipolePotential R p| ≤ 4 / |R ^ 3| * (‖p.1‖ * ‖p.2‖) := by
  have hc : ∀ (x : E₃) (i : Fin 3), |x i| ≤ ‖x‖ := fun x i => PiLp.norm_apply_le x i
  have h : ∀ i, |p.1 i * p.2 i| ≤ ‖p.1‖ * ‖p.2‖ := fun i => by
    rw [abs_mul]
    exact mul_le_mul (hc _ i) (hc _ i) (abs_nonneg _) (norm_nonneg _)
  have h' : |∑ i, dipoleWeight i * (p.1 i * p.2 i)| ≤ 4 * (‖p.1‖ * ‖p.2‖) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have e2 : |(-2 : ℝ) * (p.1 2 * p.2 2)| = 2 * |p.1 2 * p.2 2| := by
      rw [abs_mul, abs_neg, Nat.abs_ofNat]
    simp only [dipoleWeight, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, one_mul, e2]
    linear_combination h 0 + h 1 + 2 * h 2
  rw [dipolePotential, abs_div, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h' (abs_nonneg _)

private theorem integrable_pow_dipole (R : ℝ) (k : ℕ) {g h : E₃ → ℝ} (hg : HasMoments g)
    (hh : HasMoments h) :
    Integrable fun p : E₃ × E₃ => dipolePotential R p ^ k * (g p.1 * h p.2) := by
  have hg0 : Integrable g := by simpa using hg.1 0
  have hh0 : Integrable h := by simpa using hh.1 0
  have hV : Continuous (dipolePotential R) := by
    unfold dipolePotential
    fun_prop
  refine (((hg.1 k).mul_prod (hh.1 k)).const_mul ((4 / |R ^ 3|) ^ k)).mono'
    ((hV.pow k).aestronglyMeasurable.mul (hg0.mul_prod hh0).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p => ?_)
  have h0 := mul_nonneg (hg.2 p.1) (hh.2 p.2)
  rw [norm_mul, norm_pow, Real.norm_of_nonneg h0, Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_dipolePotential_le R p) k) h0).trans_eq ?_
  rw [mul_pow, mul_pow]
  ring

/-- A function that changes sign under `x₁ → -x₁` has the integral zero. -/
private theorem integral_eq_zero_of_odd (F : E₃ × E₃ → ℝ) (hF : ∀ x y, F (-x, y) = -F (x, y)) :
    ∫ p, F p = 0 := by
  have hm : MeasurePreserving (Prod.map (Neg.neg : E₃ → E₃) (id : E₃ → E₃)) volume volume :=
    (Measure.measurePreserving_neg (volume : Measure E₃)).prod (MeasurePreserving.id _)
  have he : MeasurableEmbedding (Prod.map (Neg.neg : E₃ → E₃) (id : E₃ → E₃)) :=
    (MeasurableEquiv.prodCongr (MeasurableEquiv.neg E₃) (MeasurableEquiv.refl
      E₃)).measurableEmbedding
  have h := hm.integral_comp he F
  have e : ∀ p : E₃ × E₃, F (Prod.map Neg.neg id p) = -F p := fun p => hF p.1 p.2
  simp only [e, integral_neg] at h
  linarith

private theorem integral_odd_pow (R : ℝ) {k : ℕ} (hk : Odd k) {g h : E₃ → ℝ}
    (hg : ∀ x, g (-x) = g x) :
    ∫ p : E₃ × E₃, dipolePotential R p ^ k * (g p.1 * h p.2) = 0 := by
  refine integral_eq_zero_of_odd _ fun x y => ?_
  have e : dipolePotential R (-x, y) = -dipolePotential R (x, y) := by
    simp only [dipolePotential, PiLp.neg_apply, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_div]
  rw [e, hk.neg_pow, hg, neg_mul]

/-- `∫ V² g(x₁) h(x₂)` for functions with diagonal second moments `a`, `b`. -/
private theorem integral_sq_dipole (R : ℝ) {g h : E₃ → ℝ} (hg : HasMoments g) (hh : HasMoments h)
    {a b : ℝ} (ha : ∀ i j : Fin 3, ∫ x, x i * x j * g x = if i = j then a else 0)
    (hb : ∀ i j : Fin 3, ∫ x, x i * x j * h x = if i = j then b else 0) :
    ∫ p : E₃ × E₃, dipolePotential R p ^ 2 * (g p.1 * h p.2) = 6 * a * b / R ^ 6 := by
  have e : ∀ p : E₃ × E₃, dipolePotential R p ^ 2 * (g p.1 * h p.2)
      = ∑ i, ∑ j, dipoleWeight i * dipoleWeight j / R ^ 6
        * ((p.1 i * p.1 j * g p.1) * (p.2 i * p.2 j * h p.2)) := by
    intro p
    rw [dipolePotential, div_pow, ← pow_mul, sq (∑ i, _), Finset.sum_mul_sum,
      Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hint : ∀ i j : Fin 3, Integrable fun p : E₃ × E₃ => dipoleWeight i * dipoleWeight j / R ^ 6
      * ((p.1 i * p.1 j * g p.1) * (p.2 i * p.2 j * h p.2)) := fun i j =>
    ((hg.integrable_coord_coord i j).mul_prod (hh.integrable_coord_coord i j)).const_mul _
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  have h2 : ∀ i : Fin 3, ∫ p : E₃ × E₃, ∑ j, dipoleWeight i * dipoleWeight j / R ^ 6
      * ((p.1 i * p.1 j * g p.1) * (p.2 i * p.2 j * h p.2))
        = dipoleWeight i ^ 2 / R ^ 6 * (a * b) := by
    intro i
    rw [integral_finsetSum _ fun j _ => hint i j]
    have hp : ∀ j : Fin 3, ∫ p : E₃ × E₃,
        (p.1 i * p.1 j * g p.1) * (p.2 i * p.2 j * h p.2)
          = (if i = j then a else 0) * if i = j then b else 0 := fun j => by
      rw [integral_prod (fun x => x i * x j * g x) (fun x => x i * x j * h x), ha, hb]
    have hc : ∀ j : Fin 3, ∫ p : E₃ × E₃, dipoleWeight i * dipoleWeight j / R ^ 6
        * ((p.1 i * p.1 j * g p.1) * (p.2 i * p.2 j * h p.2))
          = if i = j then dipoleWeight i ^ 2 / R ^ 6 * (a * b) else 0 := fun j => by
      rw [integral_const_mul, hp]
      split_ifs with hij
      · rw [hij, sq]
      · rw [zero_mul, mul_zero]
    simp only [hc, Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left]
  rw [Finset.sum_congr rfl fun i _ => h2 i]
  simp only [Fin.sum_univ_three, dipoleWeight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

private theorem atomState_neg (x : E₃) : atomState (-x) = atomState x := by
  rw [atomState, atomState, norm_neg]

private theorem sq_productState (p : E₃ × E₃) : productState p ^ 2 = u p.1 * u p.2 := by
  rw [productState, mul_pow, u, u]

/-- **No force in first order**: `⟨ψ₀, V ψ₀⟩ = 0`. -/
theorem integral_dipole_productState (R : ℝ) :
    ∫ p, dipolePotential R p * productState p ^ 2 = 0 := by
  have h := integral_odd_pow R odd_one (g := u) (h := u) fun x => by rw [u, u, atomState_neg]
  simpa only [pow_one, sq_productState] using h

/-- `⟨ψ₀, V² ψ₀⟩ = 6/R⁶`. -/
theorem integral_sq_dipole_productState (R : ℝ) :
    ∫ p, dipolePotential R p ^ 2 * productState p ^ 2 = 6 / R ^ 6 := by
  simp only [sq_productState]
  rw [integral_sq_dipole R hasMoments_u hasMoments_u integral_coord_coord_u
    integral_coord_coord_u, mul_one, mul_one]

/-! ### The energy of the trial state -/

/-- `w(y) = (y₁, y₂, -2 y₃)`, so that `V = x·w(y)/R³`. -/
private def weighted (y : E₃) : E₃ := WithLp.toLp 2 fun i => dipoleWeight i * y i

private theorem inner_weighted (x y : E₃) :
    ⟪x, weighted y⟫_ℝ = ∑ i, dipoleWeight i * (x i * y i) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [weighted, RCLike.inner_apply, conj_trivial]
  ring

/-- The square of the gradient of `(1 - x·w(y)/R³) e^{-|x|} c` with respect to `x`. -/
private theorem norm_fderiv_trial (R c : ℝ) (y : E₃) {x : E₃} (hx : x ≠ 0) :
    ‖fderiv ℝ (fun x' : E₃ => (1 - ⟪x', weighted y⟫_ℝ / R ^ 3) * (c * Real.exp (-‖x'‖))) x‖ ^ 2
      = (c * Real.exp (-‖x‖)) ^ 2 * ((1 - ⟪x, weighted y⟫_ℝ / R ^ 3) ^ 2
        + 2 * (1 - ⟪x, weighted y⟫_ℝ / R ^ 3) * (⟪x, weighted y⟫_ℝ / R ^ 3) / ‖x‖
        + ‖weighted y‖ ^ 2 / R ^ 6) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hn : HasFDerivAt (fun z : E₃ => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have n := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hr)
    have e : (fun z : E₃ => √(‖z‖ ^ 2)) = fun z => ‖z‖ :=
      funext fun z => Real.sqrt_sq (norm_nonneg _)
    rw [e, Real.sqrt_sq (norm_nonneg _)] at n
    refine n.congr_fderiv ?_
    ext v
    simp only [smul_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    field_simp
  have hV : HasFDerivAt (fun z : E₃ => 1 - ⟪z, weighted y⟫_ℝ / R ^ 3)
      (-((R ^ 3)⁻¹ • innerSL ℝ (weighted y))) x := by
    have h := (((innerSL ℝ (weighted y)).hasFDerivAt (x := x)).const_mul (R ^ 3)⁻¹).const_sub 1
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp only [innerSL_apply_apply, real_inner_comm z, div_eq_inv_mul]
  have h := hV.mul ((hn.neg.exp).const_mul c)
  set s := 1 - ⟪x, weighted y⟫_ℝ / R ^ 3 with hs
  set f := c * Real.exp (-‖x‖) with hf
  have e : fderiv ℝ (fun x' : E₃ => (1 - ⟪x', weighted y⟫_ℝ / R ^ 3) * (c * Real.exp (-‖x'‖))) x
      = innerSL ℝ ((-f) • ((s * ‖x‖⁻¹) • x + (R ^ 3)⁻¹ • weighted y)) := by
    refine h.fderiv.trans ?_
    ext v
    simp only [add_apply, smul_apply, neg_apply, Pi.neg_apply, smul_eq_mul, innerSL_apply_apply,
      inner_smul_left, inner_add_left, conj_trivial, hf]
    ring
  rw [e, innerSL_apply_norm, norm_smul, mul_pow, norm_neg, norm_add_sq_real, norm_smul,
    norm_smul, real_inner_smul_left, real_inner_smul_right]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  congr 1
  have hV' : ⟪x, weighted y⟫_ℝ / R ^ 3 = 1 - s := by rw [hs]; ring
  have hV'' : ⟪x, weighted y⟫_ℝ * (R ^ 3)⁻¹ = 1 - s := by rw [← hV', div_eq_mul_inv]
  rw [hV']
  have h6 : (R ^ 3)⁻¹ ^ 2 = (R ^ 6)⁻¹ := by rw [inv_pow, ← pow_mul]
  rw [h6, div_eq_inv_mul (‖weighted y‖ ^ 2), ← hV'']
  field_simp

private theorem norm_sq_weighted (y : E₃) : ‖weighted y‖ ^ 2
    = ∑ i, dipoleWeight i ^ 2 * y i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by simp only [weighted, mul_pow]

private theorem integrable_weighted {g h : E₃ → ℝ} (hg : HasMoments g) (hh : HasMoments h) :
    Integrable fun p : E₃ × E₃ => g p.1 * (‖weighted p.2‖ ^ 2 * h p.2) := by
  have hg0 : Integrable g := by simpa using hg.1 0
  suffices Integrable fun y => ‖weighted y‖ ^ 2 * h y from hg0.mul_prod this
  have e : (fun y => ‖weighted y‖ ^ 2 * h y)
      = fun y => ∑ i, dipoleWeight i ^ 2 * (y i * y i * h y) := by
    funext y
    rw [norm_sq_weighted, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun i _ => (hh.integrable_coord_coord i i).const_mul _

private theorem integral_weighted :
    ∫ y : E₃, ‖weighted y‖ ^ 2 * u y = 6 := by
  have e : ∀ y : E₃, ‖weighted y‖ ^ 2 * u y
      = ∑ i, dipoleWeight i ^ 2 * (y i * y i * u y) := fun y => by
    rw [norm_sq_weighted, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [integral_finsetSum _ fun i _ => (hasMoments_u.integrable_coord_coord i i).const_mul _]
  simp only [integral_const_mul, integral_coord_coord_u, ite_eq_left, mul_one,
    Fin.sum_univ_three, dipoleWeight, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The norm of the trial state: `‖(1 - V)ψ₀‖² = 1 + 6/R⁶`. -/
theorem integral_sq_trialState (R : ℝ) :
    ∫ p, trialState R p ^ 2 = 1 + 6 / R ^ 6 := by
  have e : ∀ p : E₃ × E₃, trialState R p ^ 2
      = u p.1 * u p.2 - 2 * (dipolePotential R p ^ 1 * (u p.1 * u p.2))
        + dipolePotential R p ^ 2 * (u p.1 * u p.2) := fun p => by
    rw [trialState, mul_pow, sq_productState]
    ring
  have i0 : Integrable fun p : E₃ × E₃ => u p.1 * u p.2 := by
    simpa using integrable_pow_dipole R 0 hasMoments_u hasMoments_u
  have i1 := (integrable_pow_dipole R 1 hasMoments_u hasMoments_u).const_mul 2
  have i2 := integrable_pow_dipole R 2 hasMoments_u hasMoments_u
  have i01 : Integrable fun p : E₃ × E₃ => u p.1 * u p.2
      - 2 * (dipolePotential R p ^ 1 * (u p.1 * u p.2)) := i0.sub i1
  simp only [e]
  rw [integral_add i01 i2, integral_sub i0 i1, integral_const_mul, integral_prod u u, integral_u,
    integral_odd_pow R odd_one fun x => by rw [u, u, atomState_neg],
    integral_sq_dipole R hasMoments_u hasMoments_u integral_coord_coord_u integral_coord_coord_u]
  ring

/-- The density of the energy of the trial state as a sum of integrable products. -/
private theorem density_trialState (R : ℝ) :
    dipoleEnergyDensity R (trialState R) =ᵐ[volume] fun p =>
      u p.1 * u p.2 - dipolePotential R p ^ 1 * (u p.1 * u p.2)
        - dipolePotential R p ^ 2 * (u p.1 * u p.2)
        + dipolePotential R p ^ 3 * (u p.1 * u p.2)
        + (2 * R ^ 6)⁻¹ * (u p.1 * (‖weighted p.2‖ ^ 2 * u p.2)
          + (‖weighted p.1‖ ^ 2 * u p.1) * u p.2)
        - (w p.1 * u p.2 + u p.1 * w p.2)
        + 3 * (dipolePotential R p ^ 1 * (w p.1 * u p.2)
          + dipolePotential R p ^ 1 * (u p.1 * w p.2))
        - 2 * (dipolePotential R p ^ 2 * (w p.1 * u p.2)
          + dipolePotential R p ^ 2 * (u p.1 * w p.2)) := by
  have ae1 : ∀ᵐ p : E₃ × E₃, p.1 ≠ 0 :=
    (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure E₃))
      (ν := (volume : Measure E₃))).ae (Measure.ae_ne volume 0)
  have ae2 : ∀ᵐ p : E₃ × E₃, p.2 ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure E₃))
      (ν := (volume : Measure E₃))).ae (Measure.ae_ne volume 0)
  filter_upwards [ae1, ae2] with p h1 h2
  have s1 : ∀ x y : E₃, dipolePotential R (x, y) = ⟪x, weighted y⟫_ℝ / R ^ 3 := fun x y => by
    rw [dipolePotential, inner_weighted]
  have s2 : ∀ x y : E₃, dipolePotential R (x, y) = ⟪y, weighted x⟫_ℝ / R ^ 3 := fun x y => by
    rw [dipolePotential, inner_weighted]
    simp only [mul_comm (x _)]
  have c1 : (fun x => trialState R (x, p.2))
      = fun x => (1 - ⟪x, weighted p.2⟫_ℝ / R ^ 3)
        * ((atomState p.2 * (√π)⁻¹) * Real.exp (-‖x‖)) := by
    funext x
    rw [trialState, productState, s1, atomState, atomState]
    ring
  have c2 : (fun y => trialState R (p.1, y))
      = fun y => (1 - ⟪y, weighted p.1⟫_ℝ / R ^ 3)
        * ((atomState p.1 * (√π)⁻¹) * Real.exp (-‖y‖)) := by
    funext y
    rw [trialState, productState, s2]
    simp only [atomState]
    ring
  have f1 : atomState p.2 * (√π)⁻¹ * Real.exp (-‖p.1‖) = atomState p.1 * atomState p.2 := by
    simp only [atomState]; ring
  have f2 : atomState p.1 * (√π)⁻¹ * Real.exp (-‖p.2‖) = atomState p.1 * atomState p.2 := by
    simp only [atomState]; ring
  have d1 := norm_fderiv_trial R (atomState p.2 * (√π)⁻¹) p.2 h1
  have d2 := norm_fderiv_trial R (atomState p.1 * (√π)⁻¹) p.1 h2
  rw [← c1, f1, ← s1] at d1
  rw [← c2, f2, ← s2] at d2
  have hr1 := norm_ne_zero_iff.2 h1
  have hr2 := norm_ne_zero_iff.2 h2
  rw [dipoleEnergyDensity, d1, d2, trialState, productState]
  simp only [u, w, Prod.mk.eta]
  ring

/-- **The attraction of two hydrogen atoms**: the energy of the trial state `(1 - V)ψ₀`, divided
by its norm, is `-1 - (6/R⁶)/(1 + 6/R⁶)`, below the energy `-1` of two separate atoms. -/
theorem dipoleEnergy_trialState (R : ℝ) :
    Integrable (dipoleEnergyDensity R (trialState R)) ∧
      (∫ p, dipoleEnergyDensity R (trialState R) p) / (∫ p, trialState R p ^ 2)
        = -1 - 6 / R ^ 6 / (1 + 6 / R ^ 6) := by
  have nu : ∀ x : E₃, u (-x) = u x := fun x => by rw [u, u, atomState_neg]
  have nw : ∀ x : E₃, w (-x) = w x := fun x => by rw [w, w, atomState_neg, norm_neg]
  have iV := fun k => integrable_pow_dipole R k hasMoments_u hasMoments_u
  have i0 : Integrable fun p : E₃ × E₃ => u p.1 * u p.2 := by simpa using iV 0
  have iwu : Integrable fun p : E₃ × E₃ => w p.1 * u p.2 := by
    simpa using integrable_pow_dipole R 0 hasMoments_w hasMoments_u
  have iuw : Integrable fun p : E₃ × E₃ => u p.1 * w p.2 := by
    simpa using integrable_pow_dipole R 0 hasMoments_u hasMoments_w
  have a1 := i0.sub (iV 1)
  have a2 := a1.sub (iV 2)
  have a3 := a2.add (iV 3)
  have ik : Integrable fun p : E₃ × E₃ => (2 * R ^ 6)⁻¹
      * (u p.1 * (‖weighted p.2‖ ^ 2 * u p.2) + (‖weighted p.1‖ ^ 2 * u p.1) * u p.2) := by
    have h1 := integrable_weighted hasMoments_u hasMoments_u
    have h2 : Integrable fun p : E₃ × E₃ => (‖weighted p.1‖ ^ 2 * u p.1) * u p.2 := by
      refine h1.swap.congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]
    exact (h1.add h2).const_mul _
  have a4 := a3.add ik
  have iw := iwu.add iuw
  have a5 := a4.sub iw
  have i1w := (integrable_pow_dipole R 1 hasMoments_w hasMoments_u).add
    (integrable_pow_dipole R 1 hasMoments_u hasMoments_w)
  have i2w := (integrable_pow_dipole R 2 hasMoments_w hasMoments_u).add
    (integrable_pow_dipole R 2 hasMoments_u hasMoments_w)
  have a6 := a5.add (i1w.const_mul 3)
  have a7 := a6.sub (i2w.const_mul 2)
  refine ⟨a7.congr (density_trialState R).symm, ?_⟩
  have h1 := integrable_weighted hasMoments_u hasMoments_u
  have h2 : Integrable fun p : E₃ × E₃ => (‖weighted p.1‖ ^ 2 * u p.1) * u p.2 := by
    refine h1.swap.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]
  have vk : ∫ p : E₃ × E₃, (2 * R ^ 6)⁻¹
      * (u p.1 * (‖weighted p.2‖ ^ 2 * u p.2) + (‖weighted p.1‖ ^ 2 * u p.1) * u p.2)
        = 6 / R ^ 6 := by
    rw [integral_const_mul, integral_add h1 h2,
      integral_prod u (fun y => ‖weighted y‖ ^ 2 * u y),
      integral_prod (fun y => ‖weighted y‖ ^ 2 * u y) u, integral_u, integral_weighted]
    ring
  have hE : ∫ p, dipoleEnergyDensity R (trialState R) p = -1 - 12 / R ^ 6 := by
    rw [integral_congr_ae (density_trialState R)]
    have e1 := integral_sub a6 (i2w.const_mul 2)
    have e2 := integral_add a5 (i1w.const_mul 3)
    have e3 := integral_sub a4 iw
    have e4 := integral_add a3 ik
    have e5 := integral_add a2 (iV 3)
    have e6 := integral_sub a1 (iV 2)
    have e7 := integral_sub i0 (iV 1)
    have e8 := integral_add iwu iuw
    have e9 := integral_add (integrable_pow_dipole R 1 hasMoments_w hasMoments_u)
      (integrable_pow_dipole R 1 hasMoments_u hasMoments_w)
    have e10 := integral_add (integrable_pow_dipole R 2 hasMoments_w hasMoments_u)
      (integrable_pow_dipole R 2 hasMoments_u hasMoments_w)
    simp only [Pi.sub_apply, Pi.add_apply] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
    rw [e1, e2, e3, e4, e5, e6, e7, vk, integral_const_mul, integral_const_mul, e8, e9, e10,
      integral_prod u u, integral_prod w u, integral_prod u w, integral_u, integral_w,
      integral_odd_pow R odd_one nu, integral_odd_pow R (by decide : Odd 3) nu,
      integral_odd_pow R odd_one nw, integral_odd_pow R odd_one nu,
      integral_sq_dipole R hasMoments_u hasMoments_u integral_coord_coord_u integral_coord_coord_u,
      integral_sq_dipole R hasMoments_w hasMoments_u integral_coord_coord_w integral_coord_coord_u,
      integral_sq_dipole R hasMoments_u hasMoments_w integral_coord_coord_u integral_coord_coord_w]
    ring
  rw [hE, integral_sq_trialState]
  have : 0 ≤ 6 / R ^ 6 := div_nonneg (by norm_num) (Even.pow_nonneg (by decide) R)
  have : (1 + 6 / R ^ 6) ≠ 0 := by positivity
  field_simp
  ring

end PhysicsMath.AtomicPhysics.Molecules
