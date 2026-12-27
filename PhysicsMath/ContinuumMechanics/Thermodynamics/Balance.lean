module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import PhysicsMath.ContinuumMechanics.Foundations.MassMomentum
public import PhysicsMath.ContinuumMechanics.Thermodynamics.Postulates
public import PhysicsMath.FluidDynamics.Viscous.Energy
public import PhysicsMath.Mathematics.BoxIntegralNonneg

/-!
# The first and second law as differential equations and inequalities

For smooth fields, the balance of energy and the second law in every box are equivalent to a
differential equation and a differential inequality, for every continuous medium.

The balance of kinetic energy used here, `energy_balance`, holds for every continuous medium; it is
in `FluidDynamics/Viscous/Energy.lean`.

## Physical assumptions
- Conservation of mass, balance of momentum, balance of energy (`IsEnergyBalanced`) and the second
  law (`IsSecondLaw`). Each theorem states which it uses.

## Main definitions
- `stressPower σ v`: `∑ σ_ij ∂_j v_i`
- `entropyProduction ρ s v q T r`: `ρ Ds/Dt + ∂_j (q_j / T) - ρ r / T`

## Main results
- `isEnergyBalanced_iff`: `ρ De/Dt = ∑ σ_ij ∂_j v_i - ∂_j q_j + ρ r`
- `isSecondLaw_iff`: `∂_t (ρ s) + ∂_j (ρ s v_j + q_j / T) ≥ ρ r / T`
- `isSecondLaw_iff_entropyProduction_nonneg`: with conservation of mass,
  `ρ Ds/Dt + ∂_j (q_j / T) ≥ ρ r / T`
- `temperature_mul_entropyProduction`: the supply `r` eliminated by the balance of energy,
  `T (production) = ρ (T Ds/Dt - De/Dt) + ∑ σ_ij ∂_j v_i - q · ∇T / T`
- `isSecondLaw_iff_clausiusDuhem`: the Clausius–Duhem inequality
- `superbalance_of_le`, `integral_balance_of_contDiffAt`: the same on a single box, for fields that
  are smooth on this box only

## References
- M. E. Gurtin, E. Fried, L. Anand, *The Mechanics and Thermodynamics of Continua*, Ch. 26–27
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.FluidDynamics.Viscous

namespace PhysicsMath.ContinuumMechanics.Thermodynamics

variable {ρ e s T r : ScalarField} {v b q : VectorField} {σ : TensorField}

/-- The **power of the stress** `∑ σ_ij ∂_j v_i`: the work that the stress does inside the medium,
per volume and time. -/
noncomputable def stressPower (σ : TensorField) (v : VectorField) (x : Event) : ℝ :=
  ∑ i, ∑ j, σ x i j * gradient v x i j

/-- The **entropy production** per volume and time,
`ρ Ds/Dt + ∂_j (q_j / T) - ρ r / T`. -/
noncomputable def entropyProduction (ρ s : ScalarField) (v q : VectorField) (T r : ScalarField)
    (x : Event) : ℝ :=
  ρ x * materialDeriv v s x + divergence (fun y j => q y j / T y) x - ρ x * r x / T x

/-! ### One box -/

/-- `integral_balance` for fields that are continuously differentiable at the points of the box
only. -/
theorem integral_balance_of_contDiffAt {ρ : ScalarField} {q : VectorField} {t₀ t₁ : ℝ}
    {a b : Fin 3 → ℝ} (ht : t₀ ≤ t₁) (hab : a ≤ b)
    (hρ : ∀ y ∈ Icc (event t₀ a) (event t₁ b), ContDiffAt ℝ 1 ρ y)
    (hq : ∀ y ∈ Icc (event t₀ a) (event t₁ b), ContDiffAt ℝ 1 q y) :
    ContinuousOn (fun y => partialDeriv 0 ρ y + divergence q y) (Icc (event t₀ a) (event t₁ b))
      ∧ (∫ x in Icc a b, ρ (event t₁ x)) - (∫ x in Icc a b, ρ (event t₀ x)) + outflow q t₀ t₁ a b
        = ∫ y in Icc (event t₀ a) (event t₁ b), (partialDeriv 0 ρ y + divergence q y) := by
  -- the density and the flux as one vector field on spacetime
  let f : Event → Fin 4 → ℝ := fun y => Fin.cons (ρ y) (q y)
  let φ : Fin 4 → ScalarField := Fin.cons ρ fun j y => q y j
  have hf_eq : f = fun y k => φ k y := by
    funext y k
    refine Fin.cases ?_ (fun j => ?_) k <;> rfl
  have hφ : ∀ y ∈ Icc (event t₀ a) (event t₁ b), ∀ k, ContDiffAt ℝ 1 (φ k) y := fun y hy k =>
    Fin.cases (motive := fun k => ContDiffAt ℝ 1 (φ k) y) (hρ y hy)
      (fun j => contDiffAt_pi.1 (hq y hy) j) k
  have hf : ∀ y ∈ Icc (event t₀ a) (event t₁ b), ContDiffAt ℝ 1 f y := fun y hy =>
    hf_eq ▸ contDiffAt_pi.2 (hφ y hy)
  have hdiv : ∀ y ∈ Icc (event t₀ a) (event t₁ b),
      ∑ k, fderiv ℝ f y (Pi.single k 1) k = partialDeriv 0 ρ y + divergence q y := by
    intro y hy
    have h : fderiv ℝ f y = ContinuousLinearMap.pi fun k => fderiv ℝ (φ k) y := by
      rw [hf_eq]
      exact fderiv_pi fun k => (hφ y hy k).differentiableAt one_ne_zero
    rw [h, Fin.sum_univ_succ]
    rfl
  have hcont : ContinuousOn (fun y => ∑ k, fderiv ℝ f y (Pi.single k 1) k)
      (Icc (event t₀ a) (event t₁ b)) := by
    intro y hy
    have h : ContinuousAt (fderiv ℝ f) y :=
      ((hf y hy).fderiv_right (m := 0) le_rfl).continuousAt
    have hsum : ContinuousAt (fun y => ∑ k, fderiv ℝ f y (Pi.single k 1) k) y :=
      tendsto_finsetSum _ fun k _ =>
        (continuous_apply k).continuousAt.comp (h.clm_apply continuousAt_const)
    exact hsum.continuousWithinAt
  refine ⟨hcont.congr fun y hy => (hdiv y hy).symm, ?_⟩
  have key := integral_divergence_of_hasFDerivAt_off_countable (event t₀ a) (event t₁ b)
    (event_le_event ht hab) f (fderiv ℝ f) ∅ countable_empty
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    (fun y hy => ((hf y (by
      rw [← Set.pi_univ_Icc]
      exact Set.pi_mono (fun _ _ => Ioo_subset_Icc_self) hy.1)).differentiableAt
        one_ne_zero).hasFDerivAt)
    hcont.integrableOn_Icc
  rw [setIntegral_congr_fun measurableSet_Icc hdiv] at key
  rw [key, Fin.sum_univ_succ]
  simp only [Fin.insertNth_zero']
  rfl

/-- On one box, the differential inequality `s ≤ ∂_t ρ + ∂_j q_j` implies the integral one. -/
theorem superbalance_of_le {ρ s : ScalarField} {q : VectorField} {t₀ t₁ : ℝ}
    {a b : Fin 3 → ℝ} (ht : t₀ ≤ t₁) (hab : a ≤ b)
    (hρ : ∀ y ∈ Icc (event t₀ a) (event t₁ b), ContDiffAt ℝ 1 ρ y)
    (hq : ∀ y ∈ Icc (event t₀ a) (event t₁ b), ContDiffAt ℝ 1 q y)
    (hs : ContinuousOn s (Icc (event t₀ a) (event t₁ b)))
    (h : ∀ y ∈ Icc (event t₀ a) (event t₁ b), s y ≤ partialDeriv 0 ρ y + divergence q y) :
    (∫ y in Icc (event t₀ a) (event t₁ b), s y) - outflow q t₀ t₁ a b
      ≤ (∫ x in Icc a b, ρ (event t₁ x)) - ∫ x in Icc a b, ρ (event t₀ x) := by
  obtain ⟨hcont, hbox⟩ := integral_balance_of_contDiffAt ht hab hρ hq
  have h1 : IntegrableOn s (Icc (event t₀ a) (event t₁ b)) volume := hs.integrableOn_Icc
  have h2 : IntegrableOn (fun y => partialDeriv 0 ρ y + divergence q y)
      (Icc (event t₀ a) (event t₁ b)) volume := hcont.integrableOn_Icc
  have := setIntegral_mono_on h1 h2 measurableSet_Icc h
  linarith

/-- **Integral and differential form** of an inequality of balance: for continuously differentiable
`ρ` and `q` and continuous `s`, the inequality holds in every box if and only if
`s ≤ ∂_t ρ + ∂_j q_j` at every event. -/
theorem isSuperbalanced_iff {ρ s : ScalarField} {q : VectorField} (hρ : ContDiff ℝ 1 ρ)
    (hq : ContDiff ℝ 1 q) (hs : Continuous s) :
    IsSuperbalanced ρ q s ↔ ∀ x, s x ≤ partialDeriv 0 ρ x + divergence q x := by
  have hcont : Continuous fun y => partialDeriv 0 ρ y + divergence q y :=
    (continuous_partialDeriv hρ).add
      (continuous_finsetSum _ fun j _ => continuous_partialDeriv (contDiff_pi.1 hq j))
  constructor
  · intro h x
    refine sub_nonneg.1 (nonneg_of_setIntegral_Icc_nonneg (hcont.sub hs) (fun a b hab => ?_) x)
    have hbox := integral_balance hρ hq (hab 0) (a := fun i => a i.succ) (b := fun i => b i.succ)
      fun i => hab i.succ
    have hbal := h (a 0) (b 0) (fun i => a i.succ) (fun i => b i.succ) (hab 0) fun i => hab i.succ
    rw [event_eta, event_eta] at hbox hbal
    simp only [Pi.sub_apply]
    rw [integral_sub hcont.continuousOn.integrableOn_Icc hs.continuousOn.integrableOn_Icc]
    linarith
  · intro h t₀ t₁ a b ht hab
    exact superbalance_of_le ht hab (fun _ _ => hρ.contDiffAt) (fun _ _ => hq.contDiffAt)
      hs.continuousOn fun y _ => h y

/-! ### Transport -/

/-- With conservation of mass, `∂_t (ρ f) + ∂_j (ρ f v_j) = ρ Df/Dt` for every quantity `f` per
mass. -/
theorem transport {f : ScalarField} (hc : SolvesContinuity ρ v) (hf : ContDiff ℝ 1 f)
    (x : Event) :
    partialDeriv 0 (fun y => ρ y * f y) x + divergence (fun y j => ρ y * f y * v y j) x
      = ρ x * materialDeriv v f x := by
  have dρ : DifferentiableAt ℝ ρ x := hc.contDiff_density.differentiable one_ne_zero x
  have df : DifferentiableAt ℝ f x := hf.differentiable one_ne_zero x
  have dv : ∀ k, DifferentiableAt ℝ (fun y => v y k) x := fun k =>
    (contDiff_pi.1 hc.contDiff_velocity k).differentiable one_ne_zero x
  have h1 : ∀ j : Fin 3, partialDeriv j.succ (fun y => ρ y * f y * v y j) x
      = f x * partialDeriv j.succ (fun y => ρ y * v y j) x
        + ρ x * v x j * partialDeriv j.succ f x := by
    intro j
    rw [partialDeriv_mul (dρ.fun_mul df) (dv j), partialDeriv_mul dρ df,
      partialDeriv_mul dρ (dv j)]
    ring
  have he := hc.eq x
  simp only [divergence, Fin.sum_univ_three] at he
  simp only [divergence, materialDeriv, h1, partialDeriv_mul dρ df, Fin.sum_univ_three]
  linear_combination f x * he

/-! ### The first law -/

/-- **The balance of energy** of smooth fields that conserve mass and balance momentum is
`ρ De/Dt = ∑ σ_ij ∂_j v_i - ∂_j q_j + ρ r`. -/
theorem isEnergyBalanced_iff (hρ : ContDiff ℝ 1 ρ) (he : ContDiff ℝ 1 e) (hv : ContDiff ℝ 1 v)
    (hσ : ∀ i j, ContDiff ℝ 1 fun x => σ x i j) (hq : ContDiff ℝ 1 q) (hb : Continuous b)
    (hr : Continuous r) (hmass : IsMassConserved ρ v)
    (hmom : IsMomentumBalanced ρ v σ b) :
    IsEnergyBalanced ρ e v σ q b r
      ↔ ∀ x, ρ x * materialDeriv v e x
          = stressPower σ v x - divergence q x + ρ x * r x := by
  have hc := (isMassConserved_iff hρ hv).1 hmass
  have hm := (isMomentumBalanced_iff hρ hv hσ hb hmass).1 hmom
  have hvi : ∀ i, ContDiff ℝ 1 fun x => v x i := contDiff_pi.1 hv
  have hqi : ∀ i, ContDiff ℝ 1 fun x => q x i := contDiff_pi.1 hq
  have hk : ContDiff ℝ 1 fun x => ∑ i, v x i ^ 2 := ContDiff.sum fun i _ => (hvi i).pow 2
  have hE : ContDiff ℝ 1 fun x => ρ x * (e x + 1 / 2 * ∑ i, v x i ^ 2) :=
    hρ.mul (he.add (contDiff_const.mul hk))
  have hF : ContDiff ℝ 1 fun x (j : Fin 3) =>
      ρ x * (e x + 1 / 2 * ∑ i, v x i ^ 2) * v x j - ∑ i, v x i * σ x i j + q x j :=
    contDiff_pi.2 fun j =>
      ((hE.mul (hvi j)).sub (ContDiff.sum fun i _ => (hvi i).mul (hσ i j))).add (hqi j)
  have hS : Continuous fun x => ρ x * ∑ i, b x i * v x i + ρ x * r x :=
    (hρ.continuous.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hb).mul (hvi i).continuous)).add (hρ.continuous.mul hr)
  rw [IsEnergyBalanced, isBalanced_iff hE hF hS]
  refine forall_congr' fun x => ?_
  -- split into the internal energy, the kinetic energy and the heat flux
  have hi : ContDiff ℝ 1 fun x => ρ x * e x := hρ.mul he
  have hK : ContDiff ℝ 1 fun x => 1 / 2 * ρ x * ∑ i, v x i ^ 2 := (contDiff_const.mul hρ).mul hk
  have hKF : ∀ j : Fin 3, ContDiff ℝ 1 fun x =>
      1 / 2 * ρ x * (∑ i, v x i ^ 2) * v x j - ∑ i, v x i * σ x i j := fun j =>
    (hK.mul (hvi j)).sub (ContDiff.sum fun i _ => (hvi i).mul (hσ i j))
  have d : ∀ f : ScalarField, ContDiff ℝ 1 f → DifferentiableAt ℝ f x := fun f hf =>
    hf.differentiable one_ne_zero x
  have ht : partialDeriv 0 (fun y => ρ y * (e y + 1 / 2 * ∑ i, v y i ^ 2)) x
      = partialDeriv 0 (fun y => ρ y * e y) x
        + partialDeriv 0 (fun y => 1 / 2 * ρ y * ∑ i, v y i ^ 2) x := by
    rw [← partialDeriv_add (d _ hi) (d _ hK)]
    congr 1
    funext y
    ring
  have hs : divergence (fun y j => ρ y * (e y + 1 / 2 * ∑ i, v y i ^ 2) * v y j
        - ∑ i, v y i * σ y i j + q y j) x
      = divergence (fun y j => ρ y * e y * v y j) x
        + divergence (fun y j => 1 / 2 * ρ y * (∑ i, v y i ^ 2) * v y j - ∑ i, v y i * σ y i j) x
        + divergence q x := by
    simp only [divergence, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ContDiff ℝ 1 fun y => ρ y * e y * v y j := hi.mul (hvi j)
    rw [← partialDeriv_add (d _ h1) (d _ (hKF j)),
      ← partialDeriv_add ((d _ h1).fun_add (d _ (hKF j))) (d _ (hqi j))]
    congr 1
    funext y
    ring
  rw [ht, hs]
  have h1 := transport hc he x
  have h2 := energy_balance hc hm x
  unfold stressPower
  constructor
  · intro h
    linear_combination h - h1 - h2
  · intro h
    linear_combination h + h1 + h2

/-! ### The second law -/

theorem contDiff_entropyFlux (hρ : ContDiff ℝ 1 ρ) (hs : ContDiff ℝ 1 s) (hv : ContDiff ℝ 1 v)
    (hq : ContDiff ℝ 1 q) (hT : ContDiff ℝ 1 T) (hT0 : ∀ x, T x ≠ 0) :
    ContDiff ℝ 1 fun x j => ρ x * s x * v x j + q x j / T x :=
  contDiff_pi.2 fun j =>
    ((hρ.mul hs).mul (contDiff_pi.1 hv j)).add ((contDiff_pi.1 hq j).div hT hT0)

/-- **The second law** of smooth fields is `∂_t (ρ s) + ∂_j (ρ s v_j + q_j / T) ≥ ρ r / T` at every
event. -/
theorem isSecondLaw_iff (hρ : ContDiff ℝ 1 ρ) (hs : ContDiff ℝ 1 s) (hv : ContDiff ℝ 1 v)
    (hq : ContDiff ℝ 1 q) (hT : ContDiff ℝ 1 T) (hT0 : ∀ x, T x ≠ 0) (hr : Continuous r) :
    IsSecondLaw ρ s v q T r
      ↔ ∀ x, ρ x * r x / T x ≤ partialDeriv 0 (fun y => ρ y * s y) x
          + divergence (fun y j => ρ y * s y * v y j + q y j / T y) x :=
  isSuperbalanced_iff (hρ.mul hs) (contDiff_entropyFlux hρ hs hv hq hT hT0)
    ((hρ.continuous.mul hr).div hT.continuous hT0)

/-- With conservation of mass, the excess of the entropy balance is the entropy production
`ρ Ds/Dt + ∂_j (q_j / T) - ρ r / T`. -/
theorem entropy_balance_eq (hc : SolvesContinuity ρ v) (hs : ContDiff ℝ 1 s)
    (hq : ContDiff ℝ 1 q) (hT : ContDiff ℝ 1 T) (hT0 : ∀ x, T x ≠ 0) (x : Event) :
    partialDeriv 0 (fun y => ρ y * s y) x
        + divergence (fun y j => ρ y * s y * v y j + q y j / T y) x - ρ x * r x / T x
      = entropyProduction ρ s v q T r x := by
  have h : divergence (fun y j => ρ y * s y * v y j + q y j / T y) x
      = divergence (fun y j => ρ y * s y * v y j) x + divergence (fun y j => q y j / T y) x := by
    simp only [divergence, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => partialDeriv_add ?_ ?_
    · exact ((hc.contDiff_density.mul hs).mul
        (contDiff_pi.1 hc.contDiff_velocity j)).differentiable one_ne_zero x
    · exact ((contDiff_pi.1 hq j).div hT hT0).differentiable one_ne_zero x
  rw [h, entropyProduction, ← transport hc hs x]
  ring

/-- **The second law with conservation of mass**: the entropy production
`ρ Ds/Dt + ∂_j (q_j / T) - ρ r / T` is nowhere negative. -/
theorem isSecondLaw_iff_entropyProduction_nonneg (hρ : ContDiff ℝ 1 ρ) (hs : ContDiff ℝ 1 s)
    (hv : ContDiff ℝ 1 v) (hq : ContDiff ℝ 1 q) (hT : ContDiff ℝ 1 T) (hT0 : ∀ x, T x ≠ 0)
    (hr : Continuous r) (hmass : IsMassConserved ρ v) :
    IsSecondLaw ρ s v q T r ↔ ∀ x, 0 ≤ entropyProduction ρ s v q T r x := by
  have hc := (isMassConserved_iff hρ hv).1 hmass
  rw [isSecondLaw_iff hρ hs hv hq hT hT0 hr]
  refine forall_congr' fun x => ?_
  rw [← entropy_balance_eq hc hs hq hT hT0, sub_nonneg]

/-- The product rule for `∂_j (q_j / T)`. -/
theorem divergence_div (hq : ContDiff ℝ 1 q) (hT : ContDiff ℝ 1 T) (x : Event) (hT0 : T x ≠ 0) :
    divergence (fun y j => q y j / T y) x
      = divergence q x / T x - (∑ j, q x j * spatialGradient T x j) / T x ^ 2 := by
  have h : ∀ j : Fin 3, partialDeriv j.succ (fun y => q y j / T y) x
      = partialDeriv j.succ (fun y => q y j) x / T x
        - q x j * spatialGradient T x j / T x ^ 2 := by
    intro j
    have hqj := ((contDiff_pi.1 hq j).differentiable one_ne_zero x).hasFDerivAt
    have hT' := (hT.differentiable one_ne_zero x).hasFDerivAt
    have hd := hqj.mul ((hasDerivAt_inv hT0).comp_hasFDerivAt x hT')
    have e : (fun y => q y j / T y) = fun y => q y j * (Inv.inv ∘ T) y := by
      funext y
      rw [div_eq_mul_inv, Function.comp_apply]
    unfold spatialGradient partialDeriv
    rw [e]
    erw [hd.fderiv]
    simp
    field_simp
    ring
  simp only [divergence, h, Finset.sum_sub_distrib, Finset.sum_div]

/-- **The supply eliminated**: if the balance of energy holds at an event, then `T` times the
entropy production is `ρ (T Ds/Dt - De/Dt) + ∑ σ_ij ∂_j v_i - q · ∇T / T`. -/
theorem temperature_mul_entropyProduction (hq : ContDiff ℝ 1 q) (hT : ContDiff ℝ 1 T)
    (x : Event) (hT0 : T x ≠ 0)
    (henergy : ρ x * materialDeriv v e x = stressPower σ v x - divergence q x + ρ x * r x) :
    T x * entropyProduction ρ s v q T r x
      = ρ x * (T x * materialDeriv v s x - materialDeriv v e x) + stressPower σ v x
        - (∑ j, q x j * spatialGradient T x j) / T x := by
  rw [entropyProduction, divergence_div hq hT x hT0]
  field_simp
  linear_combination T x * henergy

/-- **Clausius–Duhem inequality**: for smooth fields that conserve mass and balance momentum and
energy, the second law holds if and only if
`ρ (T Ds/Dt - De/Dt) + ∑ σ_ij ∂_j v_i - q · ∇T / T ≥ 0` at every event. The body force and the
heat supply do not appear. -/
theorem isSecondLaw_iff_clausiusDuhem (hρ : ContDiff ℝ 1 ρ) (he : ContDiff ℝ 1 e)
    (hs : ContDiff ℝ 1 s) (hv : ContDiff ℝ 1 v) (hσ : ∀ i j, ContDiff ℝ 1 fun x => σ x i j)
    (hq : ContDiff ℝ 1 q) (hT : ContDiff ℝ 1 T) (hT0 : ∀ x, 0 < T x) (hb : Continuous b)
    (hr : Continuous r) (hmass : IsMassConserved ρ v) (hmom : IsMomentumBalanced ρ v σ b)
    (henergy : IsEnergyBalanced ρ e v σ q b r) :
    IsSecondLaw ρ s v q T r
      ↔ ∀ x, 0 ≤ ρ x * (T x * materialDeriv v s x - materialDeriv v e x) + stressPower σ v x
          - (∑ j, q x j * spatialGradient T x j) / T x := by
  have hen := (isEnergyBalanced_iff hρ he hv hσ hq hb hr hmass hmom).1 henergy
  rw [isSecondLaw_iff_entropyProduction_nonneg hρ hs hv hq hT (fun x => (hT0 x).ne') hr hmass]
  refine forall_congr' fun x => ?_
  rw [← temperature_mul_entropyProduction hq hT x (hT0 x).ne' (hen x)]
  exact (mul_nonneg_iff_of_pos_left (hT0 x)).symm

end PhysicsMath.ContinuumMechanics.Thermodynamics
