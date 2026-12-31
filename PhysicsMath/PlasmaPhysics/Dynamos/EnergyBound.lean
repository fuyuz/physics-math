module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.Mathematics.CrossCurl
public import PhysicsMath.Mathematics.CrossProductCalculus
public import PhysicsMath.Mathematics.PeriodBoxDeriv
public import PhysicsMath.Mathematics.PeriodicPoincare
public import PhysicsMath.PlasmaPhysics.Dynamos.Induction
public import PhysicsMath.PlasmaPhysics.Dynamos.MeanField

/-!
# A slow flow is no dynamo

In a periodic cell with the periods `Gᵢ`, the energy `E = ∫ B²/2` of a magnetic field with mean
zero obeys `dE/dt ≤ 2 (S - ηκ) E`, where `S` bounds the rate at which the flow stretches, `η` is
the magnetic diffusivity and `κ = 2/∑ Gᵢ²` comes from Poincaré's inequality. A flow with
`S < ηκ` cannot sustain a field: a dynamo needs a magnetic Reynolds number above a bound
(Backus).

## Physical assumptions
The equation describes a system (`SolvesResistiveInduction`); it is not a postulate.
- The velocity is given (kinematic dynamo), periodic and incompressible.
- The magnetic field is periodic, has no divergence, and has no mean over the cell at the start
  (a constant field through the cell is not produced by currents in it).
- The bound `S` on the stretching: `wᵢ wⱼ ∂ⱼvᵢ ≤ S |w|²` for all vectors `w`, everywhere.

## Main definitions
- `magneticEnergy`, `magneticDissipation`, `IsPeriodicDynamoField`

## Main results
- `IsPeriodicDynamoField.hasDerivAt_magneticEnergy`: stretching against dissipation
- `IsPeriodicDynamoField.magneticEnergy_le_exp`: `E(t) ≤ E(0) e^{2(S - ηκ)t}`
- `IsPeriodicDynamoField.tendsto_magneticEnergy`: no dynamo for `S < ηκ`
- `tendsto_magneticEnergy_meanField_zero`: without the effect α the mean field decays

## Not covered
Flows in a bounded body with vacuum outside, compressible flows, the sharp constant `κ`
(it is `(2π/G)²` on a cube), and Cowling's theorem on axisymmetric fields.

## References
- G. Backus, *A class of self-sustaining dissipative spherical dynamos*, Ann. Phys. **4**, 372
  (1958)
-/

@[expose] public section

open MeasureTheory Set Real Filter Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff Topology

namespace PhysicsMath.PlasmaPhysics

variable {η S : ℝ} {G : Fin 3 → ℝ} {v B : VectorField}

/-- The magnetic energy `∫ B²/2` of a periodic cell at the time `t` (with `μ₀ = 1`). -/
noncomputable def magneticEnergy (G : Fin 3 → ℝ) (B : VectorField) (t : ℝ) : ℝ :=
  ∫ y in periodBox G, ∑ i, B (event t y) i ^ 2 / 2

/-- The integral `∫ |∇B|²` over a periodic cell at the time `t`. -/
noncomputable def magneticDissipation (G : Fin 3 → ℝ) (B : VectorField) (t : ℝ) : ℝ :=
  ∫ y in periodBox G, ∑ i, ∑ j : Fin 3, partialDeriv j.succ (fun x => B x i) (event t y) ^ 2

/-- A magnetic field `B` in the incompressible flow `v`, both periodic in space with the periods
`Gᵢ`, with the magnetic diffusivity `η`, and no mean field through the cell at the time `0`. -/
structure IsPeriodicDynamoField (η : ℝ) (G : Fin 3 → ℝ) (v B : VectorField) : Prop where
  solves : SolvesResistiveInduction η v B
  period_pos : ∀ i, 0 < G i
  periodic_velocity : ∀ t, IsBoxPeriodic G fun y => v (event t y)
  periodic_field : ∀ t, IsBoxPeriodic G fun y => B (event t y)
  incompressible : ∀ x, spatialDiv v x = 0
  div_field : ∀ x, spatialDiv B x = 0
  mean_zero : ∀ i, ∫ y in periodBox G, B (event 0 y) i = 0

/-! ### A field at a fixed time -/

private theorem hasFDerivAt_eventSpace (t : ℝ) (y : Fin 3 → ℝ) :
    HasFDerivAt (event t)
      (ContinuousLinearMap.pi (Fin.cons (α := fun _ => (Fin 3 → ℝ) →L[ℝ] ℝ) 0
        fun i => ContinuousLinearMap.proj i)) y := by
  refine hasFDerivAt_pi.2 fun κ => Fin.cases ?_ (fun i => ?_) κ
  · simpa only [event_zero, Fin.cons_zero] using hasFDerivAt_const t y
  · simpa only [event_succ, Fin.cons_succ, ContinuousLinearMap.proj] using
      hasFDerivAt_apply (𝕜 := ℝ) i y

private theorem contDiff_slice {n : ℕ∞ω} {f : ScalarField} (hf : ContDiff ℝ n f) (t : ℝ) :
    ContDiff ℝ n fun y => f (event t y) :=
  hf.comp ((contDiff_event (n := n)).comp (contDiff_const.prodMk contDiff_id))

private theorem partialDeriv_slice {f : ScalarField} (hf : ContDiff ℝ 1 f) (t : ℝ)
    (y : Fin 3 → ℝ) (j : Fin 3) :
    partialDeriv j (fun y => f (event t y)) y = partialDeriv j.succ f (event t y) := by
  have h := (hf.differentiable one_ne_zero (event t y)).hasFDerivAt.comp y
    (hasFDerivAt_eventSpace t y)
  rw [partialDeriv, partialDeriv, show (fun y => f (event t y)) = f ∘ event t from rfl,
    h.fderiv, ContinuousLinearMap.comp_apply]
  congr 1
  funext κ
  refine Fin.cases ?_ (fun i => ?_) κ
  · simp [(Fin.succ_ne_zero j).symm]
  · simp [Pi.single_apply]

/-- Integration by parts over the cell for fields at a fixed time. -/
private theorem setIntegral_slice_mul_partialDeriv (hG : ∀ i, 0 < G i) {f g : ScalarField}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (t : ℝ)
    (pf : IsBoxPeriodic G fun y => f (event t y))
    (pg : IsBoxPeriodic G fun y => g (event t y)) (j : Fin 3) :
    ∫ y in periodBox G, f (event t y) * partialDeriv j.succ g (event t y)
      = -∫ y in periodBox G, g (event t y) * partialDeriv j.succ f (event t y) := by
  have key := setIntegral_periodBox_mul_fderiv hG (contDiff_slice hf t) (contDiff_slice hg t)
    pf pg (Pi.single j 1)
  simp only [← partialDeriv_slice hf, ← partialDeriv_slice hg]
  exact key

/-- A periodic derivative has no integral over the cell. -/
private theorem setIntegral_slice_partialDeriv (hG : ∀ i, 0 < G i) {f : ScalarField}
    (hf : ContDiff ℝ 1 f) (t : ℝ) (pf : IsBoxPeriodic G fun y => f (event t y)) (j : Fin 3) :
    ∫ y in periodBox G, partialDeriv j.succ f (event t y) = 0 := by
  have key := setIntegral_periodBox_fderiv hG (contDiff_slice hf t) pf (Pi.single j 1)
  simp only [← partialDeriv_slice hf]
  exact key

private theorem integrable_slice {f : ScalarField} (hf : Continuous f) (t : ℝ) :
    IntegrableOn (fun y => f (event t y)) (periodBox G) :=
  integrableOn_periodBox (hf.comp (continuous_const.event continuous_id))

private theorem hasDerivAt_time {f : ScalarField} (hf : ContDiff ℝ 1 f) (y : Fin 3 → ℝ)
    (t : ℝ) : HasDerivAt (fun s => f (event s y)) (partialDeriv 0 f (event t y)) t :=
  (hf.differentiable one_ne_zero (event t y)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_event_time y t)

/-! ### The balance of the energy -/

namespace IsPeriodicDynamoField

variable (H : IsPeriodicDynamoField η G v B)

include H

private theorem contDiff_B (i : Fin 3) : ContDiff ℝ 2 fun x => B x i :=
  contDiff_pi.1 H.solves.contDiff_field i

private theorem contDiff_v (i : Fin 3) : ContDiff ℝ 1 fun x => v x i :=
  contDiff_pi.1 H.solves.contDiff_velocity i

private theorem periodic_B (t : ℝ) (i : Fin 3) : IsBoxPeriodic G fun y => B (event t y) i :=
  fun j y => congrFun (H.periodic_field t j y) i

private theorem periodic_v (t : ℝ) (i : Fin 3) : IsBoxPeriodic G fun y => v (event t y) i :=
  fun j y => congrFun (H.periodic_velocity t j y) i

private theorem periodic_dB (t : ℝ) (i j : Fin 3) :
    IsBoxPeriodic G fun y => partialDeriv j.succ (fun x => B x i) (event t y) := by
  have hB : ContDiff ℝ 1 fun x => B x i := (H.contDiff_B i).of_le one_le_two
  intro k y
  simp only [← partialDeriv_slice hB]
  have e : (fun z => B (event t (z + Pi.single k (G k))) i) = fun z => B (event t z) i :=
    funext fun z => H.periodic_B t i k z
  have s : ∀ z : Fin 3 → ℝ, partialDeriv j (fun z => B (event t (z + Pi.single k (G k))) i) z
      = partialDeriv j (fun z => B (event t z) i) (z + Pi.single k (G k)) := by
    intro z
    simp only [partialDeriv, fderiv_comp_add_right (f := fun w => B (event t w) i)]
  rw [← s, e]

private theorem contDiff_dB (i j : Fin 3) :
    ContDiff ℝ 1 (partialDeriv j.succ fun x => B x i) :=
  contDiff_partialDeriv (n := 1) (H.contDiff_B i)

/-- **The mean field through the cell stays zero.** -/
theorem setIntegral_field (t : ℝ) (i : Fin 3) : ∫ y in periodBox G, B (event t y) i = 0 := by
  have hB : ∀ i, ContDiff ℝ 1 fun x => B x i := fun i => (H.contDiff_B i).of_le one_le_two
  set F : VectorField := fun x => v x ⨯₃ B x with hF
  have cF : ContDiff ℝ 1 F :=
    H.solves.contDiff_velocity.crossProduct (H.solves.contDiff_field.of_le one_le_two)
  have pF : ∀ t k, IsBoxPeriodic G fun y => F (event t y) k := fun t k j y => by
    simp only [hF, H.periodic_velocity t j y, H.periodic_field t j y]
  have dF : ∀ t (k : Fin 3) (κ : Fin 4), IntegrableOn
      (fun y => partialDeriv κ (fun x => F x k) (event t y)) (periodBox G) := fun t k κ =>
    integrable_slice (continuous_partialDeriv (contDiff_pi.1 cF k)) t
  have z : ∀ t (k : Fin 3) (κ : Fin 4), κ ≠ 0 →
      ∫ y in periodBox G, partialDeriv κ (fun x => F x k) (event t y) = 0 := by
    intro t k κ hκ
    obtain ⟨l, rfl⟩ := Fin.exists_succ_eq.2 hκ
    exact setIntegral_slice_partialDeriv H.period_pos (contDiff_pi.1 cF k) t (pF t k) l
  have curl0 : ∀ t i, IntegrableOn (fun y => spatialCurl F (event t y) i) (periodBox G) ∧
      ∫ y in periodBox G, spatialCurl F (event t y) i = 0 := by
    intro t i
    have sub : ∀ (k l : Fin 3) (κ μ : Fin 4), κ ≠ 0 → μ ≠ 0 →
        IntegrableOn (fun y => partialDeriv κ (fun x => F x k) (event t y)
          - partialDeriv μ (fun x => F x l) (event t y)) (periodBox G) ∧
        ∫ y in periodBox G, (partialDeriv κ (fun x => F x k) (event t y)
          - partialDeriv μ (fun x => F x l) (event t y)) = 0 := fun k l κ μ hκ hμ =>
      ⟨(dF t k κ).sub (dF t l μ), by
        rw [integral_sub (dF t k κ) (dF t l μ), z t k κ hκ, z t l μ hμ, sub_zero]⟩
    fin_cases i
    exacts [sub 2 1 2 3 (by decide) (by decide), sub 0 2 3 1 (by decide) (by decide),
      sub 1 0 1 2 (by decide) (by decide)]
  have d : ∀ t, HasDerivAt (fun s => ∫ y in periodBox G, B (event s y) i) 0 t := by
    intro t
    have der := hasDerivAt_setIntegral_periodBox (G := G)
      (F := fun s y => B (event s y) i)
      (F' := fun s y => partialDeriv 0 (fun x => B x i) (event s y))
      ((hB i).continuous.comp (continuous_fst.event continuous_snd))
      (by exact (continuous_partialDeriv (hB i)).comp (continuous_fst.event continuous_snd) :
        Continuous fun p : ℝ × (Fin 3 → ℝ) =>
          partialDeriv 0 (fun x => B x i) (event p.1 p.2))
      (fun s y => hasDerivAt_time (hB i) y s) t
    refine der.congr_deriv ?_
    have lap : IntegrableOn (fun y => spatialLaplacian (fun x => B x i) (event t y))
        (periodBox G) := by
      refine integrable_finsetSum _ fun j _ => ?_
      exact integrable_slice (continuous_partialDeriv (H.contDiff_dB i j)) t
    have lap0 : ∫ y in periodBox G, spatialLaplacian (fun x => B x i) (event t y) = 0 := by
      simp only [spatialLaplacian]
      rw [integral_finsetSum]
      · exact Finset.sum_eq_zero fun j _ => setIntegral_slice_partialDeriv H.period_pos
          (H.contDiff_dB i j) t (H.periodic_dB t i j) j
      · exact fun j _ => integrable_slice (continuous_partialDeriv (H.contDiff_dB i j)) t
    simp only [H.solves.eq]
    rw [integral_add (curl0 t i).1 (lap.const_mul η), integral_const_mul, (curl0 t i).2, lap0,
      mul_zero, add_zero]
  have key := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv)
    t 0
  exact key.trans (H.mean_zero i)

/-- The transport term `vⱼ Bᵢ ∂ⱼBᵢ` has no integral, because the flow is incompressible. -/
private theorem setIntegral_transport (t : ℝ) :
    ∫ y in periodBox G, ∑ i, ∑ j : Fin 3, v (event t y) j
      * (B (event t y) i * partialDeriv j.succ (fun x => B x i) (event t y)) = 0 := by
  have hB : ∀ i, ContDiff ℝ 1 fun x => B x i := fun i => (H.contDiff_B i).of_le one_le_two
  set Y : ScalarField := fun x => ∑ i, ∑ j : Fin 3,
    v x j * (B x i * partialDeriv j.succ (fun x => B x i) x) with hY
  change ∫ y in periodBox G, Y (event t y) = 0
  set e : ScalarField := fun x => ∑ i, B x i ^ 2 / 2 with he
  have ce : ContDiff ℝ 1 e := ContDiff.sum fun i _ => ((hB i).pow 2).div_const 2
  have pe : IsBoxPeriodic G fun y => e (event t y) := fun j y => by
    simp only [he, H.periodic_field t j y]
  have de : ∀ x (j : Fin 3), partialDeriv j.succ e x
      = ∑ i, B x i * partialDeriv j.succ (fun x => B x i) x := by
    intro x j
    have h : HasFDerivAt e (∑ i, B x i • fderiv ℝ (fun x => B x i) x) x := by
      refine HasFDerivAt.fun_sum fun i _ => ?_
      have d := ((hB i).differentiable one_ne_zero x).hasFDerivAt
      have m := (d.fun_mul d).const_mul (2 : ℝ)⁻¹
      have f : (fun y => B y i ^ 2 / 2) = fun y => 2⁻¹ * (B y i * B y i) := by
        funext y
        ring
      rw [f]
      refine m.congr_fderiv ?_
      rw [← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [partialDeriv, h.fderiv, _root_.sum_apply]
    rfl
  have part : ∀ j : Fin 3, ∫ y in periodBox G, v (event t y) j
        * partialDeriv j.succ e (event t y)
      = -∫ y in periodBox G, e (event t y)
        * partialDeriv j.succ (fun x => v x j) (event t y) := fun j =>
    setIntegral_slice_mul_partialDeriv H.period_pos (H.contDiff_v j) ce t (H.periodic_v t j)
      pe j
  have iv : ∀ j : Fin 3, IntegrableOn
      (fun y => v (event t y) j * partialDeriv j.succ e (event t y)) (periodBox G) := fun j =>
    integrable_slice (f := fun x => v x j * partialDeriv j.succ e x)
      ((H.contDiff_v j).continuous.mul (continuous_partialDeriv ce)) t
  have iw : ∀ j : Fin 3, IntegrableOn
      (fun y => e (event t y) * partialDeriv j.succ (fun x => v x j) (event t y))
      (periodBox G) := fun j =>
    integrable_slice (f := fun x => e x * partialDeriv j.succ (fun x => v x j) x)
      (ce.continuous.mul (continuous_partialDeriv (H.contDiff_v j))) t
  have eY : ∀ x, Y x = ∑ j : Fin 3, v x j * partialDeriv j.succ e x := fun x => by
    simp only [hY, de, Finset.mul_sum]
    exact Finset.sum_comm
  have sum0 : ∀ x : Event, ∑ j : Fin 3, e x * partialDeriv j.succ (fun x => v x j) x = 0 := by
    intro x
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right _ (H.incompressible x)
  simp only [eY]
  rw [integral_finsetSum _ fun j _ => iv j]
  simp only [part]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ fun j _ => iw j]
  simp only [sum0, integral_zero, neg_zero]

/-- Diffusion: `∫ Bᵢ ΔBᵢ = -∫ |∇B|²`. -/
private theorem setIntegral_diffusion (t : ℝ) :
    ∫ y in periodBox G, ∑ i, B (event t y) i * spatialLaplacian (fun x => B x i) (event t y)
      = -magneticDissipation G B t := by
  have hB : ∀ i, ContDiff ℝ 1 fun x => B x i := fun i => (H.contDiff_B i).of_le one_le_two
  set Z : ScalarField := fun x => ∑ i, B x i * spatialLaplacian (fun x => B x i) x with hZ
  change ∫ y in periodBox G, Z (event t y) = _
  have i1 : ∀ i j : Fin 3, IntegrableOn (fun y => B (event t y) i
      * partialDeriv j.succ (partialDeriv j.succ fun x => B x i) (event t y)) (periodBox G) :=
    fun i j => integrable_slice
      (f := fun x => B x i * partialDeriv j.succ (partialDeriv j.succ fun x => B x i) x)
      ((hB i).continuous.mul (continuous_partialDeriv (H.contDiff_dB i j))) t
  have i2 : ∀ i j : Fin 3, IntegrableOn (fun y => partialDeriv j.succ (fun x => B x i)
      (event t y) ^ 2) (periodBox G) := fun i j => integrable_slice
    (f := fun x => partialDeriv j.succ (fun x => B x i) x ^ 2)
    ((H.contDiff_dB i j).continuous.pow 2) t
  have part : ∀ i j : Fin 3, ∫ y in periodBox G, B (event t y) i
        * partialDeriv j.succ (partialDeriv j.succ fun x => B x i) (event t y)
      = -∫ y in periodBox G, partialDeriv j.succ (fun x => B x i) (event t y) ^ 2 := by
    intro i j
    simp only [sq]
    exact setIntegral_slice_mul_partialDeriv H.period_pos (hB i) (H.contDiff_dB i j) t
      (H.periodic_B t i) (H.periodic_dB t i j) j
  simp only [hZ, spatialLaplacian, Finset.mul_sum, magneticDissipation]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i1 i j,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => i2 i j,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => i1 i j, integral_finsetSum _ fun j _ => i2 i j,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => part i j

/-- **The balance of the magnetic energy**: stretching by the flow against dissipation,
`dE/dt = ∫ Bᵢ Bⱼ ∂ⱼvᵢ - η ∫ |∇B|²`. -/
theorem hasDerivAt_magneticEnergy (t : ℝ) :
    HasDerivAt (magneticEnergy G B)
      ((∫ y in periodBox G, ∑ i, ∑ j : Fin 3, B (event t y) i * B (event t y) j
          * partialDeriv j.succ (fun x => v x i) (event t y))
        - η * magneticDissipation G B t) t := by
  have hB : ∀ i, ContDiff ℝ 1 fun x => B x i := fun i => (H.contDiff_B i).of_le one_le_two
  have cB : Continuous fun p : ℝ × (Fin 3 → ℝ) => event p.1 p.2 :=
    continuous_fst.event continuous_snd
  have der := hasDerivAt_setIntegral_periodBox (G := G)
    (F := fun s y => ∑ i, B (event s y) i ^ 2 / 2)
    (F' := fun s y => ∑ i, B (event s y) i * partialDeriv 0 (fun x => B x i) (event s y))
    (continuous_finsetSum _ fun i _ => (((hB i).continuous.comp cB).pow 2).div_const 2)
    (continuous_finsetSum _ fun i _ =>
      ((hB i).continuous.comp cB).mul ((continuous_partialDeriv (hB i)).comp cB))
    (fun s y => HasDerivAt.fun_sum fun i _ => by
      refine (((hasDerivAt_time (hB i) y s).fun_pow 2).div_const 2).congr_deriv ?_
      push_cast
      ring) t
  refine der.congr_deriv ?_
  -- the three parts of `B · ∂_t B`
  set X : ScalarField := fun x => ∑ i, ∑ j : Fin 3,
    B x i * B x j * partialDeriv j.succ (fun x => v x i) x with hX
  set Y : ScalarField := fun x => ∑ i, ∑ j : Fin 3,
    v x j * (B x i * partialDeriv j.succ (fun x => B x i) x) with hY
  set Z : ScalarField := fun x => ∑ i, B x i * spatialLaplacian (fun x => B x i) x with hZ
  have split : ∀ x, ∑ i, B x i * partialDeriv 0 (fun x => B x i) x = X x - Y x + η * Z x := by
    intro x
    have curl := spatialCurl_cross (a := v) (b := B) (x := x)
      (H.solves.contDiff_velocity.differentiable one_ne_zero x)
      (H.solves.contDiff_field.differentiable two_ne_zero x)
    rw [H.div_field, H.incompressible, zero_smul, zero_smul, sub_zero, zero_add] at curl
    simp only [H.solves.eq, curl, hX, hY, hZ, Pi.sub_apply, convectiveDeriv, Fin.sum_univ_three]
    ring
  have cX : Continuous X := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((hB i).continuous.mul (hB j).continuous).mul (continuous_partialDeriv (H.contDiff_v i))
  have cY : Continuous Y := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (H.contDiff_v j).continuous.mul ((hB i).continuous.mul (continuous_partialDeriv (hB i)))
  have cZ : Continuous Z := continuous_finsetSum _ fun i _ => (hB i).continuous.mul
    (continuous_finsetSum _ fun j _ => continuous_partialDeriv (H.contDiff_dB i j))
  have Y0 : ∫ y in periodBox G, Y (event t y) = 0 := H.setIntegral_transport t
  have Z0 : ∫ y in periodBox G, Z (event t y) = -magneticDissipation G B t :=
    H.setIntegral_diffusion t
  have iX : IntegrableOn (fun y => X (event t y)) (periodBox G) := integrable_slice cX t
  have iY : IntegrableOn (fun y => Y (event t y)) (periodBox G) := integrable_slice cY t
  have iZ : IntegrableOn (fun y => Z (event t y)) (periodBox G) := integrable_slice cZ t
  have iXY : IntegrableOn (fun y => X (event t y) - Y (event t y)) (periodBox G) := iX.sub iY
  simp only [split]
  rw [integral_add iXY (iZ.const_mul η), integral_sub iX iY, integral_const_mul, Y0, Z0,
    sub_zero, mul_neg, ← sub_eq_add_neg]

/-- Poincaré's inequality for the field: `2κ E ≤ ∫ |∇B|²` with `κ = 2/∑ Gᵢ²`. -/
theorem magneticEnergy_le_dissipation (t : ℝ) :
    4 / (∑ i, G i ^ 2) * magneticEnergy G B t ≤ magneticDissipation G B t := by
  have hB : ∀ i, ContDiff ℝ 1 fun x => B x i := fun i => (H.contDiff_B i).of_le one_le_two
  have Gpos : 0 < ∑ i, G i ^ 2 :=
    Finset.sum_pos (fun i _ => pow_pos (H.period_pos i) 2) Finset.univ_nonempty
  have i1 : ∀ i : Fin 3, IntegrableOn (fun y => B (event t y) i ^ 2) (periodBox G) := fun i =>
    integrable_slice (f := fun x => B x i ^ 2) ((hB i).continuous.pow 2) t
  have i2 : ∀ i : Fin 3, IntegrableOn
      (fun y => ∑ j : Fin 3, partialDeriv j.succ (fun x => B x i) (event t y) ^ 2)
      (periodBox G) := fun i => integrable_finsetSum _ fun j _ => integrable_slice
    (f := fun x => partialDeriv j.succ (fun x => B x i) x ^ 2)
    ((H.contDiff_dB i j).continuous.pow 2) t
  have P : ∀ i, 2 * ∫ y in periodBox G, B (event t y) i ^ 2
      ≤ (∑ i, G i ^ 2) * ∫ y in periodBox G,
          ∑ j : Fin 3, partialDeriv j.succ (fun x => B x i) (event t y) ^ 2 := by
    intro i
    have := two_mul_setIntegral_periodBox_sq_le H.period_pos (contDiff_slice (hB i) t)
      (H.periodic_B t i) (H.setIntegral_field t i)
    simpa only [partialDeriv_slice (hB i)] using this
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => P i
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← integral_finsetSum _ fun i _ => i1 i,
    ← integral_finsetSum _ fun i _ => i2 i] at sum
  have e : magneticEnergy G B t = (∫ y in periodBox G, ∑ i, B (event t y) i ^ 2) / 2 := by
    rw [magneticEnergy, ← integral_div]
    simp only [Finset.sum_div]
  rw [e, div_mul_eq_mul_div, div_le_iff₀ Gpos, magneticDissipation]
  linear_combination sum

/-- **The bound on the energy**: `E(t) ≤ E(0) e^{2(S - ηκ)t}` with `κ = 2/∑ Gᵢ²`, if the flow
stretches at most at the rate `S`. -/
theorem magneticEnergy_le_exp (hη : 0 ≤ η)
    (hS : ∀ x (w : Fin 3 → ℝ), ∑ i, ∑ j : Fin 3, w i * w j
      * partialDeriv j.succ (fun x => v x i) x ≤ S * ∑ i, w i ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    magneticEnergy G B t
      ≤ magneticEnergy G B 0 * exp (2 * (S - η * (2 / ∑ i, G i ^ 2)) * t) := by
  have hB : ∀ i, ContDiff ℝ 1 fun x => B x i := fun i => (H.contDiff_B i).of_le one_le_two
  set r := 2 * (S - η * (2 / ∑ i, G i ^ 2)) with hr
  have le : ∀ s, ∃ E' ≤ r * magneticEnergy G B s, HasDerivAt (magneticEnergy G B) E' s := by
    intro s
    refine ⟨_, ?_, H.hasDerivAt_magneticEnergy s⟩
    have i1 : IntegrableOn (fun y => ∑ i, ∑ j : Fin 3, B (event s y) i * B (event s y) j
        * partialDeriv j.succ (fun x => v x i) (event s y)) (periodBox G) :=
      integrable_slice (f := fun x => ∑ i, ∑ j : Fin 3,
          B x i * B x j * partialDeriv j.succ (fun x => v x i) x)
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((hB i).continuous.mul (hB j).continuous).mul
            (continuous_partialDeriv (H.contDiff_v i))) s
    have i2 : IntegrableOn (fun y => 2 * S * ∑ i, B (event s y) i ^ 2 / 2) (periodBox G) :=
      integrable_slice (f := fun x => 2 * S * ∑ i, B x i ^ 2 / 2)
        (continuous_const.mul (continuous_finsetSum _ fun i _ =>
          ((hB i).continuous.pow 2).div_const 2)) s
    have stretch := setIntegral_mono i1 i2 fun y => by
      refine (hS (event s y) (B (event s y))).trans_eq ?_
      rw [← Finset.sum_div]
      ring
    rw [integral_const_mul, ← magneticEnergy] at stretch
    have diss := mul_le_mul_of_nonneg_left (H.magneticEnergy_le_dissipation s) hη
    have e : r * magneticEnergy G B s = 2 * S * magneticEnergy G B s
        - η * (4 / (∑ i, G i ^ 2) * magneticEnergy G B s) := by
      rw [hr]
      ring
    rw [e]
    exact sub_le_sub stretch diss
  choose E' hle hd using le
  have d : ∀ s, HasDerivAt (fun s => magneticEnergy G B s * exp (-(r * s)))
      ((E' s - r * magneticEnergy G B s) * exp (-(r * s))) s := fun s => by
    refine ((hd s).mul ((hasDerivAt_id' s).const_mul r).fun_neg.exp).congr_deriv ?_
    ring
  have anti := antitone_of_hasDerivAt_nonpos d fun s =>
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hle s)) (exp_pos _).le
  have key := anti ht
  simp only [mul_zero, neg_zero, exp_zero, mul_one] at key
  rwa [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at key

/-- **A slow flow is no dynamo**: if `S < ηκ` the magnetic energy decays to zero. -/
theorem tendsto_magneticEnergy (hη : 0 ≤ η)
    (hS : ∀ x (w : Fin 3 → ℝ), ∑ i, ∑ j : Fin 3, w i * w j
      * partialDeriv j.succ (fun x => v x i) x ≤ S * ∑ i, w i ^ 2)
    (hslow : S < η * (2 / ∑ i, G i ^ 2)) : Tendsto (magneticEnergy G B) atTop (𝓝 0) := by
  have bound : Tendsto (fun t => magneticEnergy G B 0
      * exp (2 * (S - η * (2 / ∑ i, G i ^ 2)) * t)) atTop (𝓝 0) := by
    have := tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (r := 2 * (S - η * (2 / ∑ i, G i ^ 2))) (by linarith))
    simpa using this.const_mul (magneticEnergy G B 0)
  refine squeeze_zero' (Eventually.of_forall fun t => ?_) ?_ bound
  · exact integral_nonneg fun y => Finset.sum_nonneg fun i _ => by positivity
  · filter_upwards [eventually_ge_atTop 0] with t ht
    exact H.magneticEnergy_le_exp hη hS ht

end IsPeriodicDynamoField

/-- **Without the effect α the mean field decays**: a periodic, divergence-free solution of the
equation of the mean field with `α = 0` and mean zero loses all its energy. -/
theorem tendsto_magneticEnergy_meanField_zero (hη : 0 < η) (hG : ∀ i, 0 < G i)
    (h : SolvesMeanField 0 η B) (hp : ∀ t, IsBoxPeriodic G fun y => B (event t y))
    (hdiv : ∀ x, spatialDiv B x = 0) (hmean : ∀ i, ∫ y in periodBox G, B (event 0 y) i = 0) :
    Tendsto (magneticEnergy G B) atTop (𝓝 0) := by
  have solves : SolvesResistiveInduction η (fun _ => 0) B := by
    refine ⟨contDiff_const, h.contDiff_field, fun x i => ?_⟩
    have curl : spatialCurl (fun y => (0 : Fin 3 → ℝ) ⨯₃ B y) x = 0 := by
      funext k
      fin_cases k <;> simp [spatialCurl]
    rw [h.eq x i, curl, zero_mul, Pi.zero_apply]
  have H : IsPeriodicDynamoField η G (fun _ => 0) B :=
    ⟨solves, hG, fun _ _ _ => rfl, hp, fun x => by simp [spatialDiv], hdiv, hmean⟩
  refine H.tendsto_magneticEnergy (S := 0) hη.le (fun x w => by simp) (mul_pos hη ?_)
  exact div_pos two_pos (Finset.sum_pos (fun i _ => pow_pos (hG i) 2) Finset.univ_nonempty)

end PhysicsMath.PlasmaPhysics
