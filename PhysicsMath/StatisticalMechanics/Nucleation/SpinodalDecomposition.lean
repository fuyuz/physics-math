module

public import PhysicsMath.Mathematics.PeriodicDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import PhysicsMath.Mathematics.PlaneDerivatives

/-!
# Spinodal decomposition

A conserved order parameter `u(x, t)` on a line, a concentration, with the free energy
`∫ (f(u) + ½ κ u_x²)`.

## Physical assumptions
The equation of Cahn and Hilliard `u_t = M ∂_xx (f'(u) − κ u_xx)` with a constant mobility `M > 0`
and `κ > 0` is an input: a macroscopic description of diffusion driven by the chemical potential
`μ = f'(u) − κ u_xx`, therefore an approximation (no noise). The results on the full equation are
exact; those on the growth of small disturbances are exact for the linearized equation.

## Main definitions
- `chemicalPotential`, `IsCahnHilliardSolution`, `IsLinearCahnHilliardSolution`, `spinodalRate`

## Main results
- `hasDerivAt_rhs_cosine`: the linearization at a constant state `u₀`
- `isLinearCahnHilliardSolution_mode`: `e^{λt} cos(qx)` with `λ = −M q² (f''(u₀) + κ q²)`
- `long_waves_unstable_iff`: unstable against long waves exactly if `f''(u₀) < 0`;
  `spinodalRate_le_max`: the fastest mode has `q² = −f''(u₀)/(2κ)`
- `IsCahnHilliardSolution.integral_eq`: the amount `∫ u` is conserved
- `IsCahnHilliardSolution.hasDerivAt_freeEnergy`: the free energy changes at the rate
  `−M ∫ (∂_x μ)² ≤ 0`; `antitone_freeEnergy`: it does not increase

## Not covered
Existence of solutions; the nonlinear stages of the decomposition.

## References
- J. W. Cahn, J. E. Hilliard, *Free Energy of a Nonuniform System. I. Interfacial Free Energy*,
  J. Chem. Phys. 28, 258 (1958)
- J. W. Cahn, *On spinodal decomposition*, Acta Metall. 9, 795 (1961)
-/

@[expose] public section

open Real Function Set Filter MeasureTheory PhysicsMath.Mathematics
open scoped Topology ContDiff

namespace PhysicsMath.StatisticalMechanics.Nucleation

/-- The chemical potential `μ = f'(u) − κ u_xx` of the concentration profile `w`. -/
noncomputable def chemicalPotential (f : ℝ → ℝ) (κ : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv f (w x) - κ * deriv (deriv w) x

/-- A smooth solution of the equation of Cahn and Hilliard; `u x t` is the concentration at the
place `x` and time `t`. -/
structure IsCahnHilliardSolution (M κ : ℝ) (f : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  /-- The free energy density is smooth enough. -/
  smooth_density : ContDiff ℝ 3 f
  /-- The concentration is smooth enough. -/
  smooth : ContDiff ℝ 4 (uncurry u)
  /-- The equation `u_t = M ∂_xx μ`. -/
  equation : ∀ x t, HasDerivAt (fun s => u x s)
    (M * deriv (deriv (chemicalPotential f κ fun y => u y t)) x) t

/-- The free energy `∫₀^L (f(u) + ½ κ u_x²)` of a period. -/
noncomputable def cahnHilliardEnergy (f : ℝ → ℝ) (κ L : ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, (f (w x) + κ / 2 * deriv w x ^ 2)

/-! ## Small disturbances of a constant state -/

/-- The equation linearized at a constant state with `f''(u₀) = c`:
`v_t = M ∂_xx (c v − κ v_xx)`. -/
structure IsLinearCahnHilliardSolution (M κ c : ℝ) (v : ℝ → ℝ → ℝ) : Prop where
  /-- The perturbation is smooth enough in space. -/
  smooth : ∀ t, ContDiff ℝ 4 fun x => v x t
  /-- The linearized equation. -/
  equation : ∀ x t, HasDerivAt (fun s => v x s)
    (M * deriv (deriv fun y => c * v y t - κ * deriv (deriv fun z => v z t) y) x) t

/-- The rate `λ(q) = −M q² (c + κ q²)` of the mode of wave number `q`. -/
def spinodalRate (M κ c q : ℝ) : ℝ := -(M * q ^ 2 * (c + κ * q ^ 2))

private theorem hasDerivAt_cos_mul (a q x : ℝ) :
    HasDerivAt (fun y => a * cos (q * y)) (-(a * q) * sin (q * x)) x := by
  refine (((hasDerivAt_id x).const_mul q).cos.const_mul a).congr_deriv ?_
  simp only [id_eq]
  ring

private theorem hasDerivAt_sin_mul (a q x : ℝ) :
    HasDerivAt (fun y => a * sin (q * y)) (a * q * cos (q * x)) x := by
  refine (((hasDerivAt_id x).const_mul q).sin.const_mul a).congr_deriv ?_
  simp only [id_eq]
  ring

private theorem deriv_deriv_cos_mul (a q : ℝ) :
    deriv (deriv fun y => a * cos (q * y)) = fun y => -(a * q ^ 2) * cos (q * y) := by
  have h1 : (deriv fun y => a * cos (q * y)) = fun y => -(a * q) * sin (q * y) :=
    funext fun x => (hasDerivAt_cos_mul a q x).deriv
  rw [h1]
  funext x
  rw [(hasDerivAt_sin_mul _ q x).deriv]
  ring

/-- **The modes of the linearized equation**: `a e^{λ(q) t} cos(q x)`. -/
theorem isLinearCahnHilliardSolution_mode (M κ c a q : ℝ) :
    IsLinearCahnHilliardSolution M κ c
      fun x t => a * exp (spinodalRate M κ c q * t) * cos (q * x) := by
  refine ⟨fun t => by fun_prop, fun x t => ?_⟩
  set l := spinodalRate M κ c q with hl
  set b := a * exp (l * t) with hb
  have hmu : (fun y => c * (b * cos (q * y)) - κ * deriv (deriv fun z => b * cos (q * z)) y)
      = fun y => (c * b + κ * (b * q ^ 2)) * cos (q * y) := by
    funext y
    rw [deriv_deriv_cos_mul]
    ring
  rw [hmu, deriv_deriv_cos_mul]
  have ht : HasDerivAt (fun s => a * exp (l * s) * cos (q * x))
      (a * (exp (l * t) * (l * 1)) * cos (q * x)) t :=
    (((hasDerivAt_id t).const_mul l).exp.const_mul a).mul_const _
  refine ht.congr_deriv ?_
  rw [hb, hl, spinodalRate]
  ring

/-- **The linearization**: at `u = u₀ + ε cos(qx)` the right side `M ∂_xx μ` of the equation of
Cahn and Hilliard has the derivative `λ(q) cos(qx)` in `ε` at `ε = 0`, with `c = f''(u₀)`. -/
theorem hasDerivAt_rhs_cosine {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (M κ u₀ q x : ℝ) :
    HasDerivAt (fun ε => M * deriv (deriv (chemicalPotential f κ
        fun y => u₀ + ε * cos (q * y))) x)
      (spinodalRate M κ (deriv (deriv f) u₀) q * cos (q * x)) 0 := by
  have h1 : ContDiff ℝ 2 (deriv f) := ((contDiff_succ_iff_deriv (n := 2)).1 hf).2.2
  have h2 : ContDiff ℝ 1 (deriv (deriv f)) := ((contDiff_succ_iff_deriv (n := 1)).1 h1).2.2
  have hd1 : ∀ y, HasDerivAt (deriv f) (deriv (deriv f) y) y := fun y =>
    (h1.differentiable two_ne_zero y).hasDerivAt
  have hd2 : ∀ y, HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) y) y := fun y =>
    (h2.differentiable one_ne_zero y).hasDerivAt
  have h3 : Continuous (deriv (deriv (deriv f))) := h2.continuous_deriv le_rfl
  have key : ∀ ε, deriv (deriv (chemicalPotential f κ fun y => u₀ + ε * cos (q * y))) x
      = deriv (deriv (deriv f)) (u₀ + ε * cos (q * x)) * (ε * q * sin (q * x)) ^ 2
        - deriv (deriv f) (u₀ + ε * cos (q * x)) * (ε * q ^ 2 * cos (q * x))
        - κ * ε * q ^ 4 * cos (q * x) := by
    intro ε
    have hw : ∀ y, HasDerivAt (fun y => u₀ + ε * cos (q * y)) (-(ε * q) * sin (q * y)) y :=
      fun y => (hasDerivAt_cos_mul ε q y).const_add u₀
    have hww : deriv (deriv fun y => u₀ + ε * cos (q * y))
        = fun y => -(ε * q ^ 2) * cos (q * y) := by
      have e : (deriv fun y => u₀ + ε * cos (q * y)) = fun y => -(ε * q) * sin (q * y) :=
        funext fun y => (hw y).deriv
      rw [e]
      funext y
      rw [(hasDerivAt_sin_mul _ q y).deriv]
      ring
    have hmu : chemicalPotential f κ (fun y => u₀ + ε * cos (q * y))
        = fun y => deriv f (u₀ + ε * cos (q * y)) + κ * ε * q ^ 2 * cos (q * y) := by
      funext y
      rw [chemicalPotential, hww]
      ring
    have hmu1 : deriv (chemicalPotential f κ fun y => u₀ + ε * cos (q * y))
        = fun y => deriv (deriv f) (u₀ + ε * cos (q * y)) * (-(ε * q) * sin (q * y))
          + -(κ * ε * q ^ 2 * q) * sin (q * y) := by
      rw [hmu]
      funext y
      exact (((hd1 _).comp y (hw y)).add (hasDerivAt_cos_mul _ q y)).deriv
    rw [hmu1]
    refine ((((hd2 _).comp x (hw x)).mul (hasDerivAt_sin_mul (-(ε * q)) q x)).add
      (hasDerivAt_sin_mul (-(κ * ε * q ^ 2 * q)) q x)).deriv.trans ?_
    simp only [Function.comp_apply]
    ring
  simp_rw [key]
  have harg : HasDerivAt (fun ε => u₀ + ε * cos (q * x)) (1 * cos (q * x)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const _).const_add u₀
  -- the term of second order in `ε` has no derivative
  have hsq : HasDerivAt (fun ε => deriv (deriv (deriv f)) (u₀ + ε * cos (q * x))
      * (ε * q * sin (q * x)) ^ 2) 0 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hc : Continuous fun ε => ε * (deriv (deriv (deriv f)) (u₀ + ε * cos (q * x))
        * (q * sin (q * x)) ^ 2) := by fun_prop
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [zero_mul] at h0
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : ε ≠ 0)
    rw [slope_def_field]
    field_simp
    ring
  have hlin : HasDerivAt (fun ε => deriv (deriv f) (u₀ + ε * cos (q * x))
      * (ε * q ^ 2 * cos (q * x))) (deriv (deriv f) u₀ * (q ^ 2 * cos (q * x))) 0 := by
    have h := ((hd2 (u₀ + 0 * cos (q * x))).comp 0 harg).mul
      (((hasDerivAt_id (0 : ℝ)).mul_const (q ^ 2)).mul_const (cos (q * x)))
    refine h.congr_deriv ?_
    simp
  have hk : HasDerivAt (fun ε => κ * ε * q ^ 4 * cos (q * x))
      (κ * 1 * q ^ 4 * cos (q * x)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).const_mul κ).mul_const _).mul_const _
  refine (((hsq.sub hlin).sub hk).const_mul M).congr_deriv ?_
  rw [spinodalRate]
  ring

/-- **Instability against long waves**: the modes of all small wave numbers grow exactly if
`f''(u₀) < 0`. -/
theorem long_waves_unstable_iff {M κ c : ℝ} (hM : 0 < M) (hκ : 0 < κ) :
    (∃ q₀ > 0, ∀ q ∈ Ioo 0 q₀, 0 < spinodalRate M κ c q) ↔ c < 0 := by
  have key : ∀ q, q ≠ 0 → (0 < spinodalRate M κ c q ↔ κ * q ^ 2 < -c) := by
    intro q hq
    rw [spinodalRate, neg_pos, mul_neg_iff]
    have h : 0 < M * q ^ 2 := mul_pos hM (by positivity)
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · linarith
      · exact absurd h1 h.not_gt
    · exact fun h2 => Or.inl ⟨h, by linarith⟩
  constructor
  · rintro ⟨q₀, hq₀, h⟩
    have h2 : (0 : ℝ) < q₀ / 2 := half_pos hq₀
    have := (key _ h2.ne').1 (h _ ⟨h2, half_lt_self hq₀⟩)
    have := mul_pos hκ (pow_pos h2 2)
    linarith
  · intro hc
    have hr : 0 < -c / κ := div_pos (neg_pos.2 hc) hκ
    refine ⟨√(-c / κ), sqrt_pos.2 hr, fun q hq => (key q hq.1.ne').2 ?_⟩
    have := (lt_sqrt hq.1.le).1 hq.2
    rw [lt_div_iff₀ hκ] at this
    linarith

/-- **The fastest mode**: `λ(q) ≤ M c²/(4κ)`, with equality exactly for `q² = −c/(2κ)`. -/
theorem spinodalRate_le_max {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ) (c q : ℝ) :
    spinodalRate M κ c q ≤ M * c ^ 2 / (4 * κ) ∧
      (spinodalRate M κ c q = M * c ^ 2 / (4 * κ) ↔ q ^ 2 = -c / (2 * κ)) := by
  have e : M * c ^ 2 / (4 * κ) - spinodalRate M κ c q
      = M * κ * (q ^ 2 - -c / (2 * κ)) ^ 2 := by
    rw [spinodalRate]
    field_simp
    ring
  refine ⟨sub_nonneg.1 (e ▸ by positivity), ?_⟩
  rw [eq_comm, ← sub_eq_zero, e, mul_eq_zero, or_iff_right (mul_pos hM hκ).ne', sq_eq_zero_iff,
    sub_eq_zero]

/-! ## The full equation on a period -/

namespace IsCahnHilliardSolution

variable {M κ L : ℝ} {f : ℝ → ℝ} {u : ℝ → ℝ → ℝ}

private theorem smooth_slice (h : IsCahnHilliardSolution M κ f u) (t : ℝ) :
    ContDiff ℝ 4 fun x => u x t :=
  h.smooth.comp (contDiff_id.prodMk contDiff_const)

private theorem smooth_potential (h : IsCahnHilliardSolution M κ f u) (t : ℝ) :
    ContDiff ℝ 2 (chemicalPotential f κ fun x => u x t) := by
  have hu := h.smooth_slice t
  have h1 : ContDiff ℝ 2 (deriv f) :=
    ((contDiff_succ_iff_deriv (n := 2)).1 h.smooth_density).2.2
  have h2 : ContDiff ℝ 3 (deriv fun x => u x t) := ((contDiff_succ_iff_deriv (n := 3)).1 hu).2.2
  have h3 : ContDiff ℝ 2 (deriv (deriv fun x => u x t)) :=
    ((contDiff_succ_iff_deriv (n := 2)).1 h2).2.2
  exact (h1.comp (hu.of_le (by norm_num))).sub (contDiff_const.mul h3)

private theorem periodic_potential (hp : ∀ t, Periodic (fun x => u x t) L) (t : ℝ) :
    Periodic (chemicalPotential f κ fun x => u x t) L := by
  intro x
  have h1 := (hp t x)
  have h2 := periodic_deriv (periodic_deriv (hp t)) x
  simp only at h1
  rw [chemicalPotential, chemicalPotential, h1, h2]

/-- **The amount `∫ u` over a period is conserved**. -/
theorem integral_eq (h : IsCahnHilliardSolution M κ f u)
    (hp : ∀ t, Periodic (fun x => u x t) L) (t₁ t₂ : ℝ) :
    ∫ x in (0 : ℝ)..L, u x t₁ = ∫ x in (0 : ℝ)..L, u x t₂ := by
  have hU : ContDiff ℝ 1 (uncurry u) := h.smooth.of_le (by norm_num)
  set ut : ℝ → ℝ → ℝ := fun t x => fderiv ℝ (uncurry u) (x, t) (0, 1) with hut
  have hutc : Continuous (uncurry ut) :=
    ((hU.continuous_fderiv one_ne_zero).comp (continuous_snd.prodMk continuous_fst)).clm_apply
      continuous_const
  have hd : ∀ t x, HasDerivAt (fun s => u x s) (ut t x) t := fun t x =>
    ((hU.differentiable one_ne_zero (x, t)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))
  have hmass : ∀ t, HasDerivAt (fun s => ∫ x in (0 : ℝ)..L, u x s) 0 t := by
    intro t
    refine (Mathematics.hasDerivAt_intervalIntegral_of_continuous (F := fun s x => u x s)
      (F' := ut) (fun s => (h.smooth_slice s).continuous) hutc (fun s x => hd s x)
      t).congr_deriv ?_
    have hμ := h.smooth_potential t
    have hμ' : ContDiff ℝ 1 (deriv (chemicalPotential f κ fun x => u x t)) :=
      ((contDiff_succ_iff_deriv (n := 1)).1 hμ).2.2
    have e : ut t = fun x => M * deriv (deriv (chemicalPotential f κ fun y => u y t)) x :=
      funext fun x => (hd t x).unique (h.equation x t)
    rw [e, intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hμ'.differentiable one_ne_zero x)
      ((hμ'.continuous_deriv le_rfl).intervalIntegrable _ _)]
    have := periodic_deriv (periodic_potential (f := f) (κ := κ) hp t) 0
    rw [zero_add] at this
    rw [this, sub_self, mul_zero]
  exact is_const_of_deriv_eq_zero (fun t => (hmass t).differentiableAt)
    (fun t => (hmass t).deriv) t₁ t₂

/-- The first variation of the free energy of a period: `d/dt ∫ (f(u) + ½ κ u_x²) = ∫ μ u_t` for
a smooth periodic family of profiles. -/
private theorem hasDerivAt_cahnHilliardEnergy (hf : ContDiff ℝ 3 f)
    (hU : ContDiff ℝ 4 (uncurry u)) (hp : ∀ t, Periodic (fun x => u x t) L) (t : ℝ) :
    HasDerivAt (fun s => cahnHilliardEnergy f κ L fun x => u x s)
      (∫ x in (0 : ℝ)..L,
        chemicalPotential f κ (fun y => u y t) x * fderiv ℝ (uncurry u) (x, t) (0, 1)) t := by
  set U : ℝ × ℝ → ℝ := uncurry u with hUdef
  -- the partial derivatives, as functions of `(x, t)`
  set Ux : ℝ × ℝ → ℝ := fun p => fderiv ℝ U p (1, 0) with hUx
  set Ut : ℝ × ℝ → ℝ := fun p => fderiv ℝ U p (0, 1) with hUt
  have hfd : ContDiff ℝ 3 (fderiv ℝ U) := hU.fderiv_right (by norm_num)
  have hUxs : ContDiff ℝ 3 Ux := hfd.clm_apply contDiff_const
  have hUts : ContDiff ℝ 3 Ut := hfd.clm_apply contDiff_const
  have hx : ∀ (W : ℝ × ℝ → ℝ), Differentiable ℝ W → ∀ x s,
      HasDerivAt (fun y => W (y, s)) (fderiv ℝ W (x, s) (1, 0)) x := fun W hW x s =>
    (hW (x, s)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x s))
  have ht : ∀ (W : ℝ × ℝ → ℝ), Differentiable ℝ W → ∀ x s,
      HasDerivAt (fun r => W (x, r)) (fderiv ℝ W (x, s) (0, 1)) s := fun W hW x s =>
    (hW (x, s)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
  have hdU : Differentiable ℝ U := hU.differentiable (by norm_num)
  have hdUx : Differentiable ℝ Ux := hUxs.differentiable (by norm_num)
  have hdUt : Differentiable ℝ Ut := hUts.differentiable (by norm_num)
  -- the mixed derivatives agree
  set Uxt : ℝ × ℝ → ℝ := fun p => fderiv ℝ Ux p (0, 1) with hUxt
  have hmixed : ∀ p, fderiv ℝ Ut p (1, 0) = Uxt p := by
    intro p
    have hsymm : IsSymmSndFDerivAt ℝ U p :=
      hU.contDiffAt.isSymmSndFDerivAt
        (by rw [minSmoothness_of_isRCLikeNormedField]; norm_num)
    have happ : ∀ v w : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ U p v) p w
        = fderiv ℝ (fderiv ℝ U) p w v := by
      intro v w
      rw [fderiv_clm_apply (hfd.differentiable (by norm_num) p) (differentiableAt_const v)]
      simp
    rw [hUxt, hUt, hUx]
    simp only
    rw [happ, happ, hsymm.eq]
  have hslice : ∀ s, (deriv fun x => u x s) = fun x => Ux (x, s) := fun s =>
    funext fun x => (hx U hdU x s).deriv
  have hfdiff : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf' : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
  set F : ℝ → ℝ → ℝ := fun s x => f (U (x, s)) + κ / 2 * Ux (x, s) ^ 2 with hF
  set F' : ℝ → ℝ → ℝ := fun s x => deriv f (U (x, s)) * Ut (x, s)
    + κ * (Ux (x, s) * Uxt (x, s)) with hF'
  have hswap : Continuous fun p : ℝ × ℝ => (p.2, p.1) := continuous_snd.prodMk continuous_fst
  have hUxtc : Continuous Uxt :=
    (hUxs.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hFc : ∀ s, Continuous (F s) := fun s => by
    have h1 : Continuous fun x : ℝ => (x, s) := continuous_id.prodMk continuous_const
    exact (hfdiff.continuous.comp (hU.continuous.comp h1)).add
      (continuous_const.mul ((hUxs.continuous.comp h1).pow 2))
  have hF'c : Continuous (uncurry F') :=
    ((hf'.comp (hU.continuous.comp hswap)).mul (hUts.continuous.comp hswap)).add
      (continuous_const.mul ((hUxs.continuous.comp hswap).mul (hUxtc.comp hswap)))
  have hFd : ∀ s x, HasDerivAt (fun s => F s x) (F' s x) s := by
    intro s x
    refine (((hfdiff _).hasDerivAt.comp s (ht U hdU x s)).add
      (((ht Ux hdUx x s).pow 2).const_mul (κ / 2))).congr_deriv ?_
    simp only [hF', hUt, hUxt]
    push_cast
    ring
  have henergy : (fun s => cahnHilliardEnergy f κ L fun x => u x s)
      = fun s => ∫ x in (0 : ℝ)..L, F s x := by
    funext s
    rw [cahnHilliardEnergy, hslice]
    rfl
  rw [henergy]
  refine (Mathematics.hasDerivAt_intervalIntegral_of_continuous hFc hF'c hFd t).congr_deriv ?_
  set μ := chemicalPotential f κ fun x => u x t with hμdef
  change (∫ x in (0 : ℝ)..L, F' t x) = ∫ x in (0 : ℝ)..L, μ x * Ut (x, t)
  have hμx : ∀ x, μ x = deriv f (U (x, t)) - κ * fderiv ℝ Ux (x, t) (1, 0) := by
    intro x
    rw [hμdef, chemicalPotential, hslice, (hx Ux hdUx x t).deriv]
    rfl
  -- periodicity of the boundary terms
  have hper : ∀ x, U (x + L, t) = U (x, t) := fun x => hp t x
  have hpUx : Periodic (fun x => Ux (x, t)) L := by
    have := periodic_deriv (hp t)
    rwa [hslice] at this
  have hpUt : Ut (L, t) = Ut (0, t) := by
    have e : (fun r => u L r) = fun r => u 0 r := funext fun r => by
      have := hp r 0
      rwa [zero_add] at this
    have h1 := ht U hdU L t
    have h2 := ht U hdU 0 t
    change HasDerivAt (fun r => u L r) (Ut (L, t)) t at h1
    change HasDerivAt (fun r => u 0 r) (Ut (0, t)) t at h2
    rw [e] at h1
    exact h1.unique h2
  have h1c : Continuous fun x : ℝ => (x, t) := continuous_id.prodMk continuous_const
  have hcUxt : Continuous fun x => Uxt (x, t) := hUxtc.comp h1c
  have hcUxx : Continuous fun x => fderiv ℝ Ux (x, t) (1, 0) :=
    ((hUxs.continuous_fderiv (by norm_num)).comp h1c).clm_apply continuous_const
  have hcUt : Continuous fun x => Ut (x, t) := hUts.continuous.comp h1c
  -- integration by parts of the gradient term
  have hparts1 : ∫ x in (0 : ℝ)..L, Ux (x, t) * Uxt (x, t)
      = -∫ x in (0 : ℝ)..L, fderiv ℝ Ux (x, t) (1, 0) * Ut (x, t) := by
    have hdt : ∀ x, HasDerivAt (fun y => Ut (y, t)) (Uxt (x, t)) x := fun x =>
      (hx Ut hdUt x t).congr_deriv (hmixed _)
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun x => Ux (x, t))
      (v := fun x => Ut (x, t)) (u' := fun x => fderiv ℝ Ux (x, t) (1, 0))
      (fun x _ => hx Ux hdUx x t) (fun x _ => hdt x) (hcUxx.intervalIntegrable _ _)
      (hcUxt.intervalIntegrable _ _)]
    have e1 := hpUx 0
    rw [zero_add] at e1
    simp only at e1
    rw [e1, hpUt, sub_self, zero_sub]
  have hi1 : IntervalIntegrable (fun x => deriv f (U (x, t)) * Ut (x, t)) volume 0 L :=
    ((hf'.comp (hU.continuous.comp h1c)).mul hcUt).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x => κ * (Ux (x, t) * Uxt (x, t))) volume 0 L :=
    (continuous_const.mul ((hUxs.continuous.comp h1c).mul hcUxt)).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun x => κ * (fderiv ℝ Ux (x, t) (1, 0) * Ut (x, t)))
      volume 0 L := (continuous_const.mul (hcUxx.mul hcUt)).intervalIntegrable _ _
  calc ∫ x in (0 : ℝ)..L, F' t x
      = (∫ x in (0 : ℝ)..L, deriv f (U (x, t)) * Ut (x, t))
        - ∫ x in (0 : ℝ)..L, κ * (fderiv ℝ Ux (x, t) (1, 0) * Ut (x, t)) := by
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, hparts1, mul_neg, ← sub_eq_add_neg]
    _ = ∫ x in (0 : ℝ)..L, μ x * Ut (x, t) := by
        rw [← intervalIntegral.integral_sub hi1 hi3]
        refine intervalIntegral.integral_congr fun x _ => ?_
        rw [hμx x]
        ring

/-- **The free energy of a period changes at the rate `−M ∫ (∂_x μ)²`**. -/
theorem hasDerivAt_freeEnergy (h : IsCahnHilliardSolution M κ f u)
    (hp : ∀ t, Periodic (fun x => u x t) L) (t : ℝ) :
    HasDerivAt (fun s => cahnHilliardEnergy f κ L fun x => u x s)
      (-(M * ∫ x in (0 : ℝ)..L, deriv (chemicalPotential f κ fun y => u y t) x ^ 2)) t := by
  set μ := chemicalPotential f κ fun x => u x t with hμdef
  have hμ : ContDiff ℝ 2 μ := h.smooth_potential t
  have hμ' : ContDiff ℝ 1 (deriv μ) := ((contDiff_succ_iff_deriv (n := 1)).1 hμ).2.2
  have hUtμ : ∀ x, fderiv ℝ (uncurry u) (x, t) (0, 1) = M * deriv (deriv μ) x := fun x =>
    (((h.smooth.differentiable (by norm_num) (x, t)).hasFDerivAt).comp_hasDerivAt t
      ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))).unique (h.equation x t)
  -- integration by parts of the flux term
  have hparts2 : ∫ x in (0 : ℝ)..L, μ x * deriv (deriv μ) x
      = -∫ x in (0 : ℝ)..L, deriv μ x ^ 2 := by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := μ) (v := deriv μ)
      (u' := deriv μ) (v' := deriv (deriv μ))
      (fun x _ => (hμ.differentiable two_ne_zero x).hasDerivAt)
      (fun x _ => (hμ'.differentiable one_ne_zero x).hasDerivAt)
      (hμ'.continuous.intervalIntegrable _ _)
      ((hμ'.continuous_deriv le_rfl).intervalIntegrable _ _)]
    have e1 := periodic_potential (f := f) (κ := κ) hp t 0
    have e2 := periodic_deriv (periodic_potential (f := f) (κ := κ) hp t) 0
    rw [zero_add, ← hμdef] at e1 e2
    rw [e1, e2, sub_self, zero_sub]
    simp only [sq]
  refine (hasDerivAt_cahnHilliardEnergy h.smooth_density h.smooth hp t).congr_deriv ?_
  rw [← hμdef, ← mul_neg, ← hparts2, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [hUtμ x, mul_left_comm]

/-- **The free energy does not increase**. -/
theorem antitone_freeEnergy (h : IsCahnHilliardSolution M κ f u)
    (hp : ∀ t, Periodic (fun x => u x t) L) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    Antitone fun s => cahnHilliardEnergy f κ L fun x => u x s :=
  antitone_of_hasDerivAt_nonpos (fun t => h.hasDerivAt_freeEnergy hp t) fun _ =>
    neg_nonpos.2 (mul_nonneg hM (intervalIntegral.integral_nonneg hL fun _ _ => sq_nonneg _))

end IsCahnHilliardSolution

/-- A constant concentration is a solution: the assumptions can be satisfied. -/
theorem isCahnHilliardSolution_const {f : ℝ → ℝ} (hf : ContDiff ℝ 3 f) (M κ u₀ : ℝ) :
    IsCahnHilliardSolution M κ f fun _ _ => u₀ := by
  refine ⟨hf, contDiff_const, fun x t => ?_⟩
  have h : chemicalPotential f κ (fun _ => u₀) = fun _ => deriv f u₀ := by
    funext y
    simp [chemicalPotential]
  simpa [h] using hasDerivAt_const t u₀

end PhysicsMath.StatisticalMechanics.Nucleation
