module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import PhysicsMath.Elasticity.Linear.StationaryAction

/-!
# Elastic waves

Without body force an isotropic body carries longitudinal waves with `c² = (lam + 2 mu) / ρ` and
transverse waves with `c² = mu / ρ`.

## Physical assumptions
- The Navier–Cauchy equation `SolvesNavierCauchy`, which follows from stationary action
  (`StationaryAction.lean`), with `b = 0`.

## Main results
- `solvesNavierCauchy_planeWave_iff`: a plane wave `f (k · x - c t) a` is a solution if and only if
  `ρ c² a = mu a + (lam + mu) (k · a) k`
- `longitudinal_iff`, `transverse_iff`: the two speeds
- `longitudinal_or_transverse`: for `lam + mu ≠ 0` there are no other plane waves
- `SolvesNavierCauchy.waveEquation_divergence`, `SolvesNavierCauchy.waveEquation_curl`: for `C³`
  solutions `div u` and `curl u` satisfy wave equations

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §22
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.Elasticity.Linear

variable {u : VectorField} {ρ lam mu c : ℝ} {f : ℝ → ℝ} {k a : Fin 3 → ℝ}

/-- The phase `k · x - c t` of a plane wave with direction `k` and speed `c`. -/
def phase (k : Fin 3 → ℝ) (c : ℝ) (x : Event) : ℝ :=
  ∑ α, (Matrix.vecCons (-c) k : Fin 4 → ℝ) α * x α

/-- The plane wave `u(t, x) = f (k · x - c t) a` with profile `f` and polarization `a`. -/
def planeWave (f : ℝ → ℝ) (k : Fin 3 → ℝ) (c : ℝ) (a : Fin 3 → ℝ) : VectorField :=
  fun x i => f (phase k c x) * a i

theorem contDiff_phase {n : ℕ∞ω} : ContDiff ℝ n (phase k c) :=
  ContDiff.sum fun α _ => contDiff_const.mul (contDiff_pi.1 contDiff_id α)

theorem partialDeriv_comp_phase {g : ℝ → ℝ} (hg : Differentiable ℝ g) (α : Fin 4) (x : Event) :
    partialDeriv α (fun y => g (phase k c y)) x
      = (Matrix.vecCons (-c) k : Fin 4 → ℝ) α * deriv g (phase k c x) := by
  set L : Event →L[ℝ] ℝ :=
    ∑ β, (Matrix.vecCons (-c) k : Fin 4 → ℝ) β • ContinuousLinearMap.proj β with hL
  have hphase : phase k c = L := by
    funext y
    simp [phase, hL]
  have h : HasFDerivAt (fun y => g (L y)) (deriv g (L x) • L) x :=
    (hg (L x)).hasDerivAt.comp_hasFDerivAt x L.hasFDerivAt
  rw [hphase, partialDeriv, h.fderiv]
  simp [hL, Pi.single_apply, mul_comm]

theorem partialDeriv_planeWave (hf : ContDiff ℝ 2 f) (α : Fin 4) (i : Fin 3) :
    partialDeriv α (fun y => planeWave f k c a y i)
      = fun x => (a i * (Matrix.vecCons (-c) k : Fin 4 → ℝ) α) * deriv f (phase k c x) := by
  funext x
  have hf1 : Differentiable ℝ f := hf.differentiable two_ne_zero
  have hd : DifferentiableAt ℝ (fun y => f (phase k c y)) x :=
    (hf1 _).comp x ((contDiff_phase (n := 1)).differentiable one_ne_zero x)
  have hfun : (fun y => planeWave f k c a y i) = fun y => a i * f (phase k c y) := by
    funext y
    exact mul_comm _ _
  rw [hfun, partialDeriv_const_mul _ hd, partialDeriv_comp_phase hf1, mul_assoc]

theorem partialDeriv_partialDeriv_planeWave (hf : ContDiff ℝ 2 f) (α β : Fin 4) (i : Fin 3)
    (x : Event) :
    partialDeriv β (partialDeriv α fun y => planeWave f k c a y i) x
      = a i * (Matrix.vecCons (-c) k : Fin 4 → ℝ) α * (Matrix.vecCons (-c) k : Fin 4 → ℝ) β
        * deriv (deriv f) (phase k c x) := by
  have hf' : Differentiable ℝ (deriv f) :=
    (hf.deriv' (n := 1)).differentiable one_ne_zero
  have hd : DifferentiableAt ℝ (fun y => deriv f (phase k c y)) x :=
    (hf' _).comp x ((contDiff_phase (n := 1)).differentiable one_ne_zero x)
  rw [partialDeriv_planeWave hf, partialDeriv_const_mul _ hd, partialDeriv_comp_phase hf']
  ring

theorem contDiff_planeWave (hf : ContDiff ℝ 2 f) : ContDiff ℝ 2 (planeWave f k c a) :=
  contDiff_pi.2 fun _ => (hf.comp contDiff_phase).mul contDiff_const

/-- The two sides of the Navier–Cauchy equation for a plane wave. -/
theorem navierCauchy_planeWave (hf : ContDiff ℝ 2 f) (hk : k ⬝ᵥ k = 1) (x : Event) (i : Fin 3) :
    ρ * partialDeriv 0 (partialDeriv 0 fun y => planeWave f k c a y i) x
        - ((lam + mu) * partialDeriv i.succ (divergence (planeWave f k c a)) x
          + mu * laplacian (fun y => planeWave f k c a y i) x)
      = deriv (deriv f) (phase k c x)
        * ((ρ * c ^ 2) * a i - (mu * a i + (lam + mu) * (k ⬝ᵥ a) * k i)) := by
  have hdiv : partialDeriv i.succ (divergence (planeWave f k c a)) x
      = (k ⬝ᵥ a) * k i * deriv (deriv f) (phase k c x) := by
    have hu := contDiff_planeWave (k := k) (c := c) (a := a) hf
    have h : partialDeriv i.succ (divergence (planeWave f k c a)) x
        = ∑ j : Fin 3, partialDeriv i.succ
          (partialDeriv j.succ fun y => planeWave f k c a y j) x :=
      partialDeriv_sum fun j _ =>
        (contDiff_gradient_apply (n := 1) hu j j).differentiable one_ne_zero x
    simp only [h, partialDeriv_partialDeriv_planeWave hf, Matrix.cons_val_succ, dotProduct,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hlap : laplacian (fun y => planeWave f k c a y i) x
      = a i * deriv (deriv f) (phase k c x) := by
    have h1 : ∑ j : Fin 3, k j * k j = 1 := hk
    simp only [laplacian, partialDeriv_partialDeriv_planeWave hf, Matrix.cons_val_succ]
    calc ∑ j, a i * k j * k j * deriv (deriv f) (phase k c x)
        = a i * (∑ j, k j * k j) * deriv (deriv f) (phase k c x) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = a i * deriv (deriv f) (phase k c x) := by rw [h1, mul_one]
  rw [hdiv, hlap, partialDeriv_partialDeriv_planeWave hf, Matrix.cons_val_zero]
  ring

/-- For a unit vector `k` the phase takes every value. -/
theorem exists_phase_eq (hk : k ⬝ᵥ k = 1) (s : ℝ) : ∃ x, phase k c x = s := by
  refine ⟨event 0 (s • k), ?_⟩
  have h : phase k c (event 0 (s • k)) = s * (k ⬝ᵥ k) := by
    simp only [phase, Fin.sum_univ_succ (n := 3), Matrix.cons_val_zero, Matrix.cons_val_succ,
      event_zero, event_succ, mul_zero, zero_add, Pi.smul_apply, smul_eq_mul, dotProduct,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h, hk, mul_one]

/-- **Plane waves**: for a profile `f` whose second derivative is not identically zero and a unit
vector `k`, the plane wave `f (k · x - c t) a` solves the equation without body force if and only if
`ρ c² a = mu a + (lam + mu) (k · a) k`. -/
theorem solvesNavierCauchy_planeWave_iff (hf : ContDiff ℝ 2 f)
    (hf'' : ∃ s, deriv (deriv f) s ≠ 0) (hk : k ⬝ᵥ k = 1) :
    SolvesNavierCauchy ρ lam mu 0 (planeWave f k c a) ↔
      (ρ * c ^ 2) • a = mu • a + ((lam + mu) * (k ⬝ᵥ a)) • k := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := hf''
    obtain ⟨x, hx⟩ := exists_phase_eq (c := c) hk s
    funext i
    have key := navierCauchy_planeWave (ρ := ρ) (lam := lam) (mu := mu) (c := c) (a := a)
      hf hk x i
    rw [h.eq x i, Pi.zero_apply, Pi.zero_apply, mul_zero, add_zero, sub_self, hx] at key
    have := sub_eq_zero.1 ((mul_eq_zero.1 key.symm).resolve_left hs)
    simpa using this
  · intro h
    refine ⟨contDiff_planeWave hf, fun x i => ?_⟩
    have hi : (ρ * c ^ 2) * a i = mu * a i + (lam + mu) * (k ⬝ᵥ a) * k i := by
      simpa using congrFun h i
    have key := navierCauchy_planeWave (ρ := ρ) (lam := lam) (mu := mu) (c := c) (a := a)
      hf hk x i
    rw [hi, sub_self, mul_zero] at key
    simpa using sub_eq_zero.1 key

/-- **Longitudinal waves**, polarized along the direction of propagation, travel with
`c² = (lam + 2 mu) / ρ`. -/
theorem longitudinal_iff (hρ : 0 < ρ) (hf : ContDiff ℝ 2 f) (hf'' : ∃ s, deriv (deriv f) s ≠ 0)
    (hk : k ⬝ᵥ k = 1) {s : ℝ} (hs : s ≠ 0) :
    SolvesNavierCauchy ρ lam mu 0 (planeWave f k c (s • k)) ↔ c ^ 2 = (lam + 2 * mu) / ρ := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zero_dotProduct] at hk
    exact zero_ne_one hk
  have h : (ρ * c ^ 2) • (s • k) - (mu • (s • k) + ((lam + mu) * (k ⬝ᵥ (s • k))) • k)
      = (s * (ρ * c ^ 2 - (lam + 2 * mu))) • k := by
    rw [dotProduct_smul, hk, smul_eq_mul, mul_one]
    module
  rw [solvesNavierCauchy_planeWave_iff hf hf'' hk, ← sub_eq_zero, h, smul_eq_zero,
    or_iff_left hk0, mul_eq_zero, or_iff_right hs, sub_eq_zero, eq_div_iff hρ.ne', mul_comm]

/-- **Transverse waves**, polarized perpendicularly to the direction of propagation, travel with
`c² = mu / ρ`. -/
theorem transverse_iff (hρ : 0 < ρ) (hf : ContDiff ℝ 2 f) (hf'' : ∃ s, deriv (deriv f) s ≠ 0)
    (hk : k ⬝ᵥ k = 1) (ha : a ≠ 0) (hak : k ⬝ᵥ a = 0) :
    SolvesNavierCauchy ρ lam mu 0 (planeWave f k c a) ↔ c ^ 2 = mu / ρ := by
  have h : (ρ * c ^ 2) • a - (mu • a + ((lam + mu) * (k ⬝ᵥ a)) • k)
      = (ρ * c ^ 2 - mu) • a := by
    rw [hak]
    module
  rw [solvesNavierCauchy_planeWave_iff hf hf'' hk, ← sub_eq_zero, h, smul_eq_zero,
    or_iff_left ha, sub_eq_zero, eq_div_iff hρ.ne', mul_comm]

/-- For `lam + mu ≠ 0` every plane wave is longitudinal or transverse. -/
theorem longitudinal_or_transverse (hlm : lam + mu ≠ 0) (hf : ContDiff ℝ 2 f)
    (hf'' : ∃ s, deriv (deriv f) s ≠ 0) (hk : k ⬝ᵥ k = 1)
    (h : SolvesNavierCauchy ρ lam mu 0 (planeWave f k c a)) :
    (∃ s : ℝ, a = s • k) ∨ k ⬝ᵥ a = 0 := by
  rw [solvesNavierCauchy_planeWave_iff hf hf'' hk] at h
  have h' : (ρ * c ^ 2 - mu) • a = ((lam + mu) * (k ⬝ᵥ a)) • k := by
    rw [sub_smul, h, add_sub_cancel_left]
  by_cases h0 : ρ * c ^ 2 - mu = 0
  · right
    have := congrArg (fun v => k ⬝ᵥ v) h'
    simp only [h0, zero_smul, dotProduct_zero, dotProduct_smul, hk, smul_eq_mul, mul_one] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hlm
  · left
    refine ⟨(ρ * c ^ 2 - mu)⁻¹ * ((lam + mu) * (k ⬝ᵥ a)), ?_⟩
    rw [mul_smul, ← h', inv_smul_smul₀ h0]

/-! ### Wave equations for the divergence and the curl -/

/-- Third partial derivatives of a `C³` function can be permuted cyclically. -/
theorem partialDeriv_rotate {d : ℕ} {g : (Fin d → ℝ) → ℝ} (hg : ContDiff ℝ 3 g) (α β γ : Fin d)
    (x : Fin d → ℝ) :
    partialDeriv α (partialDeriv β (partialDeriv γ g)) x
      = partialDeriv β (partialDeriv γ (partialDeriv α g)) x := by
  have h : partialDeriv α (partialDeriv γ g) = partialDeriv γ (partialDeriv α g) :=
    funext fun y => partialDeriv_comm (hg.of_le (by norm_num)) α γ y
  rw [partialDeriv_comm (contDiff_partialDeriv (n := 2) hg), h]

/-- The derivative `∂_k` of the Navier–Cauchy equation without body force. -/
theorem SolvesNavierCauchy.partialDeriv_eq (h : SolvesNavierCauchy ρ lam mu 0 u)
    (hu : ContDiff ℝ 3 u) (i k : Fin 3) (x : Event) :
    ρ * partialDeriv 0 (partialDeriv 0 (partialDeriv k.succ fun y => u y i)) x
      = (lam + mu) * partialDeriv i.succ (partialDeriv k.succ (divergence u)) x
        + mu * laplacian (partialDeriv k.succ fun y => u y i) x := by
  have hui : ContDiff ℝ 3 fun y => u y i := contDiff_pi.1 hu i
  have hθ : ContDiff ℝ 2 (divergence u) :=
    ContDiff.sum fun j _ => contDiff_gradient_apply (n := 2) hu j j
  have h00 : Differentiable ℝ (partialDeriv 0 (partialDeriv 0 fun y => u y i)) :=
    (contDiff_partialDeriv (n := 1) (contDiff_partialDeriv (n := 2) hui)).differentiable
      one_ne_zero
  have hdθ : Differentiable ℝ (partialDeriv i.succ (divergence u)) :=
    (contDiff_partialDeriv (n := 1) hθ).differentiable one_ne_zero
  have hjj : ∀ j : Fin 3,
      Differentiable ℝ (partialDeriv j.succ (partialDeriv j.succ fun y => u y i)) := fun j =>
    (contDiff_partialDeriv (n := 1) (contDiff_partialDeriv (n := 2) hui)).differentiable
      one_ne_zero
  have hlap : Differentiable ℝ (laplacian fun y => u y i) :=
    Differentiable.fun_sum fun j _ => hjj j
  have heq : (fun y => ρ * partialDeriv 0 (partialDeriv 0 fun z => u z i) y)
      = fun y => (lam + mu) * partialDeriv i.succ (divergence u) y
        + mu * laplacian (fun z => u z i) y := by
    funext y
    simpa using h.eq y i
  have hd := congrArg (fun g => partialDeriv k.succ g x) heq
  have hA : DifferentiableAt ℝ (fun y => (lam + mu) * partialDeriv i.succ (divergence u) y) x :=
    (hdθ x).const_mul _
  have hB : DifferentiableAt ℝ (fun y => mu * laplacian (fun z => u z i) y) x :=
    (hlap x).const_mul _
  have hsum : partialDeriv k.succ (laplacian fun y => u y i) x
      = ∑ j : Fin 3, partialDeriv k.succ
        (partialDeriv j.succ (partialDeriv j.succ fun y => u y i)) x :=
    partialDeriv_sum fun j _ => hjj j x
  rw [partialDeriv_const_mul _ (h00 x), partialDeriv_add hA hB,
    partialDeriv_const_mul _ (hdθ x), partialDeriv_const_mul _ (hlap x), hsum,
    partialDeriv_rotate hui, partialDeriv_comm hθ] at hd
  simp only [partialDeriv_rotate hui k.succ] at hd
  exact hd

/-- `∂_α ∂_α` commutes with finite sums of `C²` functions. -/
theorem partialDeriv_partialDeriv_sum {d : ℕ} {ι : Type*} [Fintype ι] {g : ι → (Fin d → ℝ) → ℝ}
    (hg : ∀ j, ContDiff ℝ 2 (g j)) (α : Fin d) (x : Fin d → ℝ) :
    partialDeriv α (partialDeriv α fun y => ∑ j, g j y) x
      = ∑ j, partialDeriv α (partialDeriv α (g j)) x := by
  have h : (partialDeriv α fun y => ∑ j, g j y) = fun y => ∑ j, partialDeriv α (g j) y :=
    funext fun y => partialDeriv_sum fun j _ => (hg j).differentiable two_ne_zero y
  rw [h, partialDeriv_sum fun j _ =>
    (contDiff_partialDeriv (n := 1) (hg j)).differentiable one_ne_zero x]

/-- `∂_α ∂_α` commutes with differences of `C²` functions. -/
theorem partialDeriv_partialDeriv_sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (α : Fin d) (x : Fin d → ℝ) :
    partialDeriv α (partialDeriv α fun y => f y - g y) x
      = partialDeriv α (partialDeriv α f) x - partialDeriv α (partialDeriv α g) x := by
  have h : (partialDeriv α fun y => f y - g y)
      = fun y => partialDeriv α f y - partialDeriv α g y :=
    funext fun y => partialDeriv_sub (hf.differentiable two_ne_zero y)
      (hg.differentiable two_ne_zero y)
  rw [h, partialDeriv_sub
    ((contDiff_partialDeriv (n := 1) hf).differentiable one_ne_zero x)
    ((contDiff_partialDeriv (n := 1) hg).differentiable one_ne_zero x)]

/-- **Longitudinal waves**: for a `C³` solution without body force the divergence of the
displacement, the relative change of volume, satisfies the wave equation with the speed
`c² = (lam + 2 mu) / ρ`. -/
theorem SolvesNavierCauchy.waveEquation_divergence (h : SolvesNavierCauchy ρ lam mu 0 u)
    (hu : ContDiff ℝ 3 u) (hρ : 0 < ρ) (x : Event) :
    partialDeriv 0 (partialDeriv 0 (divergence u)) x
      = (lam + 2 * mu) / ρ * laplacian (divergence u) x := by
  have hg : ∀ k : Fin 3, ContDiff ℝ 2 (partialDeriv k.succ fun y => u y k) := fun k =>
    contDiff_gradient_apply (n := 2) hu k k
  have htt : partialDeriv 0 (partialDeriv 0 (divergence u)) x
      = ∑ k : Fin 3, partialDeriv 0 (partialDeriv 0 (partialDeriv k.succ fun y => u y k)) x :=
    partialDeriv_partialDeriv_sum hg 0 x
  have hlap : laplacian (divergence u) x
      = ∑ k : Fin 3, laplacian (partialDeriv k.succ fun y => u y k) x := by
    unfold laplacian
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => partialDeriv_partialDeriv_sum hg j.succ x
  have key : ρ * partialDeriv 0 (partialDeriv 0 (divergence u)) x
      = (lam + 2 * mu) * laplacian (divergence u) x := by
    have hθ : ∑ k : Fin 3, partialDeriv k.succ (partialDeriv k.succ (divergence u)) x
        = laplacian (divergence u) x := rfl
    rw [htt, Finset.mul_sum]
    simp only [h.partialDeriv_eq hu]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hθ, ← hlap]
    ring
  field_simp
  linear_combination key

/-- **Transverse waves**: for a `C³` solution without body force every component of the curl of the
displacement, twice the angle of local rotation, satisfies the wave equation with the speed
`c² = mu / ρ`. -/
theorem SolvesNavierCauchy.waveEquation_curl (h : SolvesNavierCauchy ρ lam mu 0 u)
    (hu : ContDiff ℝ 3 u) (hρ : 0 < ρ) (i : Fin 3) (x : Event) :
    partialDeriv 0 (partialDeriv 0 fun y => curl u y i) x
      = mu / ρ * laplacian (fun y => curl u y i) x := by
  have hθ : ContDiff ℝ 2 (divergence u) :=
    ContDiff.sum fun j _ => contDiff_gradient_apply (n := 2) hu j j
  -- the statement for `∂_p u_q - ∂_q u_p`
  have key : ∀ p q : Fin 3,
      partialDeriv 0 (partialDeriv 0 fun y =>
          partialDeriv p.succ (fun z => u z q) y - partialDeriv q.succ (fun z => u z p) y) x
        = mu / ρ * laplacian (fun y =>
          partialDeriv p.succ (fun z => u z q) y - partialDeriv q.succ (fun z => u z p) y) x := by
    intro p q
    have h1 : ContDiff ℝ 2 (partialDeriv p.succ fun z => u z q) :=
      contDiff_gradient_apply (n := 2) hu q p
    have h2 : ContDiff ℝ 2 (partialDeriv q.succ fun z => u z p) :=
      contDiff_gradient_apply (n := 2) hu p q
    have hlap : laplacian (fun y =>
          partialDeriv p.succ (fun z => u z q) y - partialDeriv q.succ (fun z => u z p) y) x
        = laplacian (partialDeriv p.succ fun z => u z q) x
          - laplacian (partialDeriv q.succ fun z => u z p) x := by
      simp only [laplacian, partialDeriv_partialDeriv_sub h1 h2, Finset.sum_sub_distrib]
    have e1 := h.partialDeriv_eq hu q p x
    have e2 := h.partialDeriv_eq hu p q x
    rw [partialDeriv_comm hθ] at e1
    rw [partialDeriv_partialDeriv_sub h1 h2, hlap]
    field_simp
    linear_combination e1 - e2
  fin_cases i
  · exact key 1 2
  · exact key 2 0
  · exact key 0 1

end PhysicsMath.Elasticity.Linear
