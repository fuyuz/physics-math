module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

/-!
# Quasi-periodic entire functions

The entire functions with `f(z + L) = e^{ia} f(z)` and `f(z + iH) = e^{b - 2πiNz/L} f(z)`, where
`L, H > 0` and `N ≥ 1`, form a vector space of dimension `N`. The functions of degree `N` in the
theory of theta functions are of this kind. The Fourier coefficients of `f` along a horizontal line
satisfy a recursion of step `N`, which by Cauchy's theorem determines `f` from `N` of them, and
`N` independent solutions are given by the Jacobi theta function. Pure analysis; no physical
assumption is used.

## Main definitions
- `quasiPeriodicEntire L H N a b`
- `thetaSolution L H N a b j`

## Main results
- `finrank_quasiPeriodicEntire`: the dimension is `N`
-/

@[expose] public section

open Complex MeasureTheory Set intervalIntegral Finset
open scoped Real

namespace PhysicsMath.Mathematics

/-- The entire functions with `f(z + L) = e^{ia} f(z)` and `f(z + iH) = e^{b - 2πiNz/L} f(z)`. -/
def quasiPeriodicEntire (L H : ℝ) (N : ℕ) (a b : ℂ) : Submodule ℂ (ℂ → ℂ) where
  carrier := {f | Differentiable ℂ f ∧ (∀ z, f (z + L) = exp (I * a) * f z)
    ∧ ∀ z, f (z + H * I) = exp (b - 2 * π * I * N * z / L) * f z}
  add_mem' := by
    rintro f g ⟨hf, hf1, hf2⟩ ⟨hg, hg1, hg2⟩
    refine ⟨hf.add hg, fun z => ?_, fun z => ?_⟩
    · simp [hf1, hg1, mul_add]
    · simp [hf2, hg2, mul_add]
  zero_mem' := ⟨differentiable_const 0, by simp, by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, hf1, hf2⟩
    refine ⟨hf.const_smul c, fun z => ?_, fun z => ?_⟩
    · simp [hf1, mul_left_comm]
    · simp [hf2, mul_left_comm]

variable {L H : ℝ} {N : ℕ} {a b : ℂ}

/-- The wave number `(2πn + a)/L`. -/
noncomputable def quasiWaveNumber (L : ℝ) (a : ℂ) (n : ℤ) : ℂ := (2 * π * n + a) / L

/-- The Fourier coefficient `∫₀^L f(x) e^{-ik_n x} dx`. -/
noncomputable def quasiCoeff (L : ℝ) (a : ℂ) (f : ℂ → ℂ) (n : ℤ) : ℂ :=
  ∫ x in (0 : ℝ)..L, f x * exp (-(I * quasiWaveNumber L a n * x))

/-- Cauchy's theorem relates the coefficients `n` and `n + N`. -/
theorem quasiCoeff_recursion (hL : 0 < L) {f : ℂ → ℂ} (hf : f ∈ quasiPeriodicEntire L H N a b)
    (n : ℤ) : quasiCoeff L a f n
      = exp (b + quasiWaveNumber L a n * H) * quasiCoeff L a f (n + N) := by
  obtain ⟨hd, h1, h2⟩ := hf
  have hLc : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
  set g : ℂ → ℂ := fun z => f z * exp (-(I * quasiWaveNumber L a n * z)) with hg
  have hgd : Differentiable ℂ g := hd.mul (by fun_prop)
  have hper : ∀ z, g (z + L) = g z := by
    intro z
    have e : -(I * quasiWaveNumber L a n * (z + L))
        = -(I * quasiWaveNumber L a n * z) + -(I * a) + (-n : ℤ) * (2 * π * I) := by
      rw [quasiWaveNumber]
      push_cast
      field_simp
      ring
    rw [hg]
    simp only [h1]
    rw [e, exp_add, exp_add, exp_int_mul_two_pi_mul_I, mul_one, exp_neg (I * a)]
    field_simp [exp_ne_zero (I * a)]
  have hc := integral_boundary_rect_eq_zero_of_differentiableOn g 0 (L + H * I)
    hgd.differentiableOn
  simp only [zero_re, zero_im, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add, ofReal_zero, zero_mul] at hc
  have hside : (∫ y in (0 : ℝ)..H, g (L + y * I)) = ∫ y in (0 : ℝ)..H, g (y * I) := by
    refine integral_congr fun y _ => ?_
    rw [add_comm, hper]
  rw [hside, add_sub_cancel_right, sub_eq_zero] at hc
  have htop : ∀ x : ℝ, g (x + H * I) = exp (b + quasiWaveNumber L a n * H)
      * (f x * exp (-(I * quasiWaveNumber L a (n + N) * x))) := by
    intro x
    rw [hg]
    simp only [h2]
    rw [mul_right_comm, ← exp_add, mul_left_comm, ← exp_add, mul_comm]
    congr 2
    rw [quasiWaveNumber, quasiWaveNumber]
    push_cast
    field_simp
    linear_combination (-((2 * π * n + a) * H : ℂ)) * I_sq
  simp only [htop, intervalIntegral.integral_const_mul] at hc
  exact hc

/-- If the first `N` coefficients vanish, all of them do. -/
theorem quasiCoeff_eq_zero (hL : 0 < L) (hN : 0 < N) {f : ℂ → ℂ}
    (hf : f ∈ quasiPeriodicEntire L H N a b) (h : ∀ j : ℕ, j < N → quasiCoeff L a f j = 0)
    (n : ℤ) : quasiCoeff L a f n = 0 := by
  have hstep : ∀ m : ℤ, quasiCoeff L a f m = 0 ↔ quasiCoeff L a f (m + N) = 0 := by
    intro m
    rw [quasiCoeff_recursion hL hf, mul_eq_zero, or_iff_right (exp_ne_zero _)]
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hper : Function.Periodic (fun m : ℤ => quasiCoeff L a f m = 0) (N : ℤ) := fun m =>
    propext (hstep m).symm
  have hn : (n % N) + (n / N) • (N : ℤ) = n := by
    rw [zsmul_eq_mul, Int.cast_id, Int.emod_add_ediv_mul]
  have h0 : quasiCoeff L a f (n % N) = 0 := by
    have h1 := Int.emod_nonneg n hN'
    have h2 := Int.emod_lt_of_pos n (by exact_mod_cast hN : (0 : ℤ) < N)
    have h3 := h (n % N).toNat (by omega)
    rwa [Int.toNat_of_nonneg h1] at h3
  have := hper.zsmul (n / N) (n % N)
  rw [hn] at this
  exact this.mpr h0

/-- A quasi-periodic entire function whose first `N` Fourier coefficients vanish is zero. -/
theorem quasiPeriodicEntire_eq_zero (hL : 0 < L) (hN : 0 < N) {f : ℂ → ℂ}
    (hf : f ∈ quasiPeriodicEntire L H N a b) (h : ∀ j : ℕ, j < N → quasiCoeff L a f j = 0) :
    f = 0 := by
  have hz := quasiCoeff_eq_zero hL hN hf h
  obtain ⟨hd, h1, -⟩ := hf
  have hLc : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
  have : Fact (0 < L) := ⟨hL⟩
  set g : ℝ → ℂ := fun x => f x * exp (-(I * a / L * x)) with hg
  have hper : Function.Periodic g L := by
    intro x
    have e : -(I * a / L * ((x : ℂ) + L)) = -(I * a / L * x) + -(I * a) := by
      field_simp
      ring
    rw [hg]
    simp only [ofReal_add, h1]
    rw [e, exp_add, exp_neg (I * a)]
    field_simp [exp_ne_zero (I * a)]
  have hcont : Continuous g :=
    (hd.continuous.comp continuous_ofReal).mul (by fun_prop)
  let G : C(AddCircle L, ℂ) := ⟨hper.lift, continuous_coinduced_dom.2 hcont⟩
  have hG : ∀ x : ℝ, G x = g x := fun _ => rfl
  have hcoeff : AddCircle.fourierCoeff G = 0 := by
    funext n
    rw [AddCircle.fourierCoeff_eq_intervalIntegral G n 0, zero_add, Pi.zero_apply]
    have : (∫ x in (0 : ℝ)..L, AddCircle.fourier (-n) (x : AddCircle L) • G x)
        = quasiCoeff L a f n := by
      refine integral_congr fun x _ => ?_
      rw [hG, AddCircle.fourier_coe_apply, smul_eq_mul, hg]
      simp only
      rw [mul_left_comm, ← exp_add]
      congr 2
      rw [quasiWaveNumber]
      push_cast
      field_simp
      ring
    rw [this, hz n, smul_zero]
  have hsum := AddCircle.hasSum_fourier_series_of_summable (f := G) (hcoeff ▸ summable_zero)
  rw [hcoeff] at hsum
  simp only [Pi.zero_apply, zero_smul] at hsum
  have hG0 : G = 0 := hsum.unique hasSum_zero
  have hreal : ∀ x : ℝ, f x = 0 := by
    intro x
    have : g x = 0 := by rw [← hG, hG0, zero_apply]
    exact (mul_eq_zero.1 this).resolve_right (exp_ne_zero _)
  have han : AnalyticOnNhd ℂ f univ := fun z _ => hd.analyticAt z
  have hfreq : ∃ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, f z = 0 := by
    have htend : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin 0 {0}ᶜ)
        (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (continuous_ofReal.tendsto' 0 0 ofReal_zero).mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun x hx => by simpa using hx
    exact htend.frequently (Filter.Eventually.of_forall hreal).frequently
  funext z
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (mem_univ 0)
    hfreq (mem_univ z)

/-- The solution number `j`: a plane wave times a theta function. -/
noncomputable def thetaSolution (L H : ℝ) (N : ℕ) (a b : ℂ) (j : ℕ) (z : ℂ) : ℂ :=
  exp (I * quasiWaveNumber L a j * z)
    * jacobiTheta₂ (N * z / L + (π * N * H / L - quasiWaveNumber L a j * H - b) / (2 * π * I))
      (I * (N * H / L : ℝ))

private theorem theta_im_pos (hL : 0 < L) (hH : 0 < H) (hN : 0 < N) :
    0 < (I * (N * H / L : ℝ)).im := by
  rw [I_mul_im, ofReal_re]
  have : (0 : ℝ) < N := by exact_mod_cast hN
  positivity

theorem thetaSolution_mem (hL : 0 < L) (hH : 0 < H) (hN : 0 < N) (j : ℕ) :
    thetaSolution L H N a b j ∈ quasiPeriodicEntire L H N a b := by
  have hLc : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hτ := theta_im_pos hL hH hN
  set c : ℂ := (π * N * H / L - quasiWaveNumber L a j * H - b) / (2 * π * I) with hc
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_⟩
  · have h : DifferentiableAt ℂ (fun z : ℂ => N * z / L + c) z := by fun_prop
    exact (by fun_prop : DifferentiableAt ℂ (fun z => exp (I * quasiWaveNumber L a j * z)) z).mul
      ((differentiableAt_jacobiTheta₂_fst _ hτ).comp z h)
  · have hw : (N : ℂ) * (z + L) / L + c = (N * z / L + c) + N := by
      field_simp
      ring
    have hθ : ∀ (k : ℕ) (w : ℂ), jacobiTheta₂ (w + k) (I * (N * H / L : ℝ))
        = jacobiTheta₂ w (I * (N * H / L : ℝ)) := by
      intro k w
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.cast_succ, ← add_assoc, jacobiTheta₂_add_left, ih]
    have e : I * quasiWaveNumber L a j * (z + L)
        = I * quasiWaveNumber L a j * z + I * a + (j : ℕ) * (2 * π * I) := by
      rw [quasiWaveNumber]
      push_cast
      field_simp
      ring
    rw [thetaSolution, thetaSolution, ← hc, hw, hθ, e, exp_add, exp_add, exp_nat_mul_two_pi_mul_I]
    ring
  · have hw : (N : ℂ) * (z + H * I) / L + c = (N * z / L + c) + I * (N * H / L : ℝ) := by
      push_cast
      field_simp
      ring
    rw [thetaSolution, thetaSolution, ← hc, hw, jacobiTheta₂_add_left', ← mul_assoc, ← exp_add,
      ← mul_assoc, ← exp_add]
    congr 2
    rw [hc]
    push_cast
    field_simp
    ring_nf
    rw [I_sq]
    ring

private theorem jacobiTheta₂_zero_ne_zero {T : ℝ} (hT : 0 < T) :
    jacobiTheta₂ 0 (I * T) ≠ 0 := by
  have hterm : ∀ n : ℤ, jacobiTheta₂_term n 0 (I * T)
      = (Real.exp (-(π * n ^ 2 * T)) : ℝ) := by
    intro n
    rw [jacobiTheta₂_term, ofReal_exp]
    congr 1
    push_cast
    linear_combination (π * n ^ 2 * T : ℂ) * I_sq
  have hs : Summable fun n : ℤ => Real.exp (-(π * n ^ 2 * T)) := by
    have h := (summable_jacobiTheta₂_term_iff 0 (I * T)).2 (by rwa [I_mul_im, ofReal_re])
    exact summable_ofReal.1 (h.congr hterm)
  rw [jacobiTheta₂, tsum_congr hterm, ← ofReal_tsum]
  exact ofReal_ne_zero.2 (hs.tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne'

theorem thetaSolution_ne_zero (hL : 0 < L) (hH : 0 < H) (hN : 0 < N) (j : ℕ) :
    thetaSolution L H N a b j ≠ 0 := by
  have hLc : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set c : ℂ := (π * N * H / L - quasiWaveNumber L a j * H - b) / (2 * π * I) with hc
  intro h
  have h0 := congrFun h (-(c * L / N))
  have hw : (N : ℂ) * -(c * L / N) / L + c = 0 := by
    field_simp
    ring
  rw [thetaSolution, ← hc, hw, Pi.zero_apply] at h0
  have hT : (0 : ℝ) < N * H / L := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  exact mul_ne_zero (exp_ne_zero _) (jacobiTheta₂_zero_ne_zero hT) h0

/-- The translation by `L/N` multiplies the solution `j` by the phase `e^{i(2πj + a)/N}`. -/
theorem thetaSolution_add (hL : 0 < L) (hN : 0 < N) (j : ℕ) (z : ℂ) :
    thetaSolution L H N a b j (z + L / N)
      = exp (I * (2 * π * j + a) / N) * thetaSolution L H N a b j z := by
  have hLc : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set c : ℂ := (π * N * H / L - quasiWaveNumber L a j * H - b) / (2 * π * I) with hc
  have hw : (N : ℂ) * (z + L / N) / L + c = (N * z / L + c) + 1 := by
    field_simp
    ring
  have e : I * quasiWaveNumber L a j * (z + L / N)
      = I * (2 * π * j + a) / N + I * quasiWaveNumber L a j * z := by
    rw [quasiWaveNumber]
    push_cast
    field_simp
    ring
  rw [thetaSolution, thetaSolution, ← hc, hw, jacobiTheta₂_add_left, e, exp_add, mul_assoc]

private theorem injective_phase (hN : 0 < N) :
    Function.Injective fun j : Fin N => exp (I * (2 * π * (j : ℕ) + a) / N) := by
  intro i j h
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 h
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2 : ((2 * π * I : ℂ)) * ((i : ℕ) - (j : ℕ) - m * N) = 0 := by
    field_simp at hm
    linear_combination 2 * I * hm * (1 / 2)
  have h3 : (((i : ℕ) : ℤ) - (j : ℕ) - m * N : ℂ) = 0 := by
    have := (mul_eq_zero.1 h2).resolve_left two_pi_I_ne_zero
    exact_mod_cast this
  have h4 : ((i : ℕ) : ℤ) - (j : ℕ) = m * N := by
    have : ((i : ℕ) : ℤ) - (j : ℕ) - m * N = 0 := by exact_mod_cast h3
    omega
  have h5 : ((i : ℕ) : ℤ) - (j : ℕ) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := (N : ℤ)) (h4 ▸ dvd_mul_left _ _) ?_
    rw [abs_lt]
    have := i.2
    have := j.2
    omega
  exact Fin.ext (by omega)

/-- The `N` theta solutions are linearly independent. -/
theorem linearIndependent_thetaSolution (hL : 0 < L) (hH : 0 < H) (hN : 0 < N) :
    LinearIndependent ℂ fun j : Fin N => thetaSolution L H N a b j := by
  let T : Module.End ℂ (ℂ → ℂ) := LinearMap.funLeft ℂ ℂ fun z => z + L / N
  refine Module.End.eigenvectors_linearIndependent' T _ (injective_phase (a := a) hN) _
    fun j => ⟨Module.End.mem_eigenspace_iff.2 ?_, thetaSolution_ne_zero hL hH hN j⟩
  funext z
  exact thetaSolution_add hL hN j z

private theorem intervalIntegrable_quasi {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℤ) :
    IntervalIntegrable (fun x : ℝ => f x * exp (-(I * quasiWaveNumber L a n * x)))
      volume 0 L :=
  ((hf.continuous.comp continuous_ofReal).mul (by fun_prop)).intervalIntegrable _ _

/-- **The space of quasi-periodic entire functions has the dimension `N`.** -/
theorem finrank_quasiPeriodicEntire (hL : 0 < L) (hH : 0 < H) (hN : 0 < N) (a b : ℂ) :
    Module.finrank ℂ (quasiPeriodicEntire L H N a b) = N := by
  let C : quasiPeriodicEntire L H N a b →ₗ[ℂ] (Fin N → ℂ) :=
    { toFun := fun f j => quasiCoeff L a f.1 (j : ℕ)
      map_add' := fun f g => by
        funext j
        simp only [Pi.add_apply, quasiCoeff, Submodule.coe_add, add_mul]
        exact integral_add (intervalIntegrable_quasi f.2.1 _) (intervalIntegrable_quasi g.2.1 _)
      map_smul' := fun c f => by
        funext j
        simp only [Pi.smul_apply, quasiCoeff, SetLike.val_smul, smul_eq_mul, mul_assoc,
          intervalIntegral.integral_const_mul, RingHom.id_apply] }
  have hC : Function.Injective C := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    refine Subtype.ext (quasiPeriodicEntire_eq_zero hL hN f.2 fun j hj => ?_)
    exact congrFun hf ⟨j, hj⟩
  have : FiniteDimensional ℂ (quasiPeriodicEntire L H N a b) :=
    FiniteDimensional.of_injective C hC
  refine le_antisymm ?_ ?_
  · simpa using LinearMap.finrank_le_finrank_of_injective hC
  · have h : LinearIndependent ℂ fun j : Fin N =>
        (⟨thetaSolution L H N a b j, thetaSolution_mem hL hH hN j⟩ :
          quasiPeriodicEntire L H N a b) :=
      LinearIndependent.of_comp (quasiPeriodicEntire L H N a b).subtype
        (linearIndependent_thetaSolution hL hH hN)
    simpa using h.fintype_card_le_finrank

end PhysicsMath.Mathematics
