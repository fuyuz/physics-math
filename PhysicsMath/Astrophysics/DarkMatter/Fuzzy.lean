module

public import PhysicsMath.Astrophysics.StructureFormation.Jeans

/-!
# Very light dark matter: Jeans' instability of the Schrödinger–Newton equations

Bosons of very small mass in one state form a classical wave `ψ` with
`iħ ∂_t ψ = -(ħ²/2m) Δψ + m Φ ψ` in its own Newtonian field, `ΔΦ = 4π G m |ψ|²`. Linearized
about a constant density `ρ`, `ψ = √(ρ/m) (1 + a + i b)`, a plane wave with the wave number `k`
has the frequency

`ω² = (ħ k²/2m)² - 4π G ρ`.

Waves longer than the Jeans scale, `k < k_J = (16π G ρ m²/ħ²)^{1/4}`, grow; shorter ones
oscillate, held up by the "quantum pressure" (Hu, Barkana, Gruzinov).

No particle of dark matter has been observed.

## Physical assumptions
The Schrödinger equation with the Newtonian potential of the wave itself, and the **linearization**
about a uniform state, where the potential of the background is left out ("Jeans' swindle", as in
`StructureFormation/Jeans.lean`), are inputs: `IsLinearizedWave` is the linearized system.

## Main definitions
- `IsLinearizedWave G ρ m ħ a b Φ`
- `fuzzyFrequencySq`, `fuzzyJeansNumber`

## Main results
- `isLinearizedWave_wave_iff`
- `amplitude_deriv_deriv`: `f'' = -ω² f`, and `isLinearizedWave_of_amplitude`
- `fuzzyFrequencySq_neg_iff`: `ω² < 0 ↔ k < k_J`
- `exists_growing_wave`, `abs_amplitude_le`

## Not covered
The derivation of the linearized system from the nonlinear one; the equations of a fluid with the
quantum pressure; an expanding background.

## References
- W. Hu, R. Barkana, A. Gruzinov, *Fuzzy Cold Dark Matter: The Wave Properties of Ultralight
  Particles*, Phys. Rev. Lett. **85**, 1158 (2000), doi 10.1103/PhysRevLett.85.1158
-/

@[expose] public section

open Real PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open PhysicsMath.Astrophysics.StructureFormation
open scoped ContDiff

namespace PhysicsMath.Astrophysics.DarkMatter

/-- The real part `a` and imaginary part `b` of the relative perturbation of the wave function, and
the perturbation `Φ` of the potential, solve the **linearized** equations of Schrödinger and
Newton about the density `ρ`. -/
structure IsLinearizedWave (G ρ m ħ : ℝ) (a b Φ : ScalarField) : Prop where
  contDiff_re : ContDiff ℝ 1 a
  contDiff_im : ContDiff ℝ 1 b
  contDiff_potential : ContDiff ℝ 2 Φ
  /-- `ħ ∂_t a = -(ħ²/2m) Δb`. -/
  imaginary : ∀ x, ħ * partialDeriv 0 a x = -(ħ ^ 2 / (2 * m)) * spatialLaplacian b x
  /-- `ħ ∂_t b = (ħ²/2m) Δa - m Φ`. -/
  real : ∀ x, ħ * partialDeriv 0 b x = ħ ^ 2 / (2 * m) * spatialLaplacian a x - m * Φ x
  /-- `ΔΦ = 8π G ρ a`, since `m |ψ|² = ρ (1 + 2a)` to first order. -/
  poisson : ∀ x, spatialLaplacian Φ x = 8 * π * G * ρ * a x

/-- `ω² = (ħ k²/2m)² - 4π G ρ` for the squared wave number `k² = k2`. -/
noncomputable def fuzzyFrequencySq (G ρ m ħ k2 : ℝ) : ℝ :=
  (ħ * k2 / (2 * m)) ^ 2 - 4 * π * G * ρ

/-- The **Jeans wave number** `k_J = (16π G ρ m²/ħ²)^{1/4}`. -/
noncomputable def fuzzyJeansNumber (G ρ m ħ : ℝ) : ℝ := √√(16 * π * G * ρ * m ^ 2 / ħ ^ 2)

variable {G ρ m ħ : ℝ} {q : Fin 3 → ℝ} {f g h : ℝ → ℝ}

private theorem contDiff_time {n : ℕ∞ω} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n fun x : Event => f (x 0) :=
  hf.comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 0)

/-- The derivatives of `f(t) F(q·x)`. -/
private theorem partialDeriv_amplitude {F : ℝ → ℝ} {F' : ℝ} {x : Event}
    (hf : DifferentiableAt ℝ f (x 0))
    (hF : HasDerivAt F F' (wavePhase q 0 x)) (c : Fin 4) :
    partialDeriv c (fun y => f (y 0) * F (wavePhase q 0 y)) x
      = (if c = 0 then deriv f (x 0) else 0) * F (wavePhase q 0 x)
        + f (x 0) * (F' * wavePhase q 0 (Pi.single c 1)) := by
  have h1 : DifferentiableAt ℝ (fun y : Event => f (y 0)) x :=
    hf.comp x (differentiableAt_apply 0 x)
  have h2 : DifferentiableAt ℝ (fun y => F (wavePhase q 0 y)) x :=
    (hF.comp_hasFDerivAt x (wavePhase q 0).hasFDerivAt).differentiableAt
  have h3 : partialDeriv c (fun y => f (y 0)) x = if c = 0 then deriv f (x 0) else 0 := by
    have h4 : HasFDerivAt (fun y : Event => f (y 0)) (deriv f (x 0)
        • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) x :=
      hf.hasDerivAt.comp_hasFDerivAt (f := fun y : Event => y 0) x
        (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 4) x)
    rw [partialDeriv, h4.fderiv]
    simp [Pi.single_apply, eq_comm]
  have h5 : partialDeriv c (fun y => F (wavePhase q 0 y)) x
      = F' * wavePhase q 0 (Pi.single c 1) := by
    simpa using partialDeriv_wave hF 1 c
  rw [partialDeriv_mul h1 h2, h3, h5]

/-- The time derivative and the Laplacian of `f(t) cos(q·x)`. -/
private theorem operators_waveDensity (hf : Differentiable ℝ f) (x : Event) :
    partialDeriv 0 (waveDensity q f) x = deriv f (x 0) * cos (wavePhase q 0 x)
      ∧ spatialLaplacian (waveDensity q f) x
        = -((∑ i, q i ^ 2) * f (x 0)) * cos (wavePhase q 0 x) := by
  have h0 : ∀ (y : Event) (c : Fin 4), partialDeriv c (waveDensity q f) y
      = (if c = 0 then deriv f (y 0) else 0) * cos (wavePhase q 0 y)
        + f (y 0) * (-sin (wavePhase q 0 y) * wavePhase q 0 (Pi.single c 1)) := fun y c =>
    partialDeriv_amplitude (hf _) (hasDerivAt_cos _) c
  refine ⟨by rw [h0, ite_eq_left rfl, wavePhase_single_zero]; ring, ?_⟩
  have h1 : ∀ i : Fin 3, partialDeriv i.succ (waveDensity q f)
      = fun y => (fun t => -(f t * q i)) (y 0) * sin (wavePhase q 0 y) := fun i => by
    funext y
    rw [h0, ite_eq_right (Fin.succ_ne_zero i), wavePhase_single_succ]
    ring
  have h2 : ∀ i : Fin 3, partialDeriv i.succ (partialDeriv i.succ (waveDensity q f)) x
      = -(q i ^ 2 * f (x 0)) * cos (wavePhase q 0 x) := fun i => by
    rw [h1, partialDeriv_amplitude (f := fun t => -(f t * q i)) ((hf _).mul_const _).fun_neg
      (hasDerivAt_sin _), ite_eq_right (Fin.succ_ne_zero i), wavePhase_single_succ]
    ring
  simp only [spatialLaplacian, h2, Finset.sum_mul, ← Finset.sum_neg_distrib]

/-- **A plane wave** `a = f cos(q·x)`, `b = g cos(q·x)`, `Φ = h cos(q·x)` solves the linearized
equations exactly if `ħ f' = (ħ² q²/2m) g`, `ħ g' = -(ħ² q²/2m) f - m h` and
`q² h = -8π G ρ f`. -/
theorem isLinearizedWave_wave_iff (hq : q ≠ 0) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hh : ContDiff ℝ 2 h) :
    IsLinearizedWave G ρ m ħ (waveDensity q f) (waveDensity q g) (wavePotential q h)
      ↔ ∀ t, ħ * deriv f t = ħ ^ 2 * (∑ i, q i ^ 2) / (2 * m) * g t
        ∧ ħ * deriv g t = -(ħ ^ 2 * (∑ i, q i ^ 2) / (2 * m)) * f t - m * h t
        ∧ (∑ i, q i ^ 2) * h t = -(8 * π * G * ρ * f t) := by
  have hdf : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hdg : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hdh : Differentiable ℝ h := hh.differentiable two_ne_zero
  have hΦ : wavePotential q h = waveDensity q h := rfl
  have e1 : ∀ x, ħ * partialDeriv 0 (waveDensity q f) x
        - -(ħ ^ 2 / (2 * m)) * spatialLaplacian (waveDensity q g) x
      = (ħ * deriv f (x 0) - ħ ^ 2 * (∑ i, q i ^ 2) / (2 * m) * g (x 0))
        * cos (wavePhase q 0 x) := fun x => by
    rw [(operators_waveDensity hdf x).1, (operators_waveDensity hdg x).2]
    ring
  have e2 : ∀ x, ħ * partialDeriv 0 (waveDensity q g) x
        - (ħ ^ 2 / (2 * m) * spatialLaplacian (waveDensity q f) x - m * wavePotential q h x)
      = (ħ * deriv g (x 0) - (-(ħ ^ 2 * (∑ i, q i ^ 2) / (2 * m)) * f (x 0) - m * h (x 0)))
        * cos (wavePhase q 0 x) := fun x => by
    rw [(operators_waveDensity hdg x).1, (operators_waveDensity hdf x).2, wavePotential]
    ring
  have e3 : ∀ x, spatialLaplacian (wavePotential q h) x - 8 * π * G * ρ * waveDensity q f x
      = -((∑ i, q i ^ 2) * h (x 0) + 8 * π * G * ρ * f (x 0)) * cos (wavePhase q 0 x) :=
    fun x => by
    rw [hΦ, (operators_waveDensity hdh x).2, waveDensity]
    ring
  constructor
  · intro H t
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
    -- an event at the time `t` with phase `0`
    have hx : wavePhase q 0 (event t 0) = 0 := by
      simp [wavePhase_apply]
    have ht : (event t 0 : Event) 0 = t := rfl
    refine ⟨?_, ?_, ?_⟩
    · have h1 := e1 (event t 0)
      rwa [H.imaginary, sub_self, ht, hx, cos_zero, mul_one, eq_comm, sub_eq_zero] at h1
    · have h2 := e2 (event t 0)
      rwa [H.real, sub_self, ht, hx, cos_zero, mul_one, eq_comm, sub_eq_zero] at h2
    · have h3 := e3 (event t 0)
      rw [H.poisson, sub_self, ht, hx, cos_zero, mul_one, eq_comm, neg_eq_zero] at h3
      exact eq_neg_of_add_eq_zero_left h3
  · intro H
    refine
      { contDiff_re := (contDiff_time hf).mul contDiff_wavePhase.cos
        contDiff_im := (contDiff_time hg).mul contDiff_wavePhase.cos
        contDiff_potential := (contDiff_time hh).mul contDiff_wavePhase.cos
        imaginary := fun x => ?_
        real := fun x => ?_
        poisson := fun x => ?_ }
    · rw [← sub_eq_zero, e1, (H (x 0)).1, sub_self, zero_mul]
    · rw [← sub_eq_zero, e2, (H (x 0)).2.1, sub_self, zero_mul]
    · rw [← sub_eq_zero, e3, (H (x 0)).2.2, neg_add_cancel, neg_zero, zero_mul]

private theorem sum_sq_pos (hq : q ≠ 0) : 0 < ∑ i, q i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_iff.2 hi⟩

/-- **The equation of the density amplitude of a solution**: `f'' = -ω² f`. -/
theorem amplitude_deriv_deriv (hq : q ≠ 0) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 2 h)
    (H : IsLinearizedWave G ρ m ħ (waveDensity q f) (waveDensity q g) (wavePotential q h))
    (t : ℝ) :
    HasDerivAt (deriv f) (-fuzzyFrequencySq G ρ m ħ (∑ i, q i ^ 2) * f t) t := by
  have H' := (isLinearizedWave_wave_iff hq hf hg hh).1 H
  set k2 := ∑ i, q i ^ 2 with hk2
  have hk : k2 ≠ 0 := (sum_sq_pos hq).ne'
  have hd : deriv f = fun t => ħ * k2 / (2 * m) * g t := funext fun t => by
    have h1 := (H' t).1
    refine mul_left_cancel₀ hħ (h1.trans ?_)
    ring
  have h2 := (H' t).2.1
  have h3 : h t = -(8 * π * G * ρ * f t) / k2 := by
    rw [eq_div_iff hk, mul_comm]
    exact (H' t).2.2
  have hg' : deriv g t = -(ħ * k2 / (2 * m)) * f t + m * (8 * π * G * ρ * f t) / (ħ * k2) := by
    refine mul_left_cancel₀ hħ (h2.trans ?_)
    rw [h3]
    field_simp
    ring
  rw [hd]
  refine ((hg.differentiable one_ne_zero t).hasDerivAt.const_mul _).congr_deriv ?_
  rw [hg', fuzzyFrequencySq]
  field_simp
  ring

/-- **Every solution of `f'' = -ω² f` gives a wave**, with `g = 2m f'/(ħ q²)` and
`h = -8π G ρ f/q²`. -/
theorem isLinearizedWave_of_amplitude (hq : q ≠ 0) (hm : m ≠ 0) (hħ : ħ ≠ 0)
    (hf : ContDiff ℝ 2 f)
    (hosc : ∀ t, deriv (deriv f) t = -fuzzyFrequencySq G ρ m ħ (∑ i, q i ^ 2) * f t) :
    IsLinearizedWave G ρ m ħ (waveDensity q f)
      (waveDensity q fun t => 2 * m * deriv f t / (ħ * ∑ i, q i ^ 2))
      (wavePotential q fun t => -(8 * π * G * ρ * f t) / ∑ i, q i ^ 2) := by
  have hk := (sum_sq_pos hq).ne'
  have hf' : ContDiff ℝ 1 (deriv f) := by
    have h : ContDiff ℝ (1 + 1) f := by rwa [one_add_one_eq_two]
    exact (contDiff_succ_iff_deriv.1 h).2.2
  refine (isLinearizedWave_wave_iff hq (hf.of_le one_le_two)
    ((contDiff_const.mul hf').div_const _) ((contDiff_const.mul hf).neg.div_const _)).2
    fun t => ⟨?_, ?_, ?_⟩
  · field_simp
  · rw [deriv_div_const, deriv_const_mul _ (hf'.differentiable one_ne_zero t), hosc,
      fuzzyFrequencySq]
    field_simp
    ring
  · field_simp

/-! ### Stability and instability -/

/-- **The Jeans scale**: `ω² < 0` exactly for `k < k_J`. -/
theorem fuzzyFrequencySq_neg_iff {k : ℝ} (hG : 0 ≤ G) (hρ : 0 ≤ ρ) (hm : 0 < m) (hħ : 0 < ħ)
    (hk : 0 ≤ k) : fuzzyFrequencySq G ρ m ħ (k ^ 2) < 0 ↔ k < fuzzyJeansNumber G ρ m ħ := by
  have h1 : fuzzyFrequencySq G ρ m ħ (k ^ 2)
      = ħ ^ 2 / (4 * m ^ 2) * ((k ^ 2) ^ 2 - 16 * π * G * ρ * m ^ 2 / ħ ^ 2) := by
    rw [fuzzyFrequencySq]
    field_simp
    ring
  have h2 : 0 < ħ ^ 2 / (4 * m ^ 2) := by positivity
  have h3 : 0 ≤ 16 * π * G * ρ * m ^ 2 / ħ ^ 2 := by
    have := pi_pos
    positivity
  rw [h1, fuzzyJeansNumber, lt_sqrt hk, lt_sqrt (sq_nonneg k), ← sub_neg
    (a := (k ^ 2) ^ 2)]
  exact ⟨fun h => neg_of_mul_neg_right h h2.le, fun h => mul_neg_of_pos_of_neg h2 h⟩

/-- **Long waves grow exponentially**: for `ω² < 0` there is a solution with the density
amplitude `e^(γ t)`, `γ = √(-ω²)`. -/
theorem exists_growing_wave (hq : q ≠ 0) (hm : m ≠ 0) (hħ : ħ ≠ 0)
    (hneg : fuzzyFrequencySq G ρ m ħ (∑ i, q i ^ 2) < 0) :
    ∃ g h : ℝ → ℝ, IsLinearizedWave G ρ m ħ
      (waveDensity q fun t => exp (√(-fuzzyFrequencySq G ρ m ħ (∑ i, q i ^ 2)) * t))
      (waveDensity q g) (wavePotential q h) := by
  set γ := √(-fuzzyFrequencySq G ρ m ħ (∑ i, q i ^ 2)) with hγ
  have hγ2 : γ ^ 2 = -fuzzyFrequencySq G ρ m ħ (∑ i, q i ^ 2) := sq_sqrt (neg_pos.2 hneg).le
  have hd : ∀ t, HasDerivAt (fun t => exp (γ * t)) (γ * exp (γ * t)) t := fun t => by
    have h := ((hasDerivAt_id t).const_mul γ).exp
    simp only [id_eq, mul_one] at h
    exact h.congr_deriv (mul_comm _ _)
  have hd' : deriv (fun t => exp (γ * t)) = fun t => γ * exp (γ * t) :=
    funext fun t => (hd t).deriv
  refine ⟨_, _, isLinearizedWave_of_amplitude hq hm hħ (contDiff_const.mul contDiff_id).exp
    fun t => ?_⟩
  rw [hd', ((hd t).const_mul γ).deriv, ← hγ2]
  ring

/-- **Short waves oscillate**: for `ω² > 0` the density amplitude of every solution stays
bounded. -/
theorem abs_amplitude_le (hq : q ≠ 0) (hm : m ≠ 0) (hħ : ħ ≠ 0) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hh : ContDiff ℝ 2 h)
    (H : IsLinearizedWave G ρ m ħ (waveDensity q f) (waveDensity q g) (wavePotential q h))
    (hpos : 0 < fuzzyFrequencySq G ρ m ħ (∑ i, q i ^ 2)) (t : ℝ) :
    |f t| ≤ |f 0| + |deriv f 0| / √(fuzzyFrequencySq G ρ m ħ (∑ i, q i ^ 2)) :=
  abs_le_of_jeansFrequencySq_pos hpos
    (fun t => (hf.differentiable one_ne_zero t).hasDerivAt)
    (amplitude_deriv_deriv hq hm hħ hf hg hh H) t

end PhysicsMath.Astrophysics.DarkMatter
