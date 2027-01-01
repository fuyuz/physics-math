module

public import PhysicsMath.Mathematics.PartialDeriv
public import PhysicsMath.Mathematics.PlaneLinearModes
public import PhysicsMath.SoftMatter.OddMatter.OddElasticity

/-!
# Waves without inertia in an odd elastic solid

An overdamped solid, `Γ ∂_t u = div σ`, with the stress `oddStress B μ K A` of the displacement
gradient `∂_j u_i`. A plane wave `u = (p n + q n⊥) cos(k n · x)` with a unit vector `n` obeys

`d/dt (p, q) = -(k²/Γ) [[B + μ, K], [-(K + A), μ]] (p, q)`.

An overdamped solid with an energy only relaxes, as a gradient flow does (`TravellingStates.lean`);
an odd solid can oscillate without any inertia.

## Physical assumptions
The linear response `oddStress` and the friction `Γ` against the background are inputs that describe
the system.

## Main results
- `isOverdampedSolution_wave_iff`: a plane wave solves the equation iff its amplitudes solve the
  ordinary differential equation
- `waves_iff`: **there are growth rates that are not real iff `B² < 4 K (K + A)`**
- `isOverdampedSolution_oscillating`: the oscillating wave
- `waves_exceptional_unique`: at `B² = 4 K (K + A)` with `(K, A) ≠ (0, 0)` there is one
  eigenvector only (an exceptional point); `isOverdampedSolution_critical`
- `stable_iff`: **all growth rates have a negative real part iff `B + 2μ > 0` and
  `μ (B + μ) + K (K + A) > 0`**
- `rates_real_of_energy`: with an energy (`K = 0`) the rates are real

## Not covered
Inertia, boundaries (surface waves), and waves that are not plane waves.

## References
- C. Scheibner, A. Souslov, D. Banerjee, P. Surówka, W. T. M. Irvine, V. Vitelli, *Odd elasticity*,
  Nat. Phys. **16**, 475 (2020)
- M. Fruchart, C. Scheibner, V. Vitelli, *Odd viscosity and odd elasticity*, Annu. Rev. Condens.
  Matter Phys. **14**, 471 (2023)
-/

@[expose] public section

open Real Matrix PhysicsMath.Mathematics
open scoped Matrix

namespace PhysicsMath.SoftMatter.OddMatter

/-- A displacement field in the plane: `u t x i`. -/
abbrev PlaneDisplacement := ℝ → (Fin 2 → ℝ) → Fin 2 → ℝ

/-- The displacement gradient `G_ij = ∂_j u_i` at a fixed time. -/
noncomputable def planeGradient (w : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  of fun i j => partialDeriv j (fun y => w y i) x

/-- The force per area `∂_j σ_ij` of the odd elastic stress of the displacement `w`. -/
noncomputable def oddForce (B μ K A : ℝ) (w : (Fin 2 → ℝ) → Fin 2 → ℝ) (x : Fin 2 → ℝ)
    (i : Fin 2) : ℝ :=
  ∑ j, partialDeriv j (fun y => oddStress B μ K A (planeGradient w y) i j) x

/-- **A motion of the overdamped odd solid**, `Γ ∂_t u_i = ∂_j σ_ij`, twice continuously
differentiable in space. -/
structure IsOverdampedSolution (Γ B μ K A : ℝ) (u : PlaneDisplacement) : Prop where
  contDiff : ∀ t, ContDiff ℝ 2 (u t)
  eq : ∀ t x i, HasDerivAt (fun s => u s x i) (oddForce B μ K A (u t) x i / Γ) t

/-- The plane wave with the wave vector `k (c, s)`, longitudinal amplitude `a t 0` and transverse
amplitude `a t 1`. -/
noncomputable def oddWave (k c s : ℝ) (a : ℝ → Fin 2 → ℝ) : PlaneDisplacement :=
  fun t x => !![c, -s; s, c] *ᵥ a t * fun _ => cos (k * (c * x 0 + s * x 1))

/-- The matrix `[[B + μ, K], [-(K + A), μ]]` of the force on a plane wave. -/
def waveMatrix (B μ K A : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![B + μ, K; -(K + A), μ]

/-- The matrix of the equation of the amplitudes, `-(k²/Γ) waveMatrix`. -/
noncomputable def rateMatrix (Γ B μ K A k : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (-(k ^ 2 / Γ)) • waveMatrix B μ K A

variable {Γ B μ K A k c s : ℝ}

private theorem oddWave_apply (a : ℝ → Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) (i : Fin 2) :
    oddWave k c s a t x i
      = (!![c, -s; s, c] *ᵥ a t) i * cos (k * (c * x 0 + s * x 1)) := rfl

private theorem hasFDerivAt_phase (x : Fin 2 → ℝ) :
    HasFDerivAt (fun y : Fin 2 → ℝ => k * (c * y 0 + s * y 1))
      (k • (c • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0
        + s • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1)) x :=
  (((hasFDerivAt_apply 0 x).const_mul c).add ((hasFDerivAt_apply 1 x).const_mul s)).const_mul k

private theorem partialDeriv_trig {f : ℝ → ℝ} {f' : ℝ} (m : ℝ) (x : Fin 2 → ℝ) (j : Fin 2)
    (hf : HasDerivAt f f' (k * (c * x 0 + s * x 1))) :
    partialDeriv j (fun y => m * f (k * (c * y 0 + s * y 1))) x = m * f' * (k * ![c, s] j) := by
  have h := ((hf.comp_hasFDerivAt x (hasFDerivAt_phase x)).const_mul m)
  rw [partialDeriv, show (fun y : Fin 2 → ℝ => m * f (k * (c * y 0 + s * y 1)))
    = fun y => m * (f ∘ fun z : Fin 2 → ℝ => k * (c * z 0 + s * z 1)) y from rfl, h.fderiv]
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.proj_apply, Pi.single_eq_same, ne_eq, one_ne_zero, zero_ne_one,
      not_false_eq_true, Pi.single_eq_of_ne, smul_eq_mul, cons_val_zero, cons_val_one,
      cons_val_fin_one] <;> ring

private theorem oddStress_smul (r : ℝ) (G : Matrix (Fin 2) (Fin 2) ℝ) :
    oddStress B μ K A (r • G) = r • oddStress B μ K A G := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [oddStress, planeDilation, shearStraight, shearDiagonal] <;> ring

/-- The displacement gradient of a plane wave is `-k sin(k n · x)` times the dyad of the amplitude
vector and the direction `n`. -/
private theorem planeGradient_oddWave (a : ℝ → Fin 2 → ℝ) (t : ℝ) (x : Fin 2 → ℝ) :
    planeGradient (oddWave k c s a t) x
      = (-(k * sin (k * (c * x 0 + s * x 1))))
        • of fun i j => (!![c, -s; s, c] *ᵥ a t) i * ![c, s] j := by
  ext i j
  rw [planeGradient, of_apply]
  simp only [oddWave_apply]
  rw [partialDeriv_trig _ x j (hasDerivAt_cos _)]
  simp only [Matrix.smul_apply, of_apply, smul_eq_mul]
  ring

/-- **The stress of a dyad**: on the line with the normal `n = (c, s)` the stress of the dyad of the
rotated amplitude and `n` is the rotation of `waveMatrix` applied to the amplitude. -/
theorem oddStress_dyad_mulVec (h : c ^ 2 + s ^ 2 = 1) (a : Fin 2 → ℝ) :
    oddStress B μ K A (of fun i j => (!![c, -s; s, c] *ᵥ a) i * ![c, s] j) *ᵥ ![c, s]
      = !![c, -s; s, c] *ᵥ (waveMatrix B μ K A *ᵥ a) := by
  -- the response to `v ⊗ n` is obtained from that of `(p, q) ⊗ e₁` by rotation
  set g : Matrix (Fin 2) (Fin 2) ℝ := !![a 0, 0; a 1, 0] with hg
  have hrot : !![c, -s; s, c] * g * !![c, -s; s, c]ᵀ
      = of fun i j => (!![c, -s; s, c] *ᵥ a) i * ![c, s] j := by
    rw [conj_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [hg, mulVec, dotProduct, Fin.sum_univ_two, of_apply, cons_val',
        cons_val_zero, cons_val_fin_one, cons_val_one, Fin.zero_eta, Fin.mk_one] <;> ring
  have hR := stress_rotate B μ K A 0 0 h g
  rw [rotationStress_zero, rotationStress_zero, add_zero, add_zero, hrot] at hR
  have hn : !![c, -s; s, c]ᵀ *ᵥ ![c, s] = ![1, 0] := by
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
    · linear_combination h
    · ring
  have hg1 : oddStress B μ K A g *ᵥ ![1, 0] = waveMatrix B μ K A *ᵥ a := by
    ext i
    fin_cases i <;>
      simp [oddStress, waveMatrix, planeDilation, shearStraight, shearDiagonal, hg, mulVec,
        dotProduct, Fin.sum_univ_two] <;> ring
  rw [hR, ← mulVec_mulVec, hn, ← mulVec_mulVec, hg1]

/-- The force on a plane wave. -/
theorem oddForce_oddWave (h : c ^ 2 + s ^ 2 = 1) (a : ℝ → Fin 2 → ℝ) (t : ℝ)
    (x : Fin 2 → ℝ) (i : Fin 2) :
    oddForce B μ K A (oddWave k c s a t) x i
      = -(k ^ 2) * cos (k * (c * x 0 + s * x 1))
        * (!![c, -s; s, c] *ᵥ (waveMatrix B μ K A *ᵥ a t)) i := by
  set G₀ : Matrix (Fin 2) (Fin 2) ℝ :=
    of fun i j => (!![c, -s; s, c] *ᵥ a t) i * ![c, s] j with hG₀
  have hcomp : ∀ j, partialDeriv j
        (fun y => oddStress B μ K A (planeGradient (oddWave k c s a t) y) i j) x
      = oddStress B μ K A G₀ i j * (-(k * cos (k * (c * x 0 + s * x 1)))) * (k * ![c, s] j) := by
    intro j
    have hfun : (fun y => oddStress B μ K A (planeGradient (oddWave k c s a t) y) i j)
        = fun y => oddStress B μ K A G₀ i j * (fun z => -(k * sin z))
          (k * (c * y 0 + s * y 1)) := by
      funext y
      rw [planeGradient_oddWave, oddStress_smul, Matrix.smul_apply, smul_eq_mul, ← hG₀]
      ring
    rw [hfun]
    exact partialDeriv_trig _ x j (((hasDerivAt_sin _).const_mul k).neg)
  have hcol := congrFun (oddStress_dyad_mulVec (B := B) (μ := μ) (K := K) (A := A) h (a t)) i
  rw [← hG₀] at hcol
  rw [oddForce, Fin.sum_univ_two, hcomp, hcomp, ← hcol]
  simp only [mulVec, dotProduct, Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
  ring

theorem contDiff_oddWave (a : ℝ → Fin 2 → ℝ) (t : ℝ) : ContDiff ℝ 2 (oddWave k c s a t) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [oddWave_apply]
  fun_prop

/-- **Reduction to an ordinary differential equation**: the plane wave solves the equation of motion
if and only if its amplitudes solve `a' = rateMatrix a`. -/
theorem isOverdampedSolution_wave_iff (h : c ^ 2 + s ^ 2 = 1) (a : ℝ → Fin 2 → ℝ) :
    IsOverdampedSolution Γ B μ K A (oddWave k c s a)
      ↔ ∀ t, HasDerivAt a (rateMatrix Γ B μ K A k *ᵥ a t) t := by
  set R : Matrix (Fin 2) (Fin 2) ℝ := !![c, -s; s, c] with hR
  have hRR : Rᵀ * R = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hR, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first
      | linear_combination h
      | ring
  have hforce : ∀ t x i, oddForce B μ K A (oddWave k c s a t) x i / Γ
      = (R *ᵥ (rateMatrix Γ B μ K A k *ᵥ a t)) i * cos (k * (c * x 0 + s * x 1)) := by
    intro t x i
    rw [oddForce_oddWave h, rateMatrix, smul_mulVec, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro hs t
    have hRa : HasDerivAt (fun s => R *ᵥ a s) (R *ᵥ (rateMatrix Γ B μ K A k *ᵥ a t)) t := by
      refine hasDerivAt_pi.2 fun i => ?_
      have h0 := hs.eq t 0 i
      rw [hforce] at h0
      simpa only [oddWave_apply, Pi.zero_apply, mul_zero, add_zero, cos_zero, mul_one,
        ← hR] using h0
    have h2 := (LinearMap.toContinuousLinearMap Rᵀ.mulVecLin).hasFDerivAt.comp_hasDerivAt t hRa
    simp only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Function.comp_def,
      mulVec_mulVec, ← Matrix.mul_assoc, hRR, Matrix.one_mul, one_mulVec] at h2
    exact h2
  · intro ha
    refine ⟨contDiff_oddWave a, fun t x i => ?_⟩
    rw [hforce]
    have hRa := (LinearMap.toContinuousLinearMap R.mulVecLin).hasFDerivAt.comp_hasDerivAt t (ha t)
    simp only [LinearMap.coe_toContinuousLinearMap', mulVecLin_apply, Function.comp_def] at hRa
    simpa only [oddWave_apply, ← hR] using (hasDerivAt_pi.1 hRa i).mul_const _

theorem trace_rateMatrix : (rateMatrix Γ B μ K A k).trace = -(k ^ 2 / Γ) * (B + 2 * μ) := by
  simp only [rateMatrix, waveMatrix, trace_smul, trace_fin_two_of, smul_eq_mul]
  ring

theorem det_rateMatrix :
    (rateMatrix Γ B μ K A k).det = (k ^ 2 / Γ) ^ 2 * (μ * (B + μ) + K * (K + A)) := by
  simp only [rateMatrix, waveMatrix, det_smul, det_fin_two_of, Fintype.card_fin]
  ring

/-- The discriminant of the rates: `(k²/Γ)² (B² - 4 K (K + A))`. -/
theorem planeDisc_rateMatrix :
    planeDisc (rateMatrix Γ B μ K A k) = (k ^ 2 / Γ) ^ 2 * (B ^ 2 - 4 * (K * (K + A))) := by
  rw [planeDisc, trace_rateMatrix, det_rateMatrix]
  ring

/-- **Waves without inertia**: there is a growth rate that is not real if and only if
`B² < 4 K (K + A)`. -/
theorem waves_iff (hΓ : Γ ≠ 0) (hk : k ≠ 0) :
    (∃ lam : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (rateMatrix Γ B μ K A k).map Complex.ofReal *ᵥ v = lam • v) ∧ lam.im ≠ 0)
      ↔ B ^ 2 < 4 * (K * (K + A)) := by
  simp only [exists_mode_iff]
  have hp : 0 < (k ^ 2 / Γ) ^ 2 := by
    have : k ^ 2 / Γ ≠ 0 := div_ne_zero (pow_ne_zero 2 hk) hΓ
    positivity
  rw [exists_nonreal_rate_iff, planeDisc_rateMatrix]
  constructor
  · intro h
    have := neg_of_mul_neg_right h hp.le
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hp (by linarith)

/-- **The oscillating wave**: for `B² < 4 K (K + A)` and every initial amplitude `v` there is a
solution that oscillates with the frequency `ω = (k²/Γ) √(4 K (K + A) - B²) / 2` while its size
changes with the rate `-(k²/Γ)(B + 2μ)/2`. -/
theorem isOverdampedSolution_oscillating (h : c ^ 2 + s ^ 2 = 1) (hΓ : Γ ≠ 0) (hk : k ≠ 0)
    (hw : B ^ 2 < 4 * (K * (K + A))) (v : Fin 2 → ℝ) :
    IsOverdampedSolution Γ B μ K A (oddWave k c s fun t =>
      rexp (-(k ^ 2 / Γ) * (B + 2 * μ) / 2 * t)
        • (cos (k ^ 2 / Γ * √(4 * (K * (K + A)) - B ^ 2) / 2 * t) • v
          + (sin (k ^ 2 / Γ * √(4 * (K * (K + A)) - B ^ 2) / 2 * t)
              / (k ^ 2 / Γ * √(4 * (K * (K + A)) - B ^ 2) / 2))
            • (traceShift (rateMatrix Γ B μ K A k) *ᵥ v))) := by
  have hpos : 0 < 4 * (K * (K + A)) - B ^ 2 := by linarith
  have hω : k ^ 2 / Γ * √(4 * (K * (K + A)) - B ^ 2) / 2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (div_ne_zero (pow_ne_zero 2 hk) hΓ) (Real.sqrt_pos.2 hpos).ne')
      two_ne_zero
  have hω2 : (k ^ 2 / Γ * √(4 * (K * (K + A)) - B ^ 2) / 2) ^ 2
      = -(planeDisc (rateMatrix Γ B μ K A k) / 4) := by
    rw [planeDisc_rateMatrix, div_pow, mul_pow, Real.sq_sqrt hpos.le]
    ring
  refine (isOverdampedSolution_wave_iff h _).2 fun t => ?_
  have ht := hasDerivAt_oscillating (M := rateMatrix Γ B μ K A k) hω hω2 v t
  rwa [trace_rateMatrix] at ht

/-- **At the exceptional point** `B² = 4 K (K + A)`, unless `K = A = 0`, all eigenvectors of the
rate matrix are proportional. -/
theorem waves_exceptional_unique (hΓ : Γ ≠ 0) (hk : k ≠ 0) (he : B ^ 2 = 4 * (K * (K + A)))
    (hne : K ≠ 0 ∨ A ≠ 0) {lam nu : ℝ} {v w : Fin 2 → ℝ} (hv0 : v ≠ 0)
    (hv : rateMatrix Γ B μ K A k *ᵥ v = lam • v) (hw0 : w ≠ 0)
    (hw : rateMatrix Γ B μ K A k *ᵥ w = nu • w) : ∃ r : ℝ, w = r • v := by
  refine eigenvector_unique_of_planeDisc_eq_zero ?_ ?_ hv0 hv hw0 hw
  · rw [planeDisc_rateMatrix, he, sub_self, mul_zero]
  · intro h0
    have hr : -(k ^ 2 / Γ) ≠ 0 := neg_ne_zero.2 (div_ne_zero (pow_ne_zero 2 hk) hΓ)
    have h01 := congrFun₂ h0 0 1
    have h10 := congrFun₂ h0 1 0
    simp [traceShift, rateMatrix, waveMatrix, hΓ, hk] at h01 h10
    rcases hne with hK | hA
    · exact hK (by linarith)
    · exact hA (by linarith)

/-- At the exceptional point there are waves `e^{γt} (v + t N v)`. -/
theorem isOverdampedSolution_critical (h : c ^ 2 + s ^ 2 = 1) (he : B ^ 2 = 4 * (K * (K + A)))
    (v : Fin 2 → ℝ) :
    IsOverdampedSolution Γ B μ K A (oddWave k c s fun t =>
      rexp (-(k ^ 2 / Γ) * (B + 2 * μ) / 2 * t)
        • (v + t • (traceShift (rateMatrix Γ B μ K A k) *ᵥ v))) := by
  refine (isOverdampedSolution_wave_iff h _).2 fun t => ?_
  have hd : planeDisc (rateMatrix Γ B μ K A k) = 0 := by
    rw [planeDisc_rateMatrix, he, sub_self, mul_zero]
  have ht := hasDerivAt_critical (M := rateMatrix Γ B μ K A k) hd v t
  rwa [trace_rateMatrix] at ht

/-- **Stability**: all growth rates have a negative real part if and only if `B + 2μ > 0` and
`μ (B + μ) + K (K + A) > 0`. -/
theorem stable_iff (hΓ : 0 < Γ) (hk : k ≠ 0) :
    (∀ lam : ℂ, (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        (rateMatrix Γ B μ K A k).map Complex.ofReal *ᵥ v = lam • v) → lam.re < 0)
      ↔ 0 < B + 2 * μ ∧ 0 < μ * (B + μ) + K * (K + A) := by
  simp only [exists_mode_iff]
  have hp : 0 < k ^ 2 / Γ := div_pos (by positivity) hΓ
  rw [forall_rate_re_neg_iff, trace_rateMatrix, det_rateMatrix, neg_mul, neg_lt_zero,
    mul_pos_iff_of_pos_left hp, mul_pos_iff_of_pos_left (pow_pos hp 2)]

/-- **An equilibrium solid cannot oscillate**: with `K = 0`, in particular if there is an energy
(`symmetric_oddStress_iff`), all growth rates are real. -/
theorem rates_real_of_energy {lam : ℂ}
    (h : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      (rateMatrix Γ B μ 0 A k).map Complex.ofReal *ᵥ v = lam • v) : lam.im = 0 := by
  by_contra him
  have hd : planeDisc (rateMatrix Γ B μ 0 A k) < 0 :=
    exists_nonreal_rate_iff.1 ⟨lam, (exists_mode_iff _).1 h, him⟩
  rw [planeDisc_rateMatrix, zero_mul, mul_zero, sub_zero] at hd
  exact absurd hd (not_lt.2 (by positivity))

end PhysicsMath.SoftMatter.OddMatter
