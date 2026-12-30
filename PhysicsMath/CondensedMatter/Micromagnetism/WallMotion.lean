module

public import PhysicsMath.CondensedMatter.Micromagnetism.Basic
public import PhysicsMath.CondensedMatter.Micromagnetism.DomainWall
public import PhysicsMath.StatisticalMechanics.SelfOrganization.Synchronization.Adler

/-!
# The motion of a domain wall: Walker's solution and Walker's breakdown

A wall in the field `B e_z`, with a further anisotropy `K_⊥ m_y²` that opposes a turn of the wall
out of its plane. The energy per area is `∫ A |m'|² + K (1 - m_z²) + K_⊥ m_y² - M B m_z`, and `m`
moves by the equation of Landau, Lifshitz and Gilbert in the field `-(1/M) δE/δm`. Set
`B_W = α K_⊥ / M`.

For `sin 2φ = B / B_W` the wall of width `Δ = √(A/(K + K_⊥ sin² φ))` with the fixed azimuth `φ`
moves with the velocity `-γBΔ/α` (Schryer and Walker). A solution of this form exists exactly for
`|B| ≤ B_W`. Without `K_⊥` the wall turns in every field and is slower by the factor
`α²/(1 + α²)`. For `K_⊥ ≪ K` and `B > B_W` the equations of Slonczewski for the centre and the
azimuth give the mean velocity `-(γΔ/α)(B - √(B² - B_W²)/(1 + α²))`, which falls when the field
grows just above `B_W`.

## Physical assumptions
The equation of motion, the energy of the texture and, for the motion above `B_W`, the equations of
Slonczewski at fixed width (`IsSlonczewskiSolution`) are inputs that describe the model. That the
equations of Slonczewski approximate the equation of motion is not derived;
`isGilbert_movingWall_iff` shows which term of the exact equation they drop.

Not covered: stability of these solutions, the demagnetizing field other than `K_⊥`, walls that are
not flat, pinning, and the motion driven by currents (see `Currents.lean`).

## Main definitions
- `wallField`, `IsWallSolution`, `movingWall Δ X φ`, `IsSlonczewskiSolution`

## Main results
- `isGilbert_movingWall_iff`: the equation of motion for the profile
- `isWallSolution_walker_iff`, `exists_walker_iff`: Walker's solution and breakdown
- `isWallSolution_turning`: the turning wall without `K_⊥`
- `IsSlonczewskiSolution.tendsto_velocity`, `strictAntiOn_meanSpeed`

## References
- N. L. Schryer, L. R. Walker, *The motion of 180° domain walls in uniform dc magnetic fields*,
  J. Appl. Phys. **45**, 5406 (1974)
-/

@[expose] public section

open Real Matrix Filter Set PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.SelfOrganization
open scoped Topology

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The effective field `-(1/M) δE/δm` of a wall:
`(2A m'' + 2K m_z e_z - 2K_⊥ m_y e_y)/M + B e_z`. -/
noncomputable def wallField (M A K Kp B : ℝ) (m : ℝ → Fin 3 → ℝ) (x : ℝ) : Fin 3 → ℝ :=
  ![2 * A * deriv (deriv m) x 0 / M,
    (2 * A * deriv (deriv m) x 1 - 2 * Kp * m x 1) / M,
    (2 * A * deriv (deriv m) x 2 + 2 * K * m x 2) / M + B]

/-- A solution `m t x` of the equation of motion of the wall. -/
structure IsWallSolution (γ α M A K Kp B : ℝ) (m : ℝ → ℝ → Fin 3 → ℝ) : Prop where
  /-- The field is twice continuously differentiable in space at every time. -/
  contDiff : ∀ t, ContDiff ℝ 2 (m t)
  /-- It is differentiable in time at every point. -/
  differentiable : ∀ x t, DifferentiableAt ℝ (fun s => m s x) t
  /-- The equation of Landau, Lifshitz and Gilbert. -/
  equation : ∀ t x, GilbertAt γ α (m t x) (wallField M A K Kp B (m t) x) 0
    (deriv (fun s => m s x) t)

/-- The wall profile with the width `Δ`, the centre `X t` and the azimuth `φ t`. -/
noncomputable def movingWall (Δ : ℝ) (X φ : ℝ → ℝ) (t x : ℝ) : Fin 3 → ℝ :=
  wallProfile Δ (X t) (φ t) x

/-- The second derivative of `sphereProfile u ψ` with respect to `u`. -/
private noncomputable def profileDuu (u ψ : ℝ) : Fin 3 → ℝ :=
  -Real.tanh u • sphereProfileDu u ψ - (1 / cosh u ^ 2) • sphereProfile u ψ

private theorem hasDerivAt_sphereProfileDu (u ψ : ℝ) :
    HasDerivAt (fun u => sphereProfileDu u ψ) (profileDuu u ψ) u := by
  have hc := (cosh_pos u).ne'
  have h1 : HasDerivAt (fun u => Real.tanh u / cosh u)
      ((1 / cosh u ^ 2 * cosh u - Real.tanh u * sinh u) / cosh u ^ 2) u :=
    (hasDerivAt_tanh u).div (hasDerivAt_cosh u) hc
  have h2 := cosh_sq_sub_sinh_sq u
  refine hasDerivAt_pi.2 fun i => ?_
  fin_cases i <;>
    simp only [sphereProfileDu, profileDuu, sphereProfile, Fin.reduceFinMk, cons_val,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  · have h := ((h1.mul_const (cos ψ)).neg)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp only [Pi.neg_apply]
      ring
    · rw [tanh_eq_sinh_div_cosh]
      field_simp
      ring
  · have h := ((h1.mul_const (sin ψ)).neg)
    refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)).congr_deriv ?_
    · simp only [Pi.neg_apply]
      ring
    · rw [tanh_eq_sinh_div_cosh]
      field_simp
      ring
  · refine (((hasDerivAt_const u (1 : ℝ)).div ((hasDerivAt_cosh u).pow 2)
      (pow_ne_zero 2 hc))).congr_deriv ?_
    rw [tanh_eq_sinh_div_cosh]
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    field_simp
    ring

private theorem deriv_deriv_wallProfile (Δ x₀ φ x : ℝ) :
    deriv (deriv (wallProfile Δ x₀ φ)) x
      = (Δ⁻¹ * Δ⁻¹) • profileDuu ((x - x₀) / Δ) φ := by
  have e : deriv (wallProfile Δ x₀ φ) = fun x => Δ⁻¹ • sphereProfileDu ((x - x₀) / Δ) φ :=
    funext fun x => (hasDerivAt_wallProfile Δ x₀ φ x).deriv
  have hu : HasDerivAt (fun x => (x - x₀) / Δ) Δ⁻¹ x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const x₀).div_const Δ
  rw [e, mul_smul]
  exact (((hasDerivAt_sphereProfileDu _ φ).scomp x hu).const_smul Δ⁻¹).deriv

private theorem cross_sphereProfileDu (u ψ : ℝ) :
    sphereProfile u ψ ⨯₃ sphereProfileDu u ψ = -sphereProfileDpsi u ψ ∧
      sphereProfile u ψ ⨯₃ sphereProfileDpsi u ψ = sphereProfileDu u ψ := by
  have hc := (cosh_pos u).ne'
  have h1 := cosh_sq_sub_sinh_sq u
  have h2 := sin_sq_add_cos_sq ψ
  constructor <;> funext i <;> fin_cases i <;>
    simp only [sphereProfile, sphereProfileDu, sphereProfileDpsi, cross_apply, Fin.reduceFinMk,
      cons_val, Pi.neg_apply, tanh_eq_sinh_div_cosh] <;>
    field_simp
  · linear_combination (-sin ψ) * h1
  · linear_combination (cos ψ) * h1
  · ring
  · ring
  · ring
  · linear_combination h2

private theorem smul_add_smul_eq_iff (u ψ a b c d : ℝ) :
    a • sphereProfileDu u ψ + b • sphereProfileDpsi u ψ
        = c • sphereProfileDu u ψ + d • sphereProfileDpsi u ψ ↔ a = c ∧ b = d := by
  have hc := (cosh_pos u).ne'
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h2 := congrFun h 2
  simp only [sphereProfileDu, sphereProfileDpsi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cons_val, mul_zero, add_zero] at h2
  have hac : a = c := mul_right_cancel₀ (one_div_ne_zero (pow_ne_zero 2 hc)) h2
  refine ⟨hac, ?_⟩
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp only [sphereProfileDu, sphereProfileDpsi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cons_val, hac] at h0 h1
  have h3 : (b - d) * sin ψ = 0 := by
    field_simp at h0
    linear_combination -h0
  have h4 : (b - d) * cos ψ = 0 := by
    field_simp at h1
    linear_combination h1
  have h5 : b - d = 0 := by
    linear_combination (sin ψ) * h3 + (cos ψ) * h4 - (b - d) * sin_sq_add_cos_sq ψ
  linear_combination h5

/-- **The equation of motion for a wall profile** with the centre velocity `c` and the azimuthal
velocity `w`. It holds at a point exactly if, with `W = 2(K + K_⊥ sin² φ - A/Δ²)/M`,
`w - αc/Δ = γ (B + W tanh u)` and `c/Δ + αw = -γ (K_⊥/M) sin 2φ`. -/
theorem isGilbert_movingWall_iff (γ α M A K Kp B Δ x₀ φ x c w : ℝ) :
    GilbertAt γ α (wallProfile Δ x₀ φ x) (wallField M A K Kp B (wallProfile Δ x₀ φ) x) 0
        ((-c / Δ) • sphereProfileDu ((x - x₀) / Δ) φ + w • sphereProfileDpsi ((x - x₀) / Δ) φ)
      ↔ w - α * c / Δ = γ * (B + 2 * (K + Kp * sin φ ^ 2 - A / Δ ^ 2) / M
            * Real.tanh ((x - x₀) / Δ)) ∧
        c / Δ + α * w = -(γ * (Kp / M) * sin (2 * φ)) := by
  set u := (x - x₀) / Δ with hu
  set hn := B + 2 * (K + Kp * sin φ ^ 2 - A / Δ ^ 2) / M * Real.tanh u with hhn
  set hp := -(2 * Kp * sin φ * cos φ / M) with hhp
  have hm : wallProfile Δ x₀ φ x = sphereProfile u φ := rfl
  have hfield : ∃ l : ℝ, wallField M A K Kp B (wallProfile Δ x₀ φ) x
      = hn • sphereProfileDu u φ + hp • sphereProfileDpsi u φ + l • sphereProfile u φ := by
    refine ⟨B * Real.tanh u + (-(2 * A / Δ ^ 2 / cosh u ^ 2) + 2 * K * Real.tanh u ^ 2
      - 2 * Kp * sin φ ^ 2 / cosh u ^ 2) / M, funext fun i => ?_⟩
    have hc := (cosh_pos u).ne'
    have h1 := cosh_sq_sub_sinh_sq u
    have h2 := sin_sq_add_cos_sq φ
    fin_cases i <;>
      simp only [wallField, deriv_deriv_wallProfile, hm, ← hu, profileDuu, hhn, hhp,
        sphereProfile, sphereProfileDu, sphereProfileDpsi, Fin.reduceFinMk, cons_val,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, tanh_eq_sinh_div_cosh] <;>
      field_simp
    · linear_combination (-(2 * Kp * cos φ * sin φ ^ 2 / M)) * h1
    · linear_combination (2 * Kp * sin φ * cosh u ^ 2 / M) * h2
        - (2 * Kp * sin φ ^ 3 / M) * h1
    · linear_combination (B * cosh u + 2 * K * sinh u / M) * h1
  obtain ⟨l, hl⟩ := hfield
  obtain ⟨c1, c2⟩ := cross_sphereProfileDu u φ
  have hcross : wallProfile Δ x₀ φ x ⨯₃ wallField M A K Kp B (wallProfile Δ x₀ φ) x
      = hp • sphereProfileDu u φ - hn • sphereProfileDpsi u φ := by
    rw [hm, hl]
    simp only [map_add, map_smul, c1, c2, cross_self, smul_zero, add_zero]
    module
  have hv : wallProfile Δ x₀ φ x
      ⨯₃ ((-c / Δ) • sphereProfileDu u φ + w • sphereProfileDpsi u φ)
      = w • sphereProfileDu u φ + (c / Δ) • sphereProfileDpsi u φ := by
    rw [hm]
    simp only [map_add, map_smul, c1, c2]
    module
  have e : -γ • (hp • sphereProfileDu u φ - hn • sphereProfileDpsi u φ)
        + α • (w • sphereProfileDu u φ + (c / Δ) • sphereProfileDpsi u φ) + 0
      = (-γ * hp + α * w) • sphereProfileDu u φ
        + (γ * hn + α * (c / Δ)) • sphereProfileDpsi u φ := by
    module
  rw [GilbertAt, hcross, hv, e, smul_add_smul_eq_iff, and_comm]
  have e1 : -γ * hp = γ * (Kp / M) * sin (2 * φ) := by
    rw [hhp, sin_two_mul]
    ring
  rw [e1, neg_div, mul_div_assoc]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

private theorem hasDerivAt_movingWall {Δ c w t x : ℝ} {X φ : ℝ → ℝ} (hX : HasDerivAt X c t)
    (hφ : HasDerivAt φ w t) :
    HasDerivAt (fun s => movingWall Δ X φ s x)
      ((-c / Δ) • sphereProfileDu ((x - X t) / Δ) (φ t)
        + w • sphereProfileDpsi ((x - X t) / Δ) (φ t)) t :=
  hasDerivAt_sphereProfile ((hX.const_sub x).div_const Δ) hφ

private theorem contDiff_wallProfile_two (Δ x₀ φ : ℝ) : ContDiff ℝ 2 (wallProfile Δ x₀ φ) := by
  have hu : ContDiff ℝ 2 fun x : ℝ => (x - x₀) / Δ := by fun_prop
  have hc : ∀ x : ℝ, cosh ((x - x₀) / Δ) ≠ 0 := fun x => (cosh_pos _).ne'
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [wallProfile, sphereProfile, Fin.reduceFinMk, cons_val]
  · exact contDiff_const.div hu.cosh hc
  · exact contDiff_const.div hu.cosh hc
  · simp only [tanh_eq_sinh_div_cosh]
    exact hu.sinh.div hu.cosh hc

/-- A wall profile with a moving centre and azimuth solves the equation of motion exactly if the
two equations of `isGilbert_movingWall_iff` hold everywhere. -/
theorem isWallSolution_movingWall_iff {γ α M A K Kp B Δ : ℝ} {X φ X' φ' : ℝ → ℝ}
    (hX : ∀ t, HasDerivAt X (X' t) t) (hφ : ∀ t, HasDerivAt φ (φ' t) t) :
    IsWallSolution γ α M A K Kp B (movingWall Δ X φ) ↔ ∀ t x,
      φ' t - α * X' t / Δ = γ * (B + 2 * (K + Kp * sin (φ t) ^ 2 - A / Δ ^ 2) / M
          * Real.tanh ((x - X t) / Δ)) ∧
        X' t / Δ + α * φ' t = -(γ * (Kp / M) * sin (2 * φ t)) := by
  have key : ∀ t x, GilbertAt γ α (movingWall Δ X φ t x)
      (wallField M A K Kp B (movingWall Δ X φ t) x) 0
      (deriv (fun s => movingWall Δ X φ s x) t) ↔
        (φ' t - α * X' t / Δ = γ * (B + 2 * (K + Kp * sin (φ t) ^ 2 - A / Δ ^ 2) / M
            * Real.tanh ((x - X t) / Δ)) ∧
          X' t / Δ + α * φ' t = -(γ * (Kp / M) * sin (2 * φ t))) := fun t x => by
    rw [(hasDerivAt_movingWall (hX t) (hφ t)).deriv]
    exact isGilbert_movingWall_iff γ α M A K Kp B Δ (X t) (φ t) x (X' t) (φ' t)
  exact ⟨fun h t x => (key t x).1 (h.equation t x), fun h =>
    ⟨fun t => contDiff_wallProfile_two _ _ _,
      fun x t => (hasDerivAt_movingWall (hX t) (hφ t)).differentiableAt,
      fun t x => (key t x).2 (h t x)⟩⟩

/-- **Walker's solution**: the profile with the fixed azimuth `φ`, the width `Δ` and the centre
`vt` solves the equation of motion exactly if `Δ² = A/(K + K_⊥ sin² φ)`,
`sin 2φ = B/B_W` with `B_W = αK_⊥/M`, and `v = -γBΔ/α`. -/
theorem isWallSolution_walker_iff {γ α M A K Kp B Δ v φ : ℝ} (hγ : γ ≠ 0) (hα : α ≠ 0)
    (hM : M ≠ 0) (hA : 0 < A) (hK : 0 < K) (hKp : 0 < Kp) (hΔ : 0 < Δ) :
    IsWallSolution γ α M A K Kp B (movingWall Δ (fun t => v * t) fun _ => φ) ↔
      Δ = √(A / (K + Kp * sin φ ^ 2)) ∧ sin (2 * φ) = B / (α * Kp / M) ∧
        v = -(γ * B * Δ / α) := by
  have hX : ∀ t : ℝ, HasDerivAt (fun t => v * t) v t := fun t => by
    simpa using (hasDerivAt_id t).const_mul v
  rw [isWallSolution_movingWall_iff (X' := fun _ => v) (φ' := fun _ => 0) hX
    fun t => hasDerivAt_const t φ]
  have hD : 0 < K + Kp * sin φ ^ 2 := by positivity
  have hwidth : Δ = √(A / (K + Kp * sin φ ^ 2)) ↔ K + Kp * sin φ ^ 2 - A / Δ ^ 2 = 0 := by
    rw [eq_comm, sqrt_eq_iff_eq_sq (div_pos hA hD).le hΔ.le, sub_eq_zero, div_eq_iff hD.ne',
      eq_div_iff (pow_ne_zero 2 hΔ.ne'), eq_comm, mul_comm]
  rw [hwidth]
  constructor
  · intro h
    obtain ⟨h0, h0'⟩ := h 0 0
    obtain ⟨h1, -⟩ := h 0 Δ
    simp only [mul_zero, sub_zero, zero_div, Real.tanh_zero, add_zero, zero_sub] at h0 h0' h1
    rw [div_self hΔ.ne'] at h1
    have hW : K + Kp * sin φ ^ 2 - A / Δ ^ 2 = 0 := by
      have h2 : γ * (2 * (K + Kp * sin φ ^ 2 - A / Δ ^ 2) / M * Real.tanh 1) = 0 := by
        linear_combination h0 - h1
      have h3 : Real.tanh 1 ≠ 0 := by
        rw [← Real.tanh_zero]
        exact (strictMono_tanh one_pos).ne'
      rw [mul_eq_zero, or_iff_right hγ, mul_eq_zero, or_iff_left h3, div_eq_zero_iff,
        or_iff_left hM, mul_eq_zero, or_iff_right two_ne_zero] at h2
      exact h2
    have hv : v = -(γ * B * Δ / α) := by
      field_simp at h0 ⊢
      linear_combination -h0
    refine ⟨hW, ?_, hv⟩
    rw [hv] at h0'
    field_simp at h0' ⊢
    linear_combination h0'
  · rintro ⟨hW, hs, hv⟩ t x
    rw [hW, hs, hv]
    constructor
    · field_simp
      ring
    · field_simp
      ring

/-- **Walker's breakdown**: a wall with a fixed azimuth and a constant velocity exists exactly for
`|B| ≤ B_W = αK_⊥/M`. -/
theorem exists_walker_iff {γ α M A K Kp B : ℝ} (hγ : γ ≠ 0) (hα : 0 < α) (hM : 0 < M)
    (hA : 0 < A) (hK : 0 < K) (hKp : 0 < Kp) :
    (∃ Δ v φ, 0 < Δ ∧
        IsWallSolution γ α M A K Kp B (movingWall Δ (fun t => v * t) fun _ => φ))
      ↔ |B| ≤ α * Kp / M := by
  have hW : 0 < α * Kp / M := by positivity
  constructor
  · rintro ⟨Δ, v, φ, hΔ, h⟩
    have h1 := ((isWallSolution_walker_iff hγ hα.ne' hM.ne' hA hK hKp hΔ).1 h).2.1
    have h2 := abs_sin_le_one (2 * φ)
    rwa [h1, abs_div, abs_of_pos hW, div_le_one hW] at h2
  · intro h
    have h1 : |B / (α * Kp / M)| ≤ 1 := by rwa [abs_div, abs_of_pos hW, div_le_one hW]
    set φ := arcsin (B / (α * Kp / M)) / 2 with hφ
    have hs : sin (2 * φ) = B / (α * Kp / M) := by
      rw [hφ, mul_div_cancel₀ _ two_ne_zero, sin_arcsin (abs_le.1 h1).1 (abs_le.1 h1).2]
    have hD : 0 < K + Kp * sin φ ^ 2 := by positivity
    have hΔ : 0 < √(A / (K + Kp * sin φ ^ 2)) := sqrt_pos.2 (div_pos hA hD)
    exact ⟨_, _, φ, hΔ,
      (isWallSolution_walker_iff hγ hα.ne' hM.ne' hA hK hKp hΔ).2 ⟨rfl, hs, rfl⟩⟩

/-- **Without `K_⊥` the wall turns**: in every field the profile of width `√(A/K)` with the centre
`-αγBΔt/(1 + α²)` and the azimuth `φ₀ + γBt/(1 + α²)` solves the equation of motion. Its velocity
is `α²/(1 + α²)` times Walker's velocity `-γBΔ/α`. -/
theorem isWallSolution_turning (γ α M B φ₀ : ℝ) {A K : ℝ} (hA : 0 < A) (hK : 0 < K) :
    IsWallSolution γ α M A K 0 B (movingWall √(A / K)
      (fun t => α ^ 2 / (1 + α ^ 2) * (-(γ * B * √(A / K) / α)) * t)
      fun t => φ₀ + γ * B / (1 + α ^ 2) * t) := by
  have hΔ : 0 < √(A / K) := sqrt_pos.2 (div_pos hA hK)
  have hX : ∀ c : ℝ, ∀ t : ℝ, HasDerivAt (fun t => c * t) c t := fun c t => by
    simpa using (hasDerivAt_id t).const_mul c
  rw [isWallSolution_movingWall_iff (fun t => hX _ t) fun t => (hX _ t).const_add φ₀]
  intro t x
  have hW : K + 0 * sin (φ₀ + γ * B / (1 + α ^ 2) * t) ^ 2 - A / √(A / K) ^ 2 = 0 := by
    rw [sq_sqrt (div_pos hA hK).le]
    field_simp
    ring
  have h1 : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  rw [hW]
  have hΔ' := hΔ.ne'
  generalize √(A / K) = Δ at hΔ' ⊢
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  constructor
  · field_simp
    ring
  · field_simp
    ring

/-! ### Above the breakdown -/

/-- The **equations of Slonczewski** for the centre `X` and the azimuth `φ` of a wall of fixed
width `Δ`, with `B_W = αK_⊥/M`: `(1 + α²) φ' = γ (B - B_W sin 2φ)` and `αX'/Δ = φ' - γB`. -/
def IsSlonczewskiSolution (γ α M Kp B Δ : ℝ) (X φ : ℝ → ℝ) : Prop :=
  ∀ t, ∃ X' φ', HasDerivAt X X' t ∧ HasDerivAt φ φ' t ∧
    (1 + α ^ 2) * φ' = γ * (B - α * Kp / M * sin (2 * φ t)) ∧ α * X' / Δ = φ' - γ * B

variable {γ α M Kp B Δ : ℝ} {X φ : ℝ → ℝ}

/-- Twice the azimuth solves Adler's equation. -/
theorem IsSlonczewskiSolution.isAdlerSolution (h : IsSlonczewskiSolution γ α M Kp B Δ X φ) :
    IsAdlerSolution (2 * γ * B / (1 + α ^ 2)) (2 * γ * (α * Kp / M) / (1 + α ^ 2))
      fun t => 2 * φ t := fun t => by
  obtain ⟨X', φ', -, hφ, h1, -⟩ := h t
  refine (hφ.const_mul 2).congr_deriv ?_
  have h2 : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
  have e : φ' = γ * (B - α * Kp / M * sin (2 * φ t)) / (1 + α ^ 2) := by
    rw [eq_div_iff h2, mul_comm]
    exact h1
  rw [adlerField, e]
  ring

/-- **The mean velocity above the breakdown**:
`X(t)/t → -(γΔ/α) (B - sign B · √(B² - B_W²)/(1 + α²))`. -/
theorem IsSlonczewskiSolution.tendsto_velocity (h : IsSlonczewskiSolution γ α M Kp B Δ X φ)
    (hγ : γ ≠ 0) (hα : α ≠ 0) (hΔ : Δ ≠ 0) (hB : |α * Kp / M| < |B|) :
    Tendsto (fun t => X t / t) atTop (𝓝 (-(γ * Δ / α)
      * (B - Real.sign B * √(B ^ 2 - (α * Kp / M) ^ 2) / (1 + α ^ 2)))) := by
  have hA : (0 : ℝ) < 1 + α ^ 2 := by positivity
  have hc : 2 * γ / (1 + α ^ 2) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hγ) hA.ne'
  have hK : |2 * γ * (α * Kp / M) / (1 + α ^ 2)| < |2 * γ * B / (1 + α ^ 2)| := by
    have e : ∀ y : ℝ, 2 * γ * y / (1 + α ^ 2) = 2 * γ / (1 + α ^ 2) * y := fun y => by ring
    rw [e, e, abs_mul, abs_mul]
    exact mul_lt_mul_of_pos_left hB (abs_pos.2 hc)
  have hdrift : driftFrequency (2 * γ * B / (1 + α ^ 2)) (2 * γ * (α * Kp / M) / (1 + α ^ 2))
      = 2 * γ / (1 + α ^ 2) * (Real.sign B * √(B ^ 2 - (α * Kp / M) ^ 2)) := by
    have e1 : (2 * γ * B / (1 + α ^ 2)) ^ 2 - (2 * γ * (α * Kp / M) / (1 + α ^ 2)) ^ 2
        = (2 * γ / (1 + α ^ 2)) ^ 2 * (B ^ 2 - (α * Kp / M) ^ 2) := by ring
    have e2 : Real.sign (2 * γ * B / (1 + α ^ 2)) * |2 * γ / (1 + α ^ 2)|
        = 2 * γ / (1 + α ^ 2) * Real.sign B := by
      have e : 2 * γ * B / (1 + α ^ 2) = 2 * γ / (1 + α ^ 2) * B := by ring
      rw [e]
      rcases lt_or_gt_of_ne hc with hc' | hc' <;> rcases lt_trichotomy B 0 with h | rfl | h
      · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg hc' h), Real.sign_of_neg h, abs_of_neg hc']
        ring
      · simp
      · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos hc' h), Real.sign_of_pos h, abs_of_neg hc']
        ring
      · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hc' h), Real.sign_of_neg h, abs_of_pos hc']
        ring
      · simp
      · rw [Real.sign_of_pos (mul_pos hc' h), Real.sign_of_pos h, abs_of_pos hc']
        ring
    rw [driftFrequency, e1, sqrt_mul (sq_nonneg _), sqrt_sq_eq_abs, ← mul_assoc, e2]
    ring
  have hφ := h.isAdlerSolution.tendsto_div hK
  rw [hdrift] at hφ
  -- the centre follows the azimuth
  have hd : ∀ t, HasDerivAt (fun t => X t - Δ / α * (φ t - γ * B * t)) 0 t := fun t => by
    obtain ⟨X', φ', hX, hφ', -, h2⟩ := h t
    refine (hX.sub ((hφ'.sub ((hasDerivAt_id t).const_mul (γ * B))).const_mul
      (Δ / α))).congr_deriv ?_
    rw [mul_one, ← h2]
    field_simp
    ring
  have hX : ∀ t, X t = (X 0 - Δ / α * φ 0) + Δ / α * (φ t - γ * B * t) := fun t => by
    have := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv)
      t 0
    linear_combination this
  have h0 : Tendsto (fun t : ℝ => (X 0 - Δ / α * φ 0) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h1 := h0.add (((hφ.div_const 2).sub_const (γ * B)).const_mul (Δ / α))
  have e : -(γ * Δ / α) * (B - Real.sign B * √(B ^ 2 - (α * Kp / M) ^ 2) / (1 + α ^ 2))
      = 0 + Δ / α * (2 * γ / (1 + α ^ 2) * (Real.sign B * √(B ^ 2 - (α * Kp / M) ^ 2)) / 2
        - γ * B) := by
    ring
  rw [e]
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [hX t]
  field_simp

/-- There are solutions of the equations of Slonczewski from every initial position and
azimuth. -/
theorem exists_isSlonczewskiSolution (γ M Kp B X₀ φ₀ : ℝ) (hα : α ≠ 0) (hΔ : Δ ≠ 0) :
    ∃ X φ, X 0 = X₀ ∧ φ 0 = φ₀ ∧ IsSlonczewskiSolution γ α M Kp B Δ X φ := by
  obtain ⟨ψ, h0, hψ⟩ := exists_isAdlerSolution (2 * γ * B / (1 + α ^ 2))
    (2 * γ * (α * Kp / M) / (1 + α ^ 2)) (2 * φ₀)
  refine ⟨fun t => X₀ + Δ / α * (ψ t / 2 - φ₀ - γ * B * t), fun t => ψ t / 2, ?_, ?_,
    fun t => ?_⟩
  · simp [h0]
  · simp [h0]
  have hφ := (hψ t).div_const 2
  refine ⟨_, _, ((((hφ.sub_const φ₀).sub ((hasDerivAt_id t).const_mul (γ * B))).const_mul
    (Δ / α)).const_add X₀), hφ, ?_, ?_⟩
  · have h2 : (1 + α ^ 2 : ℝ) ≠ 0 := by positivity
    rw [adlerField, mul_div_cancel₀ (ψ t) two_ne_zero]
    field_simp
  · field_simp

/-- **The wall gets slower** when the field grows just above the breakdown: the mean speed, in
units of `γΔ/α`, decreases for `B_W ≤ B ≤ B_W (1 + α²)/√((1 + α²)² - 1)`. -/
theorem strictAntiOn_meanSpeed {α BW : ℝ} (hα : α ≠ 0) (hBW : 0 < BW) :
    StrictAntiOn (fun B => B - √(B ^ 2 - BW ^ 2) / (1 + α ^ 2))
      (Icc BW (BW * (1 + α ^ 2) / √((1 + α ^ 2) ^ 2 - 1))) := by
  have hA : (1 : ℝ) < 1 + α ^ 2 := by
    have : 0 < α ^ 2 := by positivity
    linarith
  have hA2 : 0 < (1 + α ^ 2) ^ 2 - 1 := by nlinarith
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun B hB => ?_
  rw [interior_Icc] at hB
  have hB0 : 0 < B := hBW.trans hB.1
  have hr : 0 < B ^ 2 - BW ^ 2 := by nlinarith [hB.1]
  have hd : HasDerivAt (fun B => B - √(B ^ 2 - BW ^ 2) / (1 + α ^ 2))
      (1 - 2 * B / (2 * √(B ^ 2 - BW ^ 2)) / (1 + α ^ 2)) B := by
    have h := ((hasDerivAt_pow 2 B).sub_const (BW ^ 2)).sqrt hr.ne'
    refine ((hasDerivAt_id B).sub (h.div_const (1 + α ^ 2))).congr_deriv ?_
    push_cast
    ring
  rw [hd.deriv, mul_div_mul_left _ _ (two_ne_zero' ℝ), sub_neg, div_div,
    one_lt_div (mul_pos (sqrt_pos.2 hr) (by linarith))]
  have h1 := hB.2
  rw [lt_div_iff₀ (sqrt_pos.2 hA2)] at h1
  have h2 : B ^ 2 * ((1 + α ^ 2) ^ 2 - 1) < (BW * (1 + α ^ 2)) ^ 2 := by
    have h3 := pow_lt_pow_left₀ h1 (mul_nonneg hB0.le (sqrt_nonneg _)) two_ne_zero
    rwa [mul_pow, sq_sqrt hA2.le] at h3
  refine lt_of_pow_lt_pow_left₀ 2 hB0.le ?_
  rw [mul_pow, sq_sqrt hr.le]
  linear_combination h2

end PhysicsMath.CondensedMatter.Micromagnetism
