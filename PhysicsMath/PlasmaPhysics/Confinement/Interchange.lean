module

public import PhysicsMath.Mathematics.SpaceCurl

/-!
# A plasma supported against gravity by a magnetic field

An incompressible plasma of density `ρ` fills `z > 0` above a region `z < 0` without plasma, in the
gravity `g` towards `-z`. The field is horizontal and uniform, `B_p` in the plasma and `B_v` below,
and the difference of the total pressures supports the plasma. A ripple of the boundary with the
horizontal wave vector `k` and the height `h(t) cos(k·x)` obeys
`ρ h'' = (ρ g |k| - (k·B_p)² - (k·B_v)²) h`: the weight drives it and the bending of the field lines
opposes it. Waves with `k` across both fields grow at the rate `√(g|k|)` of Rayleigh and Taylor;
waves along the field are stable only if they are short.

## Physical assumptions
Ideal magnetohydrodynamics, **incompressible** and **linearized** about the static state
(`IsSupportedPlasmaMotion`): in the plasma `ρ ∂²ξ/∂t² = -∇Ptot + (B_p·∇)² ξ` and `∇·ξ = 0`, with `Ptot`
the change of the total pressure `p + B²/2`; below, the change of the field is `∇χ` with `Δχ = 0`.
On the boundary the field stays tangent to the displaced surface, `∂χ/∂z = (B_v·∇) ξ_z`, and the
total pressure is continuous on it, `Ptot - ρ g ξ_z = B_v·∇χ`. The linearization and these boundary
conditions are inputs and are not derived here.

## Main definitions
- `IsSupportedPlasmaMotion ρ g Bp Bv ξ Ptot χ`
- `rippleDisplacement`, `ripplePressure`, `ripplePotential`

## Main results
- `isSupportedPlasmaMotion_ripple_iff`: **the equation of motion of a ripple**
- `exists_growing_ripple`: it grows if `(k·B_p)² + (k·B_v)² < ρ g |k|`
- `exists_growing_ripple_across_field`: the rate `√(g|k|)` for `k ⊥ B_p, B_v`

## Not covered
- Compressible plasmas, the vacuum with a wall, other solutions than single Fourier modes.

## References
- M. Kruskal, M. Schwarzschild, *Some instabilities of a completely ionized plasma*, Proc. R. Soc.
  Lond. A **223**, 348 (1954)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

/-- The derivative `(B·∇) f` along a uniform field. -/
noncomputable def alongField (B : Fin 3 → ℝ) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ j, B j * partialDeriv j f x

/-- The linearized motion of an incompressible plasma in `z ≥ 0` with the uniform field `Bp`, above
a region `z ≤ 0` without plasma with the field `Bv`, in the gravity `g`: `ξ` is the displacement of
the plasma, `Ptot` the change of the total pressure and `∇χ` the change of the field below. -/
structure IsSupportedPlasmaMotion (ρ g : ℝ) (Bp Bv : Fin 3 → ℝ)
    (ξ : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (Ptot χ : ℝ → (Fin 3 → ℝ) → ℝ) : Prop where
  contDiff_displacement : ∀ t, ContDiff ℝ 2 (ξ t)
  contDiff_pressure : ∀ t, ContDiff ℝ 1 (Ptot t)
  contDiff_potential : ∀ t, ContDiff ℝ 2 (χ t)
  differentiable_time : ∀ x i, ContDiff ℝ 2 fun t => ξ t x i
  /-- `ρ ∂²ξ/∂t² = -∇Ptot + (B_p·∇)² ξ` in the plasma. -/
  momentum : ∀ t x, 0 ≤ x 2 → ∀ i, ρ * deriv (deriv fun s => ξ s x i) t
    = -partialDeriv i (Ptot t) x + alongField Bp (alongField Bp fun y => ξ t y i) x
  /-- The plasma is incompressible. -/
  incompressible : ∀ t x, 0 ≤ x 2 → vecDiv (ξ t) x = 0
  /-- `Δχ = 0` below the plasma. -/
  laplace : ∀ t x, x 2 ≤ 0 → vecDiv (vecGrad (χ t)) x = 0
  /-- The field below stays tangent to the displaced boundary. -/
  tangent : ∀ t x, x 2 = 0 → partialDeriv 2 (χ t) x = alongField Bv (fun y => ξ t y 2) x
  /-- The total pressure is continuous on the displaced boundary. -/
  pressure : ∀ t x, x 2 = 0 → Ptot t x - ρ * g * ξ t x 2 = Bv ⬝ᵥ vecGrad (χ t) x

/-- `(a cos(k·x) + b sin(k·x)) e^{σz}` with a horizontal wave vector `k`. -/
noncomputable def planeMode (kx ky σ a b : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (a * Real.cos (kx * x 0 + ky * x 1) + b * Real.sin (kx * x 0 + ky * x 1)) * Real.exp (σ * x 2)

/-- The displacement of a ripple with the height `h` at the boundary. -/
noncomputable def rippleDisplacement (kx ky : ℝ) (h : ℝ → ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  fun i => planeMode kx ky (-√(kx ^ 2 + ky ^ 2)) (![0, 0, h t] i)
    (![kx / √(kx ^ 2 + ky ^ 2) * h t, ky / √(kx ^ 2 + ky ^ 2) * h t, 0] i) x

/-- The change of the total pressure with the amplitude `P`. -/
noncomputable def ripplePressure (kx ky : ℝ) (P : ℝ → ℝ) (t : ℝ) : (Fin 3 → ℝ) → ℝ :=
  planeMode kx ky (-√(kx ^ 2 + ky ^ 2)) (P t) 0

/-- The potential of the change of the field below, with the amplitude `C`. -/
noncomputable def ripplePotential (kx ky : ℝ) (C : ℝ → ℝ) (t : ℝ) : (Fin 3 → ℝ) → ℝ :=
  planeMode kx ky (√(kx ^ 2 + ky ^ 2)) 0 (C t)

variable {kx ky σ a b : ℝ} {B : Fin 3 → ℝ}

theorem contDiff_planeMode {n : ℕ∞ω} : ContDiff ℝ n (planeMode kx ky σ a b) := by
  have hx : ∀ i : Fin 3, ContDiff ℝ n fun x : Fin 3 → ℝ => x i := contDiff_pi.1 contDiff_id
  have hθ : ContDiff ℝ n fun x : Fin 3 → ℝ => kx * x 0 + ky * x 1 :=
    (contDiff_const.mul (hx 0)).add (contDiff_const.mul (hx 1))
  exact ((contDiff_const.mul hθ.cos).add (contDiff_const.mul hθ.sin)).mul
    (contDiff_const.mul (hx 2)).exp

/-- The derivatives of a mode are modes. -/
theorem partialDeriv_planeMode (i : Fin 3) :
    partialDeriv i (planeMode kx ky σ a b)
      = planeMode kx ky σ (![kx * b, ky * b, σ * a] i) (![-(kx * a), -(ky * a), σ * b] i) := by
  funext x
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) x
  have hθ := (h0.const_mul kx).add (h1.const_mul ky)
  have h := ((hθ.cos.const_mul a).add (hθ.sin.const_mul b)).mul (h2.const_mul σ).exp
  have e : fderiv ℝ (planeMode kx ky σ a b) x = _ := h.fderiv
  rw [partialDeriv, e]
  fin_cases i <;> simp [planeMode] <;> ring

theorem alongField_planeMode (hB : B 2 = 0) :
    alongField B (planeMode kx ky σ a b)
      = planeMode kx ky σ ((kx * B 0 + ky * B 1) * b) (-((kx * B 0 + ky * B 1) * a)) := by
  funext x
  simp only [alongField, partialDeriv_planeMode, Fin.sum_univ_three, hB, Matrix.cons_val]
  simp only [planeMode]
  ring

variable {ρ g : ℝ} {Bp Bv : Fin 3 → ℝ} {h P C : ℝ → ℝ}

private theorem deriv_deriv_mode (c₁ c₂ E t : ℝ) :
    deriv (deriv fun s => (c₁ * h s * Real.cos E + c₂ * h s * Real.sin E)) t
      = (c₁ * Real.cos E + c₂ * Real.sin E) * deriv (deriv h) t := by
  have e : ∀ u : ℝ → ℝ, (fun s => c₁ * u s * Real.cos E + c₂ * u s * Real.sin E)
      = fun s => (c₁ * Real.cos E + c₂ * Real.sin E) * u s := fun u => by
    funext s
    ring
  rw [e h]
  rw [show (deriv fun s => (c₁ * Real.cos E + c₂ * Real.sin E) * h s)
      = fun s => (c₁ * Real.cos E + c₂ * Real.sin E) * deriv h s from
    funext fun s => deriv_const_mul_field _]
  exact deriv_const_mul_field _

/-- **The equation of motion of a ripple**: a mode with the height `h(t)` solves the linearized
equations iff the pressure and the potential have the amplitudes `(ρh'' + (k·B_p)² h)/|k|` and
`-(k·B_v) h/|k|`, and `ρ h'' = (ρ g |k| - (k·B_p)² - (k·B_v)²) h`. -/
theorem isSupportedPlasmaMotion_ripple_iff (hk : 0 < kx ^ 2 + ky ^ 2) (hBp : Bp 2 = 0)
    (hBv : Bv 2 = 0) (hh : ContDiff ℝ 2 h) :
    IsSupportedPlasmaMotion ρ g Bp Bv (rippleDisplacement kx ky h) (ripplePressure kx ky P)
        (ripplePotential kx ky C)
      ↔ ∀ t, C t = -((kx * Bv 0 + ky * Bv 1) * h t) / √(kx ^ 2 + ky ^ 2)
        ∧ P t = (ρ * deriv (deriv h) t + (kx * Bp 0 + ky * Bp 1) ^ 2 * h t) / √(kx ^ 2 + ky ^ 2)
        ∧ ρ * deriv (deriv h) t = (ρ * g * √(kx ^ 2 + ky ^ 2) - (kx * Bp 0 + ky * Bp 1) ^ 2
            - (kx * Bv 0 + ky * Bv 1) ^ 2) * h t := by
  set κ := √(kx ^ 2 + ky ^ 2) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 hk
  have hκ2 : κ ^ 2 = kx ^ 2 + ky ^ 2 := Real.sq_sqrt hk.le
  set α := kx * Bp 0 + ky * Bp 1 with hα
  set β := kx * Bv 0 + ky * Bv 1 with hβ
  have hκn := hκ0.ne'
  -- the terms of the equations
  have hξ : ∀ t i, (fun y => rippleDisplacement kx ky h t y i)
      = planeMode kx ky (-κ) (![0, 0, h t] i) (![kx / κ * h t, ky / κ * h t, 0] i) :=
    fun t i => rfl
  have hBB : ∀ t i x, alongField Bp (alongField Bp fun y => rippleDisplacement kx ky h t y i) x
      = -(α ^ 2 * rippleDisplacement kx ky h t x i) := by
    intro t i x
    rw [hξ, alongField_planeMode hBp, alongField_planeMode hBp, ← hα]
    show _ = -(α ^ 2 * planeMode kx ky (-κ) _ _ x)
    simp only [planeMode]
    ring
  have htime : ∀ t x i, deriv (deriv fun s => rippleDisplacement kx ky h s x i) t
      = planeMode kx ky (-κ) (![0, 0, deriv (deriv h) t] i)
        (![kx / κ * deriv (deriv h) t, ky / κ * deriv (deriv h) t, 0] i) x := by
    intro t x i
    have key : ∀ c₁ c₂ : ℝ, deriv (deriv fun s =>
        (c₁ * h s * Real.cos (kx * x 0 + ky * x 1) + c₂ * h s * Real.sin (kx * x 0 + ky * x 1))
          * Real.exp (-κ * x 2)) t
        = (c₁ * deriv (deriv h) t * Real.cos (kx * x 0 + ky * x 1)
          + c₂ * deriv (deriv h) t * Real.sin (kx * x 0 + ky * x 1)) * Real.exp (-κ * x 2) := by
      intro c₁ c₂
      have e : ∀ u : ℝ → ℝ, deriv (fun s => u s * Real.exp (-κ * x 2))
          = fun s => deriv u s * Real.exp (-κ * x 2) :=
        fun u => funext fun s => deriv_mul_const_field _
      rw [e, e]
      dsimp only
      rw [deriv_deriv_mode]
      ring
    fin_cases i
    · have := key 0 (kx / κ)
      simp only [zero_mul, zero_add] at this
      simp [rippleDisplacement, planeMode, ← hκ]
    · have := key 0 (ky / κ)
      simp only [zero_mul, zero_add] at this
      simp [rippleDisplacement, planeMode, ← hκ]
    · have := key 1 0
      simp only [zero_mul, add_zero, one_mul] at this
      simp [rippleDisplacement, planeMode, ← hκ]
  have hgradPtot : ∀ t i, partialDeriv i (ripplePressure kx ky P t)
      = planeMode kx ky (-κ) (![kx * 0, ky * 0, -κ * P t] i)
        (![-(kx * P t), -(ky * P t), -κ * 0] i) :=
    fun t i => partialDeriv_planeMode i
  have hgradχ : ∀ t i, partialDeriv i (ripplePotential kx ky C t)
      = planeMode kx ky κ (![kx * C t, ky * C t, κ * 0] i)
        (![-(kx * 0), -(ky * 0), κ * C t] i) :=
    fun t i => partialDeriv_planeMode i
  have hdiv : ∀ t x, vecDiv (rippleDisplacement kx ky h t) x = 0 := by
    intro t x
    simp only [vecDiv, Fin.sum_univ_three, hξ, partialDeriv_planeMode, Matrix.cons_val]
    simp only [planeMode]
    field_simp
    linear_combination -(h t * Real.cos (kx * x 0 + ky * x 1) * Real.exp (-(κ * x 2))) * hκ2
  have hlap : ∀ t x, vecDiv (vecGrad (ripplePotential kx ky C t)) x = 0 := by
    intro t x
    have e : ∀ i : Fin 3, (fun y => vecGrad (ripplePotential kx ky C t) y i)
        = partialDeriv i (ripplePotential kx ky C t) := fun i => rfl
    simp only [vecDiv, Fin.sum_univ_three, e, hgradχ, partialDeriv_planeMode, Matrix.cons_val]
    simp only [planeMode]
    linear_combination (C t * Real.sin (kx * x 0 + ky * x 1) * Real.exp (κ * x 2)) * hκ2
  -- the three conditions as identities in the position
  have hmom : ∀ t x i, ρ * deriv (deriv fun s => rippleDisplacement kx ky h s x i) t
      - (-partialDeriv i (ripplePressure kx ky P t) x
        + alongField Bp (alongField Bp fun y => rippleDisplacement kx ky h t y i) x)
      = (ρ * deriv (deriv h) t + α ^ 2 * h t - κ * P t)
        * planeMode kx ky (-κ) (![0, 0, 1] i) (![kx / κ, ky / κ, 0] i) x := by
    intro t x i
    rw [htime, hBB, hgradPtot]
    fin_cases i <;>
      simp only [rippleDisplacement, ← hκ, planeMode, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val] <;> field_simp <;> ring
  have htan : ∀ t (x : Fin 3 → ℝ), partialDeriv 2 (ripplePotential kx ky C t) x
      - alongField Bv (fun y => rippleDisplacement kx ky h t y 2) x
      = (κ * C t * Real.exp (κ * x 2) + β * h t * Real.exp (-κ * x 2))
        * Real.sin (kx * x 0 + ky * x 1) := by
    intro t x
    rw [hgradχ, hξ, alongField_planeMode hBv, ← hβ]
    simp only [planeMode, Matrix.cons_val]
    ring
  have hpres : ∀ t (x : Fin 3 → ℝ), x 2 = 0 → ripplePressure kx ky P t x
      - ρ * g * rippleDisplacement kx ky h t x 2
      - Bv ⬝ᵥ vecGrad (ripplePotential kx ky C t) x
      = (P t - ρ * g * h t - β * C t) * Real.cos (kx * x 0 + ky * x 1) := by
    intro t x hx
    have e : ∀ i : Fin 3, vecGrad (ripplePotential kx ky C t) x i
        = partialDeriv i (ripplePotential kx ky C t) x := fun i => rfl
    simp only [vec3_dotProduct, e, hgradχ, hBv, Matrix.cons_val]
    simp only [ripplePressure, rippleDisplacement, planeMode, Matrix.cons_val, hx, mul_zero,
      Real.exp_zero, hβ]
    ring
  constructor
  · intro H t
    -- a crest and a node of the ripple
    have h0 : kx * (![0, 0, 0] : Fin 3 → ℝ) 0 + ky * (![0, 0, 0] : Fin 3 → ℝ) 1 = 0 := by simp
    set x₁ : Fin 3 → ℝ := ![Real.pi / 2 * kx / κ ^ 2, Real.pi / 2 * ky / κ ^ 2, 0] with hx₁
    have h1 : kx * x₁ 0 + ky * x₁ 1 = Real.pi / 2 := by
      simp only [hx₁, Matrix.cons_val]
      field_simp
      linear_combination -hκ2
    have htang := sub_eq_zero.2 (H.tangent t x₁ rfl)
    rw [htan, h1, Real.sin_pi_div_two, show x₁ 2 = 0 from rfl] at htang
    simp only [mul_zero, Real.exp_zero, mul_one] at htang
    have hC : C t = -(β * h t) / κ := by
      rw [eq_div_iff hκn]
      linear_combination htang
    have hm := sub_eq_zero.2 (H.momentum t ![0, 0, 0] le_rfl 2)
    rw [hmom] at hm
    simp only [planeMode, Matrix.cons_val, Real.cos_zero, Real.sin_zero, mul_zero, add_zero,
      Real.exp_zero, mul_one] at hm
    have hP : P t = (ρ * deriv (deriv h) t + α ^ 2 * h t) / κ := by
      rw [eq_div_iff hκn]
      linear_combination -hm
    have hp := sub_eq_zero.2 (H.pressure t ![0, 0, 0] rfl)
    rw [hpres t _ rfl, h0, Real.cos_zero, mul_one] at hp
    refine ⟨hC, hP, ?_⟩
    rw [hP, hC] at hp
    field_simp at hp
    linear_combination hp
  · intro H
    have hP : ∀ t, κ * P t = ρ * deriv (deriv h) t + α ^ 2 * h t := fun t => by
      rw [(H t).2.1]
      field_simp
    have hC : ∀ t, κ * C t = -(β * h t) := fun t => by
      rw [(H t).1]
      field_simp
    refine ⟨fun t => contDiff_pi.2 fun i => contDiff_planeMode, fun t => contDiff_planeMode,
      fun t => contDiff_planeMode, fun x i => ?_, fun t x _ i => ?_, fun t x _ => hdiv t x,
      fun t x _ => hlap t x, fun t x hx => ?_, fun t x hx => ?_⟩
    · fin_cases i <;> simp only [rippleDisplacement, planeMode, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val] <;> fun_prop
    · refine sub_eq_zero.1 ?_
      rw [hmom, hP, sub_self, zero_mul]
    · refine sub_eq_zero.1 ?_
      rw [htan, hx, mul_zero, mul_zero, Real.exp_zero, mul_one, mul_one, hC, neg_add_cancel,
        zero_mul]
    · refine sub_eq_zero.1 ?_
      rw [hpres t x hx]
      refine mul_eq_zero_of_left (mul_left_cancel₀ hκn ?_) _
      have := (H t).2.2
      linear_combination hP t - β * hC t + this

/-- **Instability**: if the weight wins over the tension of the field lines,
`(k·B_p)² + (k·B_v)² < ρ g |k|`, there is a ripple growing as `e^{Γt}` with
`ρΓ² = ρ g |k| - (k·B_p)² - (k·B_v)²`. -/
theorem exists_growing_ripple (hk : 0 < kx ^ 2 + ky ^ 2) (hBp : Bp 2 = 0) (hBv : Bv 2 = 0)
    (hρ : 0 < ρ)
    (hu : (kx * Bp 0 + ky * Bp 1) ^ 2 + (kx * Bv 0 + ky * Bv 1) ^ 2
      < ρ * g * √(kx ^ 2 + ky ^ 2)) :
    ∃ Γ, 0 < Γ ∧ ρ * Γ ^ 2 = ρ * g * √(kx ^ 2 + ky ^ 2) - (kx * Bp 0 + ky * Bp 1) ^ 2
        - (kx * Bv 0 + ky * Bv 1) ^ 2 ∧
      ∃ P C, IsSupportedPlasmaMotion ρ g Bp Bv
        (rippleDisplacement kx ky fun t => Real.exp (Γ * t)) (ripplePressure kx ky P)
        (ripplePotential kx ky C) := by
  set W := ρ * g * √(kx ^ 2 + ky ^ 2) - (kx * Bp 0 + ky * Bp 1) ^ 2
    - (kx * Bv 0 + ky * Bv 1) ^ 2 with hW
  have hW0 : 0 < W := by linarith
  set Γ := √(W / ρ) with hΓ
  have hΓ0 : 0 < Γ := Real.sqrt_pos.2 (div_pos hW0 hρ)
  have hΓ2 : ρ * Γ ^ 2 = W := by
    rw [hΓ, Real.sq_sqrt (div_pos hW0 hρ).le, mul_div_cancel₀ _ hρ.ne']
  have h1 : ∀ c : ℝ, deriv (fun t => c * Real.exp (Γ * t)) = fun t => c * Γ * Real.exp (Γ * t) := by
    intro c
    funext t
    refine ((((hasDerivAt_id' t).const_mul Γ).exp.const_mul c).congr_deriv ?_).deriv
    ring
  have h2 : ∀ t, deriv (deriv fun t => Real.exp (Γ * t)) t = Γ ^ 2 * Real.exp (Γ * t) := by
    intro t
    have e : (fun t => Real.exp (Γ * t)) = fun t => 1 * Real.exp (Γ * t) := by
      funext s
      rw [one_mul]
    rw [e, h1, h1]
    ring
  have hh : ContDiff ℝ 2 fun t => Real.exp (Γ * t) := (contDiff_const.mul contDiff_id).exp
  refine ⟨Γ, hΓ0, hΓ2,
    fun t => (ρ * deriv (deriv fun t => Real.exp (Γ * t)) t
      + (kx * Bp 0 + ky * Bp 1) ^ 2 * Real.exp (Γ * t)) / √(kx ^ 2 + ky ^ 2),
    fun t => -((kx * Bv 0 + ky * Bv 1) * Real.exp (Γ * t)) / √(kx ^ 2 + ky ^ 2),
    (isSupportedPlasmaMotion_ripple_iff hk hBp hBv hh).2 fun t => ⟨rfl, rfl, ?_⟩⟩
  rw [h2, ← hW, ← hΓ2]
  ring

/-- **Across the field** the ripple grows at the rate `√(g|k|)` of the instability of Rayleigh and
Taylor, as without a field. -/
theorem exists_growing_ripple_across_field (hk : 0 < kx ^ 2 + ky ^ 2) (hBp : Bp 2 = 0)
    (hBv : Bv 2 = 0) (hρ : 0 < ρ) (hg : 0 < g) (hp : kx * Bp 0 + ky * Bp 1 = 0)
    (hv : kx * Bv 0 + ky * Bv 1 = 0) :
    ∃ P C, IsSupportedPlasmaMotion ρ g Bp Bv
      (rippleDisplacement kx ky fun t => Real.exp (√(g * √(kx ^ 2 + ky ^ 2)) * t))
      (ripplePressure kx ky P) (ripplePotential kx ky C) := by
  have hκ : 0 < √(kx ^ 2 + ky ^ 2) := Real.sqrt_pos.2 hk
  obtain ⟨Γ, hΓ0, hΓ, h⟩ := exists_growing_ripple (ρ := ρ) (g := g) hk hBp hBv hρ (by
    rw [hp, hv]
    simpa using mul_pos (mul_pos hρ hg) hκ)
  have e : Γ = √(g * √(kx ^ 2 + ky ^ 2)) := by
    rw [hp, hv] at hΓ
    have h2 : Γ ^ 2 = g * √(kx ^ 2 + ky ^ 2) :=
      mul_left_cancel₀ hρ.ne' (by linear_combination hΓ)
    rw [← h2, Real.sqrt_sq hΓ0.le]
  rw [e] at h
  exact h

end PhysicsMath.PlasmaPhysics
