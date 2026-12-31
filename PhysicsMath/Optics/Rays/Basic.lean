module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import PhysicsMath.ClassicalMechanics.Newtonian.Energy
public import PhysicsMath.Mathematics.RieszReal

/-!
# Light rays in a medium with a varying index

In a medium whose index of refraction `n` varies slowly compared with the wavelength, light
follows rays. A regular curve `r` is a ray if `d/dt (n r'/|r'|) = |r'| ∇n`. The equation does not
depend on the parameter of the curve. With the parameter for which `|r'| = n` it reads
`r'' = ∇(n²/2)`: Newton's equation of a particle of mass `1` in the potential `-n²/2`, with
energy zero.

## Physical assumptions
Geometrical optics in an isotropic medium: the **ray equation** is an input that describes the
limit of short waves (`Rays/Eikonal.lean` relates it to the wave equation, `Rays/Fermat.lean` to
the principle of stationary optical length). Dispersion, absorption and polarization are left out.

Not covered: the derivation from Maxwell's equations, caustics, and reflection and refraction
at jumps of the index.

## Main definitions
- `IsRayOn`: the ray equation

## Main results
- `IsRayOn.comp`: the equation does not depend on the parameter
- `isRayOn_iff_of_norm_deriv_eq`: with `|r'| = n` it is `r'' = n∇n`
- `exists_motion_of_isRay`, `isRayOn_of_motion`: rays are the motions of energy zero in the
  potential `-n²/2`

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
-/

@[expose] public section

open Set Filter PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Newtonian
open scoped RealInnerProductSpace Gradient Topology ContDiff

namespace PhysicsMath.Optics.Rays

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The curve `r` is a **light ray** in the medium of index `n` during the open set `s` of
parameters: it is twice continuously differentiable and regular, and
`d/dt (n r'/|r'|) = |r'| ∇n`. -/
structure IsRayOn (n : E → ℝ) (s : Set ℝ) (r : ℝ → E) : Prop where
  /-- The set of parameters is open. -/
  isOpen : IsOpen s
  /-- The curve is twice continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 2 r s
  /-- The curve is regular. -/
  deriv_ne_zero : ∀ t ∈ s, deriv r t ≠ 0
  /-- The index is differentiable along the curve. -/
  differentiableAt : ∀ t ∈ s, DifferentiableAt ℝ n (r t)
  /-- The **ray equation**. -/
  equation : ∀ t ∈ s, HasDerivAt (fun u => (n (r u) / ‖deriv r u‖) • deriv r u)
    (‖deriv r t‖ • gradient n (r t)) t

variable {n : E → ℝ} {s u : Set ℝ} {r : ℝ → E}

omit [CompleteSpace E] in
theorem hasDerivAt_of_contDiffOn_two (hs : IsOpen s) (hr : ContDiffOn ℝ 2 r s) {t : ℝ}
    (ht : t ∈ s) : HasDerivAt r (deriv r t) t :=
  ((hr.contDiffAt (hs.mem_nhds ht)).differentiableAt two_ne_zero).hasDerivAt

/-- **A ray does not depend on its parameter**: if `τ` is twice continuously differentiable with
`τ' ≠ 0`, then `r ∘ τ` is a ray, whether `τ` keeps or reverses the direction. -/
theorem IsRayOn.comp (h : IsRayOn n s r) (hu : IsOpen u) {τ : ℝ → ℝ} (hτ : ContDiffOn ℝ 2 τ u)
    (hmaps : MapsTo τ u s) (hτ0 : ∀ v ∈ u, deriv τ v ≠ 0) : IsRayOn n u (r ∘ τ) := by
  have hτd : ∀ v ∈ u, HasDerivAt τ (deriv τ v) v := fun v hv =>
    ((hτ.contDiffAt (hu.mem_nhds hv)).differentiableAt two_ne_zero).hasDerivAt
  have hd : ∀ v ∈ u, HasDerivAt (r ∘ τ) (deriv τ v • deriv r (τ v)) v := fun v hv =>
    (hasDerivAt_of_contDiffOn_two h.isOpen h.contDiffOn (hmaps hv)).scomp v (hτd v hv)
  have hderiv : ∀ v ∈ u, deriv (r ∘ τ) v = deriv τ v • deriv r (τ v) := fun v hv => (hd v hv).deriv
  refine ⟨hu, h.contDiffOn.comp hτ hmaps, fun v hv => ?_,
    fun v hv => h.differentiableAt _ (hmaps hv), fun v hv => ?_⟩
  · rw [hderiv v hv]
    exact smul_ne_zero (hτ0 v hv) (h.deriv_ne_zero _ (hmaps hv))
  set c := deriv τ v with hc
  have hc0 : c ≠ 0 := hτ0 v hv
  set σ : ℝ := c / |c| with hσ
  have hσc : σ * c = |c| := by
    rw [hσ, div_mul_eq_mul_div, ← abs_mul_abs_self c, mul_div_assoc,
      div_self (abs_ne_zero.2 hc0), mul_one]
  -- near `v` the sign of `τ'` is constant
  have hcont : ContinuousAt (deriv τ) v :=
    ((hτ.deriv_of_isOpen hu (m := 1) (by norm_num)).continuousOn).continuousAt (hu.mem_nhds hv)
  have hev : ∀ᶠ w in 𝓝 v, w ∈ u ∧ deriv τ w / |deriv τ w| = σ := by
    have h1 : ∀ᶠ w in 𝓝 v, 0 < deriv τ w * c :=
      (hcont.mul continuousAt_const).eventually_const_lt (by
        exact mul_self_pos.2 hc0)
    filter_upwards [hu.mem_nhds hv, h1] with w hw hpos
    refine ⟨hw, ?_⟩
    rcases mul_pos_iff.1 hpos with ⟨a, b⟩ | ⟨a, b⟩
    · rw [hσ, abs_of_pos a, abs_of_pos b, div_self a.ne', div_self b.ne']
    · rw [hσ, abs_of_neg a, abs_of_neg b, div_neg, div_neg, div_self a.ne, div_self b.ne]
  have heq : (fun w => (n ((r ∘ τ) w) / ‖deriv (r ∘ τ) w‖) • deriv (r ∘ τ) w)
      =ᶠ[𝓝 v] fun w => σ • (n (r (τ w)) / ‖deriv r (τ w)‖) • deriv r (τ w) := by
    filter_upwards [hev] with w hw
    rw [hderiv w hw.1, norm_smul, Real.norm_eq_abs, Function.comp_apply, smul_smul, smul_smul,
      ← hw.2]
    congr 1
    ring
  have h1 := ((h.equation _ (hmaps hv)).scomp v (hτd v hv)).const_smul σ
  refine (h1.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [hderiv v hv, norm_smul, Real.norm_eq_abs, Function.comp_apply, smul_smul, smul_smul,
    ← hc, hσc]

/-- With the parameter for which `|r'| = n` the ray equation is `r'' = n∇n = ∇(n²/2)`. -/
theorem isRayOn_iff_of_norm_deriv_eq (hs : IsOpen s) (hr : ContDiffOn ℝ 2 r s)
    (hn : ∀ t ∈ s, DifferentiableAt ℝ n (r t)) (hpos : ∀ t ∈ s, 0 < n (r t))
    (hv : ∀ t ∈ s, ‖deriv r t‖ = n (r t)) :
    IsRayOn n s r ↔ ∀ t ∈ s, HasDerivAt (deriv r) (n (r t) • gradient n (r t)) t := by
  have hev : ∀ t ∈ s, (fun u => (n (r u) / ‖deriv r u‖) • deriv r u) =ᶠ[𝓝 t] deriv r := by
    intro t ht
    filter_upwards [hs.mem_nhds ht] with w hw
    rw [hv w hw, div_self (hpos w hw).ne', one_smul]
  constructor
  · intro h t ht
    rw [← hv t ht]
    exact (h.equation t ht).congr_of_eventuallyEq (hev t ht).symm
  · intro h
    refine ⟨hs, hr, fun t ht => ?_, hn, fun t ht => ?_⟩
    · rw [← norm_ne_zero_iff, hv t ht]
      exact (hpos t ht).ne'
    · rw [hv t ht]
      exact (h t ht).congr_of_eventuallyEq (hev t ht)

omit [CompleteSpace E] in
/-- `∇(n²/2) = n∇n`. -/
theorem hasFDerivAt_index_sq_half {n : E → ℝ} {x : E} (hn : DifferentiableAt ℝ n x) :
    HasFDerivAt (fun y => n y ^ 2 / 2) (n x • fderiv ℝ n x) x := by
  have h := (hn.hasFDerivAt.pow 2).const_mul (1 / 2 : ℝ)
  refine (h.congr_of_eventuallyEq (Eventually.of_forall fun y => by ring)).congr_fderiv ?_
  ext v
  simp only [Nat.add_one_sub_one, pow_one, nsmul_eq_mul, Nat.cast_ofNat, smul_apply, smul_eq_mul]
  ring

/-! ### The analogy with mechanics -/

/-- The particle of mass `1` in the potential `-n²/2`. -/
noncomputable def raySystem (n : E → ℝ) (hn : Differentiable ℝ n) : ConservativeSystem E :=
  ConservativeSystem.ofDifferentiable 1 one_pos (fun x => -(n x ^ 2 / 2))
    fun x => (hasFDerivAt_index_sq_half (hn x)).differentiableAt.neg

theorem raySystem_force (hn : Differentiable ℝ n) (x : E) :
    (raySystem n hn).force x = n x • gradient n x := by
  have h : HasFDerivAt (fun y => -(n y ^ 2 / 2)) (-(n x • fderiv ℝ n x)) x :=
    (hasFDerivAt_index_sq_half (hn x)).neg
  have e : gradient (fun y => -(n y ^ 2 / 2)) x = -(n x • gradient n x) := by
    refine ext_inner_right ℝ fun v => ?_
    rw [inner_gradient, h.fderiv, inner_neg_left, real_inner_smul_left, inner_gradient]
    rfl
  exact (congrArg Neg.neg e).trans (neg_neg _)

omit [CompleteSpace E] in
private theorem energy_iff {v : E} {m : ℝ} (hm : 0 ≤ m) :
    1 / 2 * ⟪v, v⟫ + -(m ^ 2 / 2) = 0 ↔ ‖v‖ = m := by
  rw [real_inner_self_eq_norm_sq, ← sq_eq_sq₀ (norm_nonneg v) hm]
  constructor <;> intro h <;> linarith

/-- **A ray with `|r'| = n` is a motion of energy zero** in the potential `-n²/2`. -/
theorem exists_motion_of_isRay (hn : Differentiable ℝ n) (hpos : ∀ x, 0 < n x)
    (h : IsRayOn n univ r) (hv : ∀ t, ‖deriv r t‖ = n (r t)) :
    ∃ γ : Motion (raySystem n hn), γ.position = r ∧ ∀ t, γ.energy t = 0 := by
  have h2 := (isRayOn_iff_of_norm_deriv_eq isOpen_univ h.contDiffOn (fun t _ => hn _)
    (fun t _ => hpos _) fun t _ => hv t).1 h
  refine ⟨⟨r, deriv r, fun t => n (r t) • gradient n (r t), fun _ => mem_univ _,
    fun t => hasDerivAt_of_contDiffOn_two isOpen_univ h.contDiffOn (mem_univ t),
    fun t => h2 t (mem_univ t), fun t => ?_⟩, rfl, fun t => ?_⟩
  · rw [raySystem_force]
    exact one_smul ℝ _
  · exact (energy_iff (hpos (r t)).le).2 (hv t)

/-- **A motion of energy zero** in the potential `-n²/2` is a ray, with `|r'| = n`. -/
theorem isRayOn_of_motion (hn : ContDiff ℝ 1 n) (hpos : ∀ x, 0 < n x)
    (γ : Motion (raySystem n (hn.differentiable one_ne_zero))) {t₀ : ℝ} (h0 : γ.energy t₀ = 0) :
    IsRayOn n univ γ.position ∧ ∀ t, ‖deriv γ.position t‖ = n (γ.position t) := by
  have hd := hn.differentiable one_ne_zero
  have hp : deriv γ.position = γ.velocity := funext fun t => (γ.hasDerivAt_position t).deriv
  have hv : ∀ t, ‖deriv γ.position t‖ = n (γ.position t) := by
    intro t
    rw [hp]
    refine (energy_iff (hpos (γ.position t)).le).1 ?_
    exact (γ.energy_eq t t₀).trans h0
  have ha : ∀ t, HasDerivAt γ.velocity (n (γ.position t) • gradient n (γ.position t)) t := by
    intro t
    have h := γ.second_law t
    rw [raySystem_force] at h
    have h' : γ.acceleration t = n (γ.position t) • gradient n (γ.position t) :=
      (one_smul ℝ _).symm.trans h
    exact h' ▸ γ.hasDerivAt_velocity t
  have hpc : Continuous γ.position :=
    continuous_iff_continuousAt.2 fun t => (γ.hasDerivAt_position t).continuousAt
  have hg : Continuous (gradient n) := by
    rw [gradient_eq_rieszReal_symm]
    exact (rieszReal (E := E)).symm.continuous.comp (hn.continuous_fderiv one_ne_zero)
  have hvc : ContDiff ℝ 1 γ.velocity := by
    refine contDiff_one_iff_deriv.2 ⟨fun t => (ha t).differentiableAt, ?_⟩
    rw [funext fun t => (ha t).deriv]
    exact (hn.continuous.comp hpc).smul (hg.comp hpc)
  have hc : ContDiff ℝ 2 γ.position := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun t => (γ.hasDerivAt_position t).differentiableAt, by simp, ?_⟩
    rwa [hp]
  refine ⟨(isRayOn_iff_of_norm_deriv_eq isOpen_univ hc.contDiffOn (fun t _ => hd _)
    (fun t _ => hpos _) fun t _ => hv t).2 fun t _ => ?_, hv⟩
  rw [hp]
  exact ha t

end PhysicsMath.Optics.Rays
