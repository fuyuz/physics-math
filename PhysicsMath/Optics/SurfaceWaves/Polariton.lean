module

public import PhysicsMath.Optics.SurfaceWaves.Basic
public import PhysicsMath.Mathematics.DecayingSolutions

/-!
# Light bound to a plane surface

Two half spaces with the real permittivities `ε₁` (`z < 0`) and `ε₂` (`z > 0`), `μ = 1`. A wave
`e^{i(βx - ωt)}` that decays on both sides with the magnetic field along the surface and across
`β` exists exactly if `ε₁ ε₂ < 0` and `ε₁ + ε₂ < 0`, with `β² = ω² ε₁ ε₂/(ε₁ + ε₂)`; it is unique
up to a factor. With the electric field along the surface there is none.

## Physical assumptions
- Maxwell's equations of linear media with real permittivities at the frequency of the wave
  (`MaxwellEps`): no losses.
- The continuity of the tangential components of `E` and `H = B` at the surface, without surface
  charges and currents, as in `Optics/Interfaces/`.
- The surface is a sharp plane, and the fields vanish far from it.

## Main definitions
- `IsBoundWave`, `IsBoundWave.IsTM`, `IsBoundWave.IsTE`, `decayRate`

## Main results
- `exists_isBoundWave_tm_iff`: the condition of existence
- `IsBoundWave.tm_profile`, `IsBoundWave.tm_unique`: the fields are determined up to a factor
- `IsBoundWave.te_eq_zero`: there is no wave with `E` along the surface

## Not covered
Losses, different `μ`, and surfaces that are not plane.

## References
- R. H. Ritchie, *Plasma Losses by Fast Electrons in Thin Films*, Phys. Rev. **106**, 874 (1957),
  doi 10.1103/PhysRev.106.874
-/

@[expose] public section

open Complex Filter Set PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces
open scoped Topology

namespace PhysicsMath.Optics.SurfaceWaves

/-- A **wave bound to the surface** `z = 0`: profiles `a₁, b₁` below and `a₂, b₂` above it whose
fields solve Maxwell's equations in their half space, with continuous tangential components, and
which vanish far from the surface. -/
structure IsBoundWave (ε₁ ε₂ ω β : ℝ) (a₁ b₁ a₂ b₂ : ℝ → Fin 3 → ℂ) : Prop where
  diff_a₁ : Differentiable ℝ a₁
  diff_b₁ : Differentiable ℝ b₁
  diff_a₂ : Differentiable ℝ a₂
  diff_b₂ : Differentiable ℝ b₂
  maxwell₁ : ∀ x : FourVector, x 3 ≤ 0 →
    MaxwellEps ε₁ (surfaceField β ω a₁) (surfaceField β ω b₁) x
  maxwell₂ : ∀ x : FourVector, 0 ≤ x 3 →
    MaxwellEps ε₂ (surfaceField β ω a₂) (surfaceField β ω b₂) x
  /-- `E_x`, `E_y`, `H_x` and `H_y` are continuous at the surface. -/
  continuity : a₁ 0 0 = a₂ 0 0 ∧ a₁ 0 1 = a₂ 0 1 ∧ b₁ 0 0 = b₂ 0 0 ∧ b₁ 0 1 = b₂ 0 1
  tendsto_a₁ : Tendsto a₁ atBot (𝓝 0)
  tendsto_b₁ : Tendsto b₁ atBot (𝓝 0)
  tendsto_a₂ : Tendsto a₂ atTop (𝓝 0)
  tendsto_b₂ : Tendsto b₂ atTop (𝓝 0)

/-- The rate `κ = √(β² - ω² ε)` at which a bound wave decays in a medium. -/
noncomputable def decayRate (ε ω β : ℝ) : ℝ := √(β ^ 2 - ω ^ 2 * ε)

namespace IsBoundWave

variable {ε₁ ε₂ ω β : ℝ} {a₁ b₁ a₂ b₂ : ℝ → Fin 3 → ℂ}

/-- The magnetic field is along the surface and across the direction of propagation. -/
def IsTM (b₁ b₂ : ℝ → Fin 3 → ℂ) : Prop :=
  (∀ z ≤ 0, b₁ z 0 = 0 ∧ b₁ z 2 = 0) ∧ ∀ z, 0 ≤ z → b₂ z 0 = 0 ∧ b₂ z 2 = 0

/-- The electric field is along the surface and across the direction of propagation. -/
def IsTE (a₁ a₂ : ℝ → Fin 3 → ℂ) : Prop :=
  (∀ z ≤ 0, a₁ z 0 = 0 ∧ a₁ z 2 = 0) ∧ ∀ z, 0 ≤ z → a₂ z 0 = 0 ∧ a₂ z 2 = 0

private theorem component {a : ℝ → Fin 3 → ℂ} (ha : Differentiable ℝ a) (i : Fin 3) :
    Differentiable ℝ fun z => a z i :=
  differentiable_pi.mp ha i

/-- A function that vanishes on a half line has there, and at its end, the derivative `0`. -/
private theorem deriv_eq_zero_of_forall {f : ℝ → ℂ} {s : Set ℝ} {z : ℝ}
    (hf : DifferentiableAt ℝ f z) (hs : UniqueDiffWithinAt ℝ s z) (h : ∀ y ∈ s, f y = 0)
    (hz : z ∈ s) : deriv f z = 0 :=
  hs.eq_deriv _ hf.hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_const z s (0 : ℂ)).congr h (h z hz))

/-- The TM equations in one half space: `b_y'' = (β² - ω² ε) b_y`. -/
private theorem tm_equations {ε : ℝ} (hε : ε ≠ 0) (hω : ω ≠ 0) {a b : ℝ → Fin 3 → ℂ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) {s : Set ℝ} {z : ℝ}
    (hs : UniqueDiffWithinAt ℝ s z) (hz : z ∈ s) (h0 : ∀ y ∈ s, b y 0 = 0 ∧ b y 2 = 0)
    {x : FourVector} (hx : x 3 = z)
    (hm : MaxwellEps ε (surfaceField β ω a) (surfaceField β ω b) x) :
    HasDerivAt (fun z => b z 1) (I * ω * ε * a z 0) z ∧
      HasDerivAt (fun z => I * ω * ε * a z 0)
        (((β ^ 2 - ω ^ 2 * ε : ℝ) : ℂ) * b z 1) z ∧
      a z 1 = 0 ∧ I * β * b z 1 = -(I * ω * ε * a z 2) := by
  obtain ⟨-, h2, h3, h4, -, -, h7, -⟩ := (maxwellEps_surfaceField_iff hε
    (fun i => component ha i _) (fun i => component hb i _)).mp hm
  rw [hx] at h2 h3 h4 h7
  have hd0 : deriv (fun z => b z 0) z = 0 :=
    deriv_eq_zero_of_forall (component hb 0 z) hs (fun y hy => (h0 y hy).1) hz
  rw [hd0, (h0 z hz).2, mul_zero, sub_zero, eq_comm, neg_eq_zero] at h3
  have hne : I * (ω : ℂ) * ε ≠ 0 :=
    mul_ne_zero (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hω)) (ofReal_ne_zero.mpr hε)
  have h1 : deriv (fun z => b z 1) z = I * ω * ε * a z 0 := by linear_combination -h2
  refine ⟨h1 ▸ (component hb 1 z).hasDerivAt, ?_, (mul_eq_zero.mp h3).resolve_left hne, h4⟩
  refine ((component ha 0 z).hasDerivAt.const_mul (I * ω * ε)).congr_deriv ?_
  push_cast
  linear_combination (I * (ω : ℂ) * ε) * h7 + (I * (β : ℂ)) * h4
    + ((ω : ℂ) ^ 2 * ε * b z 1 - (β : ℂ) ^ 2 * b z 1) * I_sq

/-- The decaying profile of `b_y` in the upper half space. -/
private theorem tm_upper (hε : ε₂ ≠ 0) (hω : ω ≠ 0) (h : IsBoundWave ε₁ ε₂ ω β a₁ b₁ a₂ b₂)
    (htm : IsTM b₁ b₂) :
    (∀ z, 0 ≤ z → b₂ z 1 = b₂ 0 1 * Real.exp (-(decayRate ε₂ ω β * z))) ∧
      I * ω * ε₂ * a₂ 0 0 = -(decayRate ε₂ ω β : ℂ) * b₂ 0 1 ∧
      (β ^ 2 - ω ^ 2 * ε₂ ≤ 0 → b₂ 0 1 = 0) := by
  have e := fun z (hz : 0 ≤ z) => tm_equations (β := β) hε hω h.diff_a₂ h.diff_b₂ (s := Ici 0)
    (uniqueDiffOn_Ici 0 z hz) hz htm.2 (x := fun _ => z) rfl (h.maxwell₂ _ hz)
  exact decaying_solution (h := fun z => b₂ z 1) (h' := fun z => I * ω * ε₂ * a₂ z 0)
    (fun z hz => (e z hz).1) (fun z hz => (e z hz).2.1) (tendsto_pi_nhds.mp h.tendsto_b₂ 1)

/-- The decaying profile of `b_y` in the lower half space. -/
private theorem tm_lower (hε : ε₁ ≠ 0) (hω : ω ≠ 0) (h : IsBoundWave ε₁ ε₂ ω β a₁ b₁ a₂ b₂)
    (htm : IsTM b₁ b₂) :
    (∀ z ≤ 0, b₁ z 1 = b₁ 0 1 * Real.exp (decayRate ε₁ ω β * z)) ∧
      I * ω * ε₁ * a₁ 0 0 = (decayRate ε₁ ω β : ℂ) * b₁ 0 1 ∧
      (β ^ 2 - ω ^ 2 * ε₁ ≤ 0 → b₁ 0 1 = 0) := by
  have e := fun z (hz : z ≤ 0) => tm_equations (β := β) hε hω h.diff_a₁ h.diff_b₁ (s := Iic 0)
    (uniqueDiffOn_Iic 0 z hz) hz htm.1 (x := fun _ => z) rfl (h.maxwell₁ _ hz)
  have d1 : ∀ z, 0 ≤ z → HasDerivAt (fun z => b₁ (-z) 1) (-(I * ω * ε₁ * a₁ (-z) 0)) z :=
    fun z hz => by
      have h := ((e (-z) (neg_nonpos.mpr hz)).1).scomp z (hasDerivAt_neg z)
      rwa [neg_one_smul] at h
  have d2 : ∀ z, 0 ≤ z → HasDerivAt (fun z => -(I * ω * ε₁ * a₁ (-z) 0))
      (((β ^ 2 - ω ^ 2 * ε₁ : ℝ) : ℂ) * b₁ (-z) 1) z := fun z hz => by
    have h := (((e (-z) (neg_nonpos.mpr hz)).2.1).scomp z (hasDerivAt_neg z)).fun_neg
    rwa [neg_one_smul, neg_neg] at h
  obtain ⟨h1, h2, h3⟩ := decaying_solution d1 d2
    ((tendsto_pi_nhds.mp h.tendsto_b₁ 1).comp tendsto_neg_atTop_atBot)
  simp only [neg_zero] at h1 h2 h3
  refine ⟨fun z hz => ?_, ?_, h3⟩
  · have h := h1 (-z) (neg_nonneg.mpr hz)
    rwa [neg_neg, mul_neg, neg_neg] at h
  · unfold decayRate
    linear_combination -h2

/-- The profile of a TM wave below the surface, which does not involve the medium above it. -/
theorem tm_profile_lower (hε₁ : ε₁ ≠ 0) (hω : ω ≠ 0) (h : IsBoundWave ε₁ ε₂ ω β a₁ b₁ a₂ b₂)
    (htm : IsTM b₁ b₂) :
    ∃ c : ℂ, (∀ z ≤ 0, b₁ z 1 = c * Real.exp (decayRate ε₁ ω β * z)) ∧
      I * ω * ε₁ * a₁ 0 0 = (decayRate ε₁ ω β : ℂ) * c ∧ b₁ 0 1 = c :=
  ⟨b₁ 0 1, (tm_lower hε₁ hω h htm).1, (tm_lower hε₁ hω h htm).2.1, rfl⟩

/-- **The fields of a bound TM wave** are determined by one constant, the value of `b_y` at the
surface: they decay with the rates `κ₁, κ₂`, which satisfy `κ₁/ε₁ + κ₂/ε₂ = 0` unless the wave
vanishes. -/
theorem tm_profile (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hω : ω ≠ 0)
    (h : IsBoundWave ε₁ ε₂ ω β a₁ b₁ a₂ b₂) (htm : IsTM b₁ b₂) :
    ∃ c : ℂ, (∀ z ≤ 0, b₁ z 1 = c * Real.exp (decayRate ε₁ ω β * z)) ∧
      (∀ z, 0 ≤ z → b₂ z 1 = c * Real.exp (-(decayRate ε₂ ω β * z))) ∧
      (c ≠ 0 → 0 < β ^ 2 - ω ^ 2 * ε₁ ∧ 0 < β ^ 2 - ω ^ 2 * ε₂ ∧
        decayRate ε₁ ω β / ε₁ + decayRate ε₂ ω β / ε₂ = 0) := by
  obtain ⟨u1, u2, u3⟩ := tm_upper hε₂ hω h htm
  obtain ⟨l1, l2, l3⟩ := tm_lower hε₁ hω h htm
  have hc : b₁ 0 1 = b₂ 0 1 := h.continuity.2.2.2
  refine ⟨b₂ 0 1, fun z hz => hc ▸ l1 z hz, u1, fun hne => ?_⟩
  refine ⟨not_le.mp fun hk => hne (hc ▸ l3 hk), not_le.mp fun hk => hne (u3 hk), ?_⟩
  rw [h.continuity.1, hc] at l2
  have h1 : (ε₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε₂
  have h2 : (ε₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε₁
  have key : ((decayRate ε₁ ω β / ε₁ + decayRate ε₂ ω β / ε₂ : ℝ) : ℂ) * b₂ 0 1 = 0 := by
    push_cast
    field_simp
    linear_combination (-(ε₂ : ℂ)) * l2 + (ε₁ : ℂ) * u2
  exact_mod_cast (mul_eq_zero.mp key).resolve_right hne

/-- **No bound wave has the electric field along the surface.** -/
theorem te_eq_zero (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hω : ω ≠ 0)
    (h : IsBoundWave ε₁ ε₂ ω β a₁ b₁ a₂ b₂) (hte : IsTE a₁ a₂) :
    (∀ z ≤ 0, a₁ z 1 = 0) ∧ ∀ z, 0 ≤ z → a₂ z 1 = 0 := by
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  have eqs : ∀ {ε : ℝ}, ε ≠ 0 → ∀ {a b : ℝ → Fin 3 → ℂ}, Differentiable ℝ a →
      Differentiable ℝ b → ∀ {s : Set ℝ} {z : ℝ}, UniqueDiffWithinAt ℝ s z → z ∈ s →
      (∀ y ∈ s, a y 0 = 0 ∧ a y 2 = 0) → ∀ {x : FourVector}, x 3 = z →
      MaxwellEps ε (surfaceField β ω a) (surfaceField β ω b) x →
      HasDerivAt (fun z => a z 1) (-(I * ω * b z 0)) z ∧
        HasDerivAt (fun z => -(I * ω * b z 0)) (((β ^ 2 - ω ^ 2 * ε : ℝ) : ℂ) * a z 1) z := by
    intro ε hε a b ha hb s z hs hz h0 x hx hm
    obtain ⟨-, -, h3, -, -, h6, -, h8⟩ := (maxwellEps_surfaceField_iff hε
      (fun i => component ha i _) (fun i => component hb i _)).mp hm
    rw [hx] at h3 h6 h8
    have h1 : deriv (fun z => a z 1) z = -(I * ω * b z 0) := by linear_combination -h6
    refine ⟨h1 ▸ (component ha 1 z).hasDerivAt, ?_⟩
    refine (((component hb 0 z).hasDerivAt.const_mul (I * ω)).fun_neg).congr_deriv ?_
    push_cast
    linear_combination (-(I * (ω : ℂ))) * h3 + (I * (β : ℂ)) * h8
      + ((ω : ℂ) ^ 2 * ε * a z 1 - (β : ℂ) ^ 2 * a z 1) * I_sq
  have u := fun z (hz : 0 ≤ z) => eqs hε₂ h.diff_a₂ h.diff_b₂ (s := Ici 0)
    (uniqueDiffOn_Ici 0 z hz) hz hte.2 (x := fun _ => z) rfl (h.maxwell₂ _ hz)
  have l := fun z (hz : z ≤ 0) => eqs hε₁ h.diff_a₁ h.diff_b₁ (s := Iic 0)
    (uniqueDiffOn_Iic 0 z hz) hz hte.1 (x := fun _ => z) rfl (h.maxwell₁ _ hz)
  obtain ⟨u1, u2, u3⟩ := decaying_solution (h := fun z => a₂ z 1)
    (h' := fun z => -(I * ω * b₂ z 0)) (fun z hz => (u z hz).1) (fun z hz => (u z hz).2)
    (tendsto_pi_nhds.mp h.tendsto_a₂ 1)
  have d1 : ∀ z, 0 ≤ z → HasDerivAt (fun z => a₁ (-z) 1) (I * ω * b₁ (-z) 0) z := fun z hz => by
    have h := ((l (-z) (neg_nonpos.mpr hz)).1).scomp z (hasDerivAt_neg z)
    rwa [neg_one_smul, neg_neg] at h
  have d2 : ∀ z, 0 ≤ z → HasDerivAt (fun z => I * ω * b₁ (-z) 0)
      (((β ^ 2 - ω ^ 2 * ε₁ : ℝ) : ℂ) * a₁ (-z) 1) z := fun z hz => by
    have h := (((l (-z) (neg_nonpos.mpr hz)).2).scomp z (hasDerivAt_neg z)).fun_neg
    simp only [neg_one_smul, neg_neg, Function.comp_def] at h
    exact h
  obtain ⟨l1, l2, l3⟩ := decaying_solution d1 d2
    ((tendsto_pi_nhds.mp h.tendsto_a₁ 1).comp tendsto_neg_atTop_atBot)
  simp only [neg_zero] at l1 l2 l3
  -- the two decaying profiles cannot be joined with a continuous derivative
  have h0 : a₂ 0 1 = 0 := by
    by_contra hne
    have hc : a₁ 0 1 = a₂ 0 1 := h.continuity.2.1
    have k1 : 0 < √(β ^ 2 - ω ^ 2 * ε₁) :=
      Real.sqrt_pos.mpr (not_le.mp fun hk => hne (hc ▸ l3 hk))
    have k2 := Real.sqrt_nonneg (β ^ 2 - ω ^ 2 * ε₂)
    rw [h.continuity.2.2.1, hc] at l2
    have key : ((√(β ^ 2 - ω ^ 2 * ε₁) + √(β ^ 2 - ω ^ 2 * ε₂) : ℝ) : ℂ) * a₂ 0 1 = 0 := by
      push_cast
      linear_combination l2 + u2
    have := (mul_eq_zero.mp key).resolve_right hne
    rw [ofReal_eq_zero] at this
    linarith
  refine ⟨fun z hz => ?_, fun z hz => by rw [u1 z hz, h0, zero_mul]⟩
  have h1 := l1 (-z) (neg_nonneg.mpr hz)
  rwa [neg_neg, h.continuity.2.1, h0, zero_mul] at h1

end IsBoundWave

/-- The profiles `E = (-i q/(ω ε), 0, -β/(ω ε)) e^{qz}` of a TM wave. -/
noncomputable def tmE (ε ω β q : ℝ) (z : ℝ) : Fin 3 → ℂ :=
  ![-(I * q / (ω * ε)) * Real.exp (q * z), 0, -(β / (ω * ε)) * Real.exp (q * z)]

/-- The profile `B = (0, e^{qz}, 0)` of a TM wave. -/
noncomputable def tmB (q : ℝ) (z : ℝ) : Fin 3 → ℂ := ![0, Real.exp (q * z), 0]

private theorem hasDerivAt_cexp_mul (q z : ℝ) :
    HasDerivAt (fun z => (Real.exp (q * z) : ℂ)) (q * Real.exp (q * z)) z := by
  have h := (((hasDerivAt_id z).const_mul q).exp).ofReal_comp
  simp only [id_eq, mul_one] at h
  refine h.congr_deriv ?_
  push_cast
  ring

/-- The TM profiles are differentiable. -/
theorem differentiable_tm (ε ω β q : ℝ) :
    Differentiable ℝ (tmE ε ω β q) ∧ Differentiable ℝ (tmB q) := by
  have h : Differentiable ℝ fun z => (Real.exp (q * z) : ℂ) := fun z =>
    (hasDerivAt_cexp_mul q z).differentiableAt
  constructor <;> refine differentiable_pi.mpr fun i => ?_ <;> fin_cases i <;>
    simp only [tmE, tmB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;>
    first
      | exact differentiable_const _
      | exact h.const_mul _
      | exact h

/-- The TM profiles solve Maxwell's equations if `q² = β² - ω² ε`. -/
theorem maxwellEps_tm {ε ω β q : ℝ} (hε : ε ≠ 0) (hω : ω ≠ 0) (hq : q ^ 2 = β ^ 2 - ω ^ 2 * ε)
    (x : FourVector) :
    MaxwellEps ε (surfaceField β ω (tmE ε ω β q)) (surfaceField β ω (tmB q)) x := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  have hq' : (q : ℂ) ^ 2 = β ^ 2 - ω ^ 2 * ε := by exact_mod_cast hq
  obtain ⟨da, db⟩ := differentiable_tm ε ω β q
  have z0 : ∀ z : ℝ, deriv (fun _ : ℝ => (0 : ℂ)) z = 0 := fun z => deriv_const z 0
  have dexp : ∀ (c : ℂ) (z : ℝ), deriv (fun z => c * (Real.exp (q * z) : ℂ)) z
      = c * (q * Real.exp (q * z)) := fun c z => ((hasDerivAt_cexp_mul q z).const_mul c).deriv
  have a0 : (fun z => tmE ε ω β q z 0)
      = fun z => -(I * q / (ω * ε)) * Real.exp (q * z) := rfl
  have a1 : (fun z => tmE ε ω β q z 1) = fun _ => 0 := rfl
  have a2 : (fun z => tmE ε ω β q z 2)
      = fun z => -((β : ℂ) / (ω * ε)) * Real.exp (q * z) := rfl
  have b0 : (fun z => tmB q z 0) = fun _ => 0 := rfl
  have b1 : (fun z => tmB q z 1) = fun z => (Real.exp (q * z) : ℂ) := rfl
  have b2 : (fun z => tmB q z 2) = fun _ => 0 := rfl
  refine (maxwellEps_surfaceField_iff hε (fun i => differentiable_pi.mp da i _)
    fun i => differentiable_pi.mp db i _).mpr ?_
  rw [a0, a1, a2, b0, b1, b2, dexp, dexp, (hasDerivAt_cexp_mul q _).deriv]
  simp only [z0, tmE, tmB, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set X : ℂ := (Real.exp (q * x 3) : ℂ) with hX
  refine ⟨?_, ?_, by ring, ?_, by ring, by ring, ?_, by ring⟩
  · linear_combination (-((β : ℂ) * q * X / (ω * ε))) * I_sq
  · have h : (ω : ℂ) * ε * (q / (ω * ε)) = q := mul_div_cancel₀ _ (mul_ne_zero hω' hε')
    linear_combination (-(X * I ^ 2)) * h - (q * X : ℂ) * I_sq
  · have h : (ω : ℂ) * ε * (β / (ω * ε)) = β := mul_div_cancel₀ _ (mul_ne_zero hω' hε')
    linear_combination (-(I * X)) * h
  · rw [← sub_eq_zero]
    have e : -(I * q / (ω * ε)) * (q * X) - I * β * (-(β / (ω * ε)) * X) - I * ω * X
        = -(I * X / (ω * ε)) * (q ^ 2 - (β ^ 2 - ω ^ 2 * ε)) := by
      field_simp
      ring
    rw [e, hq', sub_self, mul_zero]

/-- The TM fields in one half space, from the profile of `b_y`. -/
private theorem tm_fields {ε ω β q : ℝ} (hε : ε ≠ 0) (hω : ω ≠ 0) {a b : ℝ → Fin 3 → ℂ} {c : ℂ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) {s : Set ℝ} {z : ℝ}
    (hs : UniqueDiffWithinAt ℝ s z) (hz : z ∈ s) (h0 : ∀ y ∈ s, b y 0 = 0 ∧ b y 2 = 0)
    (hc : ∀ y ∈ s, b y 1 = c * Real.exp (q * y)) {x : FourVector} (hx : x 3 = z)
    (hm : MaxwellEps ε (surfaceField β ω a) (surfaceField β ω b) x) :
    a z = c • tmE ε ω β q z ∧ b z = c • tmB q z := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
  obtain ⟨h1, -, h3, h4⟩ := IsBoundWave.tm_equations hε hω ha hb hs hz h0 hx hm
  have hd : I * ω * ε * a z 0 = c * (q * Real.exp (q * z)) :=
    hs.eq_deriv _ h1.hasDerivWithinAt
      (((hasDerivAt_cexp_mul q z).const_mul c).hasDerivWithinAt.congr hc (hc z hz))
  rw [hc z hz] at h4
  constructor <;> funext i <;> fin_cases i <;>
    simp only [tmE, tmB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Pi.smul_apply, smul_eq_mul, mul_zero]
  · field_simp
    linear_combination (-I) * hd + (ω * ε * a z 0 : ℂ) * I_sq
  · exact h3
  · field_simp
    refine mul_left_cancel₀ I_ne_zero ?_
    linear_combination h4
  · exact (h0 z hz).1
  · exact hc z hz
  · exact (h0 z hz).2

/-- **The bound TM wave is unique up to a factor**: its fields are the multiple of the profiles
`tmE`, `tmB` with the rates `κ₁` below and `-κ₂` above the surface. -/
theorem IsBoundWave.tm_unique {ε₁ ε₂ ω β : ℝ} {a₁ b₁ a₂ b₂ : ℝ → Fin 3 → ℂ} (hε₁ : ε₁ ≠ 0)
    (hε₂ : ε₂ ≠ 0) (hω : ω ≠ 0) (h : IsBoundWave ε₁ ε₂ ω β a₁ b₁ a₂ b₂)
    (htm : IsBoundWave.IsTM b₁ b₂) :
    ∃ c : ℂ, (∀ z ≤ 0, a₁ z = c • tmE ε₁ ω β (decayRate ε₁ ω β) z ∧
        b₁ z = c • tmB (decayRate ε₁ ω β) z) ∧
      ∀ z, 0 ≤ z → a₂ z = c • tmE ε₂ ω β (-decayRate ε₂ ω β) z ∧
        b₂ z = c • tmB (-decayRate ε₂ ω β) z := by
  obtain ⟨c, h1, h2, -⟩ := h.tm_profile hε₁ hε₂ hω htm
  refine ⟨c, fun z hz => ?_, fun z hz => ?_⟩
  · exact tm_fields hε₁ hω h.diff_a₁ h.diff_b₁ (uniqueDiffOn_Iic 0 z hz) hz htm.1 h1
      (x := fun _ => z) rfl (h.maxwell₁ _ hz)
  · refine tm_fields hε₂ hω h.diff_a₂ h.diff_b₂ (uniqueDiffOn_Ici 0 z hz) hz htm.2
      (fun y hy => ?_) (x := fun _ => z) rfl (h.maxwell₂ _ hz)
    rw [neg_mul]
    exact h2 y hy

/-- Decay on both sides, `κ_i² = β² - ω² ε_i`, and the matching `κ₁/ε₁ + κ₂/ε₂ = 0` give the
condition for a surface wave. -/
private theorem condition_of_rates {ε₁ ε₂ ω β κ₁ κ₂ : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0)
    (hω : ω ≠ 0) (s1 : 0 < κ₁) (s2 : 0 < κ₂) (q1 : κ₁ ^ 2 = β ^ 2 - ω ^ 2 * ε₁)
    (q2 : κ₂ ^ 2 = β ^ 2 - ω ^ 2 * ε₂) (hk : κ₁ / ε₁ + κ₂ / ε₂ = 0) :
    ε₁ * ε₂ < 0 ∧ ε₁ + ε₂ < 0 ∧ β ^ 2 = ω ^ 2 * (ε₁ * ε₂) / (ε₁ + ε₂) := by
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  rw [div_add_div _ _ hε₁ hε₂, div_eq_zero_iff, or_iff_left (mul_ne_zero hε₁ hε₂)] at hk
  have hneg : ε₁ * ε₂ < 0 := by
    refine lt_of_le_of_ne (not_lt.mp fun hpos => ?_) (mul_ne_zero hε₁ hε₂)
    have : 0 < κ₁ * ε₂ * ε₁ + ε₁ * κ₂ * ε₁ := by
      have h4 := mul_pos s1 hpos
      have h5 := mul_pos s2 (sq_pos_of_ne_zero hε₁)
      linarith
    rw [show κ₁ * ε₂ * ε₁ + ε₁ * κ₂ * ε₁
      = (κ₁ * ε₂ + ε₁ * κ₂) * ε₁ by ring, hk, zero_mul] at this
    exact lt_irrefl 0 this
  have hsq : (β ^ 2 - ω ^ 2 * ε₁) * ε₂ ^ 2 = (β ^ 2 - ω ^ 2 * ε₂) * ε₁ ^ 2 := by
    rw [← q1, ← q2, ← mul_pow, ← mul_pow, sq_eq_sq_iff_eq_or_eq_neg]
    exact Or.inr (by linear_combination hk)
  have hdiff : ε₂ - ε₁ ≠ 0 := fun e => by
    rw [sub_eq_zero.mp e] at hneg
    exact absurd hneg (not_lt.mpr (mul_self_nonneg _))
  have hrel : β ^ 2 * (ε₁ + ε₂) = ω ^ 2 * (ε₁ * ε₂) := by
    refine mul_left_cancel₀ hdiff ?_
    linear_combination hsq
  have hsum : ε₁ + ε₂ < 0 := by
    have h4 : β ^ 2 * (ε₁ + ε₂) < 0 := hrel ▸ mul_neg_of_pos_of_neg hω2 hneg
    exact neg_of_mul_neg_right h4 (sq_nonneg _)
  exact ⟨hneg, hsum, (eq_div_iff hsum.ne).mpr hrel⟩

/-- Under the condition for a surface wave the decaying profiles form one. -/
private theorem exists_isBoundWave_of_condition {ε₁ ε₂ ω β : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0)
    (hω : ω ≠ 0) (hneg : ε₁ * ε₂ < 0) (hsum : ε₁ + ε₂ < 0)
    (hβ : β ^ 2 = ω ^ 2 * (ε₁ * ε₂) / (ε₁ + ε₂)) :
    ∃ a₁ b₁ a₂ b₂, IsBoundWave ε₁ ε₂ ω β a₁ b₁ a₂ b₂ ∧ IsBoundWave.IsTM b₁ b₂ ∧
      ((∃ z ≤ 0, b₁ z 1 ≠ 0) ∨ ∃ z, 0 ≤ z ∧ b₂ z 1 ≠ 0) := by
  have hω2 : 0 < ω ^ 2 := sq_pos_of_ne_zero hω
  -- the two rates
  have rate : ∀ {ε ε' : ℝ}, ε ≠ 0 → ε + ε' < 0 → β ^ 2 = ω ^ 2 * (ε * ε') / (ε + ε') →
      0 < β ^ 2 - ω ^ 2 * ε ∧
        decayRate ε ω β = |ε| * (|ω| / √(-(ε + ε'))) := by
    intro ε ε' hε hs hb
    have hs' : 0 < -(ε + ε') := neg_pos.mpr hs
    have e : β ^ 2 - ω ^ 2 * ε = ε ^ 2 * (ω ^ 2 / -(ε + ε')) := by
      rw [hb]
      field_simp [hs.ne]
      ring
    refine ⟨e ▸ mul_pos (sq_pos_of_ne_zero hε) (div_pos hω2 hs'), ?_⟩
    rw [decayRate, e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs]
  obtain ⟨k1, r1⟩ := rate hε₁ hsum hβ
  obtain ⟨k2, r2⟩ := rate (ε := ε₂) (ε' := ε₁) hε₂ (by linarith)
    (by rw [hβ, mul_comm ε₁, add_comm ε₁])
  rw [add_comm ε₂] at r2
  have hmatch : decayRate ε₁ ω β / ε₁ = -decayRate ε₂ ω β / ε₂ := by
    rw [r1, r2]
    set s := |ω| / √(-(ε₁ + ε₂))
    rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_neg h2]
      field_simp
    · rw [abs_of_neg h1, abs_of_pos h2]
      field_simp
  set q1 := decayRate ε₁ ω β with hq1
  set q2 := decayRate ε₂ ω β with hq2
  have s1 : 0 < q1 := Real.sqrt_pos.mpr k1
  have s2 : 0 < q2 := Real.sqrt_pos.mpr k2
  have m1 : q1 ^ 2 = β ^ 2 - ω ^ 2 * ε₁ := Real.sq_sqrt k1.le
  have m2 : (-q2) ^ 2 = β ^ 2 - ω ^ 2 * ε₂ := by rw [neg_sq]; exact Real.sq_sqrt k2.le
  have bot : Tendsto (fun z : ℝ => (Real.exp (q1 * z) : ℂ)) atBot (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot s1)).ofReal
    simpa using h
  have top : Tendsto (fun z : ℝ => (Real.exp (-q2 * z) : ℂ)) atTop (𝓝 0) := by
    have h := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr s2))).ofReal
    simpa using h
  have lim : ∀ (ε q : ℝ) (l : Filter ℝ),
      Tendsto (fun z : ℝ => (Real.exp (q * z) : ℂ)) l (𝓝 0) →
      Tendsto (tmE ε ω β q) l (𝓝 0) ∧ Tendsto (tmB q) l (𝓝 0) := by
    intro ε q l h
    constructor <;> refine tendsto_pi_nhds.mpr fun i => ?_ <;> fin_cases i <;>
      simp only [tmE, tmB, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.zero_apply] <;>
      first
        | exact tendsto_const_nhds
        | exact h
        | simpa using h.const_mul (-(I * q / (ω * ε)))
        | simpa using h.const_mul (-((β : ℂ) / (ω * ε)))
  refine ⟨tmE ε₁ ω β q1, tmB q1, tmE ε₂ ω β (-q2), tmB (-q2),
    ⟨(differentiable_tm ε₁ ω β q1).1, (differentiable_tm ε₁ ω β q1).2,
      (differentiable_tm ε₂ ω β (-q2)).1, (differentiable_tm ε₂ ω β (-q2)).2,
      fun x _ => maxwellEps_tm hε₁ hω m1 x, fun x _ => maxwellEps_tm hε₂ hω m2 x,
      ?_, (lim ε₁ _ _ bot).1, (lim ε₁ _ _ bot).2, (lim ε₂ _ _ top).1, (lim ε₂ _ _ top).2⟩,
    ⟨fun z _ => ⟨rfl, rfl⟩, fun z _ => ⟨rfl, rfl⟩⟩, Or.inl ⟨0, le_rfl, ?_⟩⟩
  · refine ⟨?_, rfl, rfl, by simp [tmB]⟩
    have h1 : (ε₁ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε₁
    have h2 : (ε₂ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hε₂
    have h3 : (ω : ℂ) ≠ 0 := ofReal_ne_zero.mpr hω
    have h4 : (q1 : ℂ) / ε₁ = -(q2 : ℂ) / ε₂ := by exact_mod_cast hmatch
    have h5 : ∀ (q ε : ℝ), tmE ε ω β q 0 0 = -(I / ω) * ((q : ℂ) / ε) := fun q ε => by
      simp only [tmE, Matrix.cons_val_zero, mul_zero, Real.exp_zero, ofReal_one, mul_one]
      ring
    rw [h5, h5, ofReal_neg, h4]
  · simp [tmB]

/-- **The condition for a surface wave**: a TM wave bound to the surface between `ε₁` and `ε₂`
that does not vanish exists exactly if `ε₁ ε₂ < 0`, `ε₁ + ε₂ < 0` and
`β² = ω² ε₁ ε₂/(ε₁ + ε₂)`. -/
theorem exists_isBoundWave_tm_iff {ε₁ ε₂ ω β : ℝ} (hε₁ : ε₁ ≠ 0) (hε₂ : ε₂ ≠ 0) (hω : ω ≠ 0) :
    (∃ a₁ b₁ a₂ b₂, IsBoundWave ε₁ ε₂ ω β a₁ b₁ a₂ b₂ ∧ IsBoundWave.IsTM b₁ b₂ ∧
        ((∃ z ≤ 0, b₁ z 1 ≠ 0) ∨ ∃ z, 0 ≤ z ∧ b₂ z 1 ≠ 0)) ↔
      ε₁ * ε₂ < 0 ∧ ε₁ + ε₂ < 0 ∧ β ^ 2 = ω ^ 2 * (ε₁ * ε₂) / (ε₁ + ε₂) := by
  refine ⟨?_, fun ⟨hneg, hsum, hβ⟩ =>
    exists_isBoundWave_of_condition hε₁ hε₂ hω hneg hsum hβ⟩
  rintro ⟨a₁, b₁, a₂, b₂, h, htm, hne⟩
  obtain ⟨c, h1, h2, h3⟩ := h.tm_profile hε₁ hε₂ hω htm
  have hc : c ≠ 0 := by
    rintro rfl
    rcases hne with ⟨z, hz, h⟩ | ⟨z, hz, h⟩
    · exact h (by rw [h1 z hz, zero_mul])
    · exact h (by rw [h2 z hz, zero_mul])
  obtain ⟨k1, k2, hk⟩ := h3 hc
  have s1 : 0 < decayRate ε₁ ω β := Real.sqrt_pos.mpr k1
  have s2 : 0 < decayRate ε₂ ω β := Real.sqrt_pos.mpr k2
  have q1 : decayRate ε₁ ω β ^ 2 = β ^ 2 - ω ^ 2 * ε₁ := Real.sq_sqrt k1.le
  have q2 : decayRate ε₂ ω β ^ 2 = β ^ 2 - ω ^ 2 * ε₂ := Real.sq_sqrt k2.le
  exact condition_of_rates hε₁ hε₂ hω (Real.sqrt_pos.mpr k1) (Real.sqrt_pos.mpr k2)
    (Real.sq_sqrt k1.le) (Real.sq_sqrt k2.le) hk

end PhysicsMath.Optics.SurfaceWaves
