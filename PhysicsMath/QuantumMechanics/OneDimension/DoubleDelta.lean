module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.QuantumMechanics.OneDimension.PointInteraction

/-!
# Two attracting points: a model of a molecule

A particle of mass `m` in the potential `-λδ(x) - λδ(x - d)`, with `g = mλ/ħ²`. A bound state of
energy `-ħ²κ²/2m` is a state of the point interaction that vanishes at both infinities.

## Physical assumptions
- The time-independent Schrödinger equation with the matching condition of `IsPointState`.

## Main definitions
- `IsMoleculeLevel g d κ`: there is a bound state with decay constant `κ`
- `moleculeMode d κ σ`: `e^{-κ|x|} + σ e^{-κ|x-d|}`

## Main results
- `isMoleculeLevel_iff`: **the levels are `κ = g(1 ± e^{-κd})`**

The number of solutions, the splitting of the energies and the motion between the two points are
in `DoubleDeltaSplitting.lean`.

## Not covered
The self-adjoint operator, completeness of the states, and hence the time evolution of a general
initial state; the energies of the nuclei of a molecule.

## References
- S. Albeverio, F. Gesztesy, R. Høegh-Krohn, H. Holden, *Solvable Models in Quantum Mechanics*,
  Springer (1988)
-/

@[expose] public section

open Set Filter Topology Complex

namespace PhysicsMath.QuantumMechanics.OneDimension

/-- **A level of the molecule**: a bound state of `-λδ(x) - λδ(x-d)` with energy `-ħ²κ²/2m`,
where `g = mλ/ħ²`. -/
def IsMoleculeLevel (g d κ : ℝ) : Prop :=
  ∃ ψ : ℝ → ℂ, IsPointState (κ ^ 2) {0, d} (-(2 * g)) ψ ∧ ψ ≠ 0 ∧
    Tendsto ψ atTop (𝓝 0) ∧ Tendsto ψ atBot (𝓝 0)

/-- The wave function `e^{-κ|x|} + σ e^{-κ|x-d|}`: even about `d/2` for `σ = 1`, odd for
`σ = -1`. -/
noncomputable def moleculeMode (d κ σ x : ℝ) : ℝ :=
  Real.exp (-κ * |x|) + σ * Real.exp (-κ * |x - d|)

/-! ### Solutions of `ψ'' = κ²ψ` on an interval -/

private theorem exists_exp_eq {κ : ℝ} (hκ : κ ≠ 0) {ψ φ : ℝ → ℂ} {s : Set ℝ} (hs : IsOpen s)
    (hs' : IsPreconnected s)
    (h : ∀ x ∈ s, HasDerivAt ψ (φ x) x ∧ HasDerivAt φ ((κ ^ 2 : ℝ) • ψ x) x) :
    ∃ A B : ℂ, ∀ x ∈ s, ψ x = A * exp (κ * x) + B * exp (-(κ * x)) ∧
      φ x = κ * (A * exp (κ * x) - B * exp (-(κ * x))) := by
  have de : ∀ (c x : ℝ), HasDerivAt (fun y : ℝ => exp (c * y)) (c * exp (c * x)) x := by
    intro c x
    have := ((hasDerivAt_id x).const_mul c).ofReal_comp.cexp
    simp only [id, mul_one] at this
    push_cast at this
    rwa [mul_comm]
  have const : ∀ c : ℝ, c ^ 2 = κ ^ 2 → ∃ a, ∀ x ∈ s,
      (φ x + c * ψ x) * exp ((-c : ℝ) * x) = a := by
    intro c hc
    have d : ∀ x ∈ s, HasDerivAt (fun y : ℝ => (φ y + c * ψ y) * exp ((-c : ℝ) * y)) 0 x := by
      intro x hx
      refine (((h x hx).2.add ((h x hx).1.const_mul (c : ℂ))).mul (de (-c) x)).congr_deriv ?_
      have : (κ : ℂ) ^ 2 = (c : ℂ) ^ 2 := by exact_mod_cast hc.symm
      rw [real_smul, Pi.add_apply]
      push_cast
      rw [this]
      ring
    exact hs.exists_is_const_of_deriv_eq_zero hs'
      (fun x hx => (d x hx).differentiableAt.differentiableWithinAt) fun x hx => (d x hx).deriv
  obtain ⟨a, ha⟩ := const κ rfl
  obtain ⟨b, hb⟩ := const (-κ) (neg_sq κ)
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ
  refine ⟨a / (2 * κ), -b / (2 * κ), fun x hx => ?_⟩
  have e1 := ha x hx
  have e2 := hb x hx
  push_cast at e1 e2
  rw [neg_mul, exp_neg] at e1
  rw [neg_neg] at e2
  have u := exp_ne_zero ((κ : ℂ) * x)
  have f1 : φ x + κ * ψ x = a * exp (κ * x) := by
    rw [← e1]
    field_simp
  have f2 : φ x - κ * ψ x = b * exp (-(κ * x)) := by
    rw [← e2, exp_neg]
    field_simp
    ring
  constructor
  · field_simp
    linear_combination f1 - f2
  · field_simp
    linear_combination f1 + f2

/-! ### Necessity: the equation of the levels -/

private theorem level_of_isMoleculeLevel {g d κ : ℝ} (hd : 0 < d) (hκ : 0 < κ)
    (h : IsMoleculeLevel g d κ) :
    κ = g * (1 + Real.exp (-(κ * d))) ∨ κ = g * (1 - Real.exp (-(κ * d))) := by
  obtain ⟨ψ, hs, hne, ht, hb⟩ := h
  obtain ⟨φ, hf⟩ := hs.free
  have free : ∀ x, x ≠ 0 → x ≠ d → HasDerivAt ψ (φ x) x ∧ HasDerivAt φ ((κ ^ 2 : ℝ) • ψ x) x :=
    fun x h0 h1 => hf x (by simp [h0, h1])
  obtain ⟨A1, B1, h1⟩ := exists_exp_eq hκ.ne' isOpen_Iio isPreconnected_Iio
    (fun x (hx : x < 0) => free x hx.ne (hx.trans hd).ne)
  obtain ⟨A, B, h2⟩ := exists_exp_eq hκ.ne' isOpen_Ioo isPreconnected_Ioo
    (fun x (hx : x ∈ Ioo 0 d) => free x hx.1.ne' hx.2.ne)
  obtain ⟨A3, B3, h3⟩ := exists_exp_eq hκ.ne' isOpen_Ioi isPreconnected_Ioi
    (fun x (hx : d < x) => free x (hd.trans hx).ne' hx.ne')
  -- the growing exponentials are absent
  have up : Tendsto (fun x : ℝ => Real.exp (κ * x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hκ)
  have vanish : ∀ (P Q : ℂ) (u : ℝ → ℝ) (l : Filter ℝ) [l.NeBot],
      Tendsto u l atTop → Tendsto (fun x => P * (Real.exp (u x) : ℂ)
        + Q * (Real.exp (-u x) : ℂ)) l (𝓝 0) → P = 0 := by
    intro P Q u l _ hu hl
    have z : Tendsto (fun x => (Real.exp (-u x) : ℂ)) l (𝓝 0) := by
      have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hu).ofReal
      rwa [ofReal_zero] at this
    have p : Tendsto (fun x => P * (Real.exp (u x) : ℂ) * (Real.exp (-u x) : ℂ)) l (𝓝 0) := by
      have := (hl.sub (z.const_mul Q)).mul z
      simpa only [mul_zero, sub_zero, add_sub_cancel_right] using this
    refine tendsto_nhds_unique (tendsto_const_nhds.congr fun x => ?_) p
    rw [mul_assoc, ← ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ofReal_one,
      mul_one]
  have A30 : A3 = 0 := by
    refine vanish A3 B3 (fun x => κ * x) atTop (tendsto_id.const_mul_atTop hκ) (ht.congr' ?_)
    filter_upwards [eventually_gt_atTop d] with x hx
    rw [(h3 x hx).1]
    simp only [ofReal_exp, ofReal_neg, ofReal_mul]
  have B10 : B1 = 0 := by
    refine vanish B1 A1 (fun x => κ * x) atTop (tendsto_id.const_mul_atTop hκ)
      ((hb.comp tendsto_neg_atTop_atBot).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Function.comp_apply, (h1 (-x) (neg_neg_of_pos hx)).1]
    push_cast
    rw [mul_neg, neg_neg, add_comm]
  -- the values and derivatives on the closed intervals
  have cont : ∀ (P Q : ℂ) (t : Set ℝ), (∀ x ∈ t, ψ x = P * exp (κ * x) + Q * exp (-(κ * x))) →
      ∀ x ∈ closure t, ψ x = P * exp (κ * x) + Q * exp (-(κ * x)) := fun P Q t h =>
    fun x hx => EqOn.closure (s := t) h hs.continuous (by fun_prop) hx
  have c1 := cont A1 0 (Iio 0) fun x hx => by rw [(h1 x hx).1, B10]
  have c2 := cont A B (Ioo 0 d) fun x hx => (h2 x hx).1
  have c3 := cont 0 B3 (Ioi d) fun x hx => by rw [(h3 x hx).1, A30]
  rw [closure_Iio] at c1
  rw [closure_Ioo hd.ne] at c2
  rw [closure_Ioi] at c3
  have der : ∀ (P Q : ℂ) (t : Set ℝ) (c : ℝ), c ∈ t →
      (∀ x ∈ t, ψ x = P * exp (κ * x) + Q * exp (-(κ * x))) →
      HasDerivWithinAt ψ (κ * (P * exp (κ * c) - Q * exp (-(κ * c)))) t c := by
    intro P Q t c hc h
    have e : ∀ (r : ℝ), HasDerivAt (fun y : ℝ => exp (r * y)) (r * exp (r * c)) c := by
      intro r
      have := ((hasDerivAt_id c).const_mul r).ofReal_comp.cexp
      simp only [id, mul_one] at this
      push_cast at this
      rwa [mul_comm]
    have := ((e κ).const_mul P).add ((e (-κ)).const_mul Q)
    push_cast at this
    simp only [neg_mul] at this
    refine (this.hasDerivWithinAt.congr_of_mem h hc).congr_deriv ?_
    ring
  set E : ℂ := exp (κ * d) with hE
  have E0 : E ≠ 0 := exp_ne_zero _
  have hκ' : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
  -- values at the two points
  have v0 : ψ 0 = A1 := by
    rw [c1 0 self_mem_Iic]
    simp
  have v0' : ψ 0 = A + B := by
    rw [c2 0 ⟨le_rfl, hd.le⟩]
    simp
  have vd : ψ d = A * E + B * E⁻¹ := by rw [c2 d ⟨hd.le, le_rfl⟩, exp_neg]
  have vd' : ψ d = B3 * E⁻¹ := by rw [c3 d self_mem_Ici, exp_neg, zero_mul, zero_add]
  -- the jumps
  have j0 : (κ : ℂ) * B = g * A1 := by
    obtain ⟨dl, dr, hl, hr, hj⟩ := hs.jump 0 (by simp)
    have l := (uniqueDiffOn_Iic (0 : ℝ) 0 self_mem_Iic).eq_deriv _ hl
      (der A1 0 (Iic 0) 0 self_mem_Iic c1)
    have r := (uniqueDiffOn_Icc hd 0 ⟨le_rfl, hd.le⟩).eq_deriv _
      (hr.mono Icc_subset_Ici_self) (der A B (Icc 0 d) 0 ⟨le_rfl, hd.le⟩ c2)
    rw [l, r, v0, real_smul] at hj
    simp only [ofReal_zero, mul_zero, neg_zero, exp_zero, mul_one] at hj
    push_cast at hj
    have s : A + B = A1 := v0'.symm.trans v0
    linear_combination (-1 / 2 : ℂ) * hj + (κ / 2 : ℂ) * s
  have jd : (κ : ℂ) * (A * E) = g * (B3 * E⁻¹) := by
    obtain ⟨dl, dr, hl, hr, hj⟩ := hs.jump d (by simp)
    have l := (uniqueDiffOn_Icc hd d ⟨hd.le, le_rfl⟩).eq_deriv _
      (hl.mono Icc_subset_Iic_self) (der A B (Icc 0 d) d ⟨hd.le, le_rfl⟩ c2)
    have r := (uniqueDiffOn_Ici (d : ℝ) d self_mem_Ici).eq_deriv _ hr
      (der 0 B3 (Ici d) d self_mem_Ici c3)
    rw [l, r, vd', real_smul, exp_neg, ← hE] at hj
    push_cast at hj
    have s : A * E + B * E⁻¹ = B3 * E⁻¹ := vd.symm.trans vd'
    linear_combination (-1 / 2 : ℂ) * hj + (κ / 2 : ℂ) * s
  -- the two linear equations for the values at the points
  set α := A1 with hα
  set β := B3 * E⁻¹ with hβ
  have s0 : A + B = α := v0'.symm.trans v0
  have sd : A * E + B * E⁻¹ = β := vd.symm.trans vd'
  have eq1 : ((κ : ℂ) - g) * α = g * E⁻¹ * β := by
    have : (κ : ℂ) * A = g * E⁻¹ * β := by
      have := congrArg (· * E⁻¹) jd
      rw [mul_assoc (κ : ℂ), mul_assoc A, mul_inv_cancel₀ E0, mul_one] at this
      rw [this]
      ring
    linear_combination this + j0 - (κ : ℂ) * s0
  have eq2 : ((κ : ℂ) - g) * β = g * E⁻¹ * α := by
    linear_combination -(κ : ℂ) * sd + jd + E⁻¹ * j0
  have nz : α ≠ 0 := by
    intro a0
    have B0 : B = 0 := by
      rw [a0, mul_zero] at j0
      exact (mul_eq_zero.1 j0).resolve_left hκ'
    have A0 : A = 0 := by rw [← s0, B0, add_zero] at a0; exact a0
    have β0 : β = 0 := by rw [← sd, A0, B0, zero_mul, zero_mul, add_zero]
    have B30 : B3 = 0 := (mul_eq_zero.1 (hβ.symm.trans β0)).resolve_right (inv_ne_zero E0)
    refine hne (funext fun x => ?_)
    rcases le_or_gt x 0 with h | h
    · rw [c1 x h, a0, zero_mul, zero_mul, add_zero, Pi.zero_apply]
    rcases le_or_gt x d with h' | h'
    · rw [c2 x ⟨h.le, h'⟩, A0, B0, zero_mul, zero_mul, add_zero, Pi.zero_apply]
    · rw [c3 x h'.le, B30, zero_mul, zero_mul, add_zero, Pi.zero_apply]
  have key : (((κ : ℂ) - g) - g * E⁻¹) * (((κ : ℂ) - g) + g * E⁻¹) * α = 0 := by
    linear_combination ((κ : ℂ) - g) * eq1 + (g : ℂ) * E⁻¹ * eq2
  have eR : E⁻¹ = (Real.exp (-(κ * d)) : ℂ) := by
    rw [hE, ← exp_neg]
    simp only [ofReal_exp, ofReal_neg, ofReal_mul]
  rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_right nz) with h | h <;> rw [eR] at h
  · left
    have : κ - g - g * Real.exp (-(κ * d)) = 0 := by exact_mod_cast h
    linear_combination this
  · right
    have : κ - g + g * Real.exp (-(κ * d)) = 0 := by exact_mod_cast h
    linear_combination this

/-! ### Sufficiency: the two states -/

private theorem hasDerivAt_expAbs (κ c : ℝ) {x s : ℝ}
    (h : (fun y => |y - c|) =ᶠ[𝓝 x] fun y => s * (y - c)) :
    HasDerivAt (fun y => Real.exp (-κ * |y - c|)) (-κ * s * Real.exp (-κ * |x - c|)) x := by
  have d := ((((hasDerivAt_id x).sub_const c).const_mul s).const_mul (-κ)).exp
  simp only [id, mul_one] at d
  have e := h.eq_of_nhds
  refine (d.congr_of_eventuallyEq (h.mono fun y hy => by simp only [hy])).congr_deriv ?_
  rw [e, mul_comm]

private theorem abs_sub_eventually {x c : ℝ} (h : x ≠ c) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ (fun y => |y - c|) =ᶠ[𝓝 x] fun y => s * (y - c) := by
  rcases lt_or_gt_of_ne h with h | h
  · refine ⟨-1, neg_one_sq, ?_⟩
    filter_upwards [Iio_mem_nhds h] with y hy
    rw [abs_of_neg (sub_neg.2 hy), neg_one_mul]
  · refine ⟨1, one_pow 2, ?_⟩
    filter_upwards [Ioi_mem_nhds h] with y hy
    rw [abs_of_pos (sub_pos.2 hy), one_mul]

/-- The one-sided derivative of `e^{-κ|y - c|}` at the kink `c`. -/
private theorem hasDerivWithinAt_expAbs_self (κ c s : ℝ) {t : Set ℝ}
    (h : ∀ y ∈ t, |y - c| = s * (y - c)) (hc : c ∈ t) :
    HasDerivWithinAt (fun y => Real.exp (-κ * |y - c|)) (-κ * s) t c := by
  have d := ((((hasDerivAt_id c).sub_const c).const_mul s).const_mul (-κ)).exp
  simp only [id, mul_one, sub_self, mul_zero, Real.exp_zero, one_mul] at d
  exact d.hasDerivWithinAt.congr_of_mem (fun y hy => by simp only [h y hy]) hc

private theorem isMoleculeLevel_of_mode {g d κ σ : ℝ} (hd : 0 < d) (hκ : 0 < κ)
    (hσ : σ ^ 2 = 1) (h : κ = g * (1 + σ * Real.exp (-(κ * d)))) : IsMoleculeLevel g d κ := by
  set f : ℝ → ℝ := moleculeMode d κ σ with hf
  have E1 : Real.exp (-(κ * d)) < 1 := Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hκ hd))
  have f0 : f 0 = 1 + σ * Real.exp (-(κ * d)) := by
    simp only [hf, moleculeMode, abs_zero, mul_zero, Real.exp_zero, zero_sub, abs_neg,
      abs_of_pos hd, neg_mul]
  have fd : f d = σ * f 0 := by
    rw [f0]
    simp only [hf, moleculeMode, sub_self, abs_zero, mul_zero, Real.exp_zero, abs_of_pos hd,
      neg_mul]
    linear_combination -Real.exp (-(κ * d)) * hσ
  have cont : Continuous f := by
    simp only [hf]
    unfold moleculeMode
    fun_prop
  refine ⟨fun x => (f x : ℂ), ⟨continuous_ofReal.comp cont, ?_, ?_⟩, ?_, ?_, ?_⟩
  · set f' : ℝ → ℝ := deriv f with hf'
    refine ⟨fun x => (f' x : ℂ), fun x hx => ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    obtain ⟨s, hs, es⟩ := abs_sub_eventually hx.1
    obtain ⟨u, hu, eu⟩ := abs_sub_eventually hx.2
    have first : ∀ y, (fun z => |z - 0|) =ᶠ[𝓝 y] (fun z => s * (z - 0)) →
        (fun z => |z - d|) =ᶠ[𝓝 y] (fun z => u * (z - d)) →
        HasDerivAt f (-κ * s * Real.exp (-κ * |y - 0|)
          + σ * (-κ * u * Real.exp (-κ * |y - d|))) y := by
      intro y h1 h2
      have e : f = fun z => Real.exp (-κ * |z - 0|) + σ * Real.exp (-κ * |z - d|) := by
        funext z
        rw [hf, moleculeMode, sub_zero]
      rw [e]
      exact (hasDerivAt_expAbs κ 0 h1).add ((hasDerivAt_expAbs κ d h2).const_mul σ)
    have d1 := first x es eu
    have near : f' =ᶠ[𝓝 x] fun y => -κ * s * Real.exp (-κ * |y - 0|)
        + σ * (-κ * u * Real.exp (-κ * |y - d|)) := by
      filter_upwards [es.eventuallyEq_nhds, eu.eventuallyEq_nhds] with y h1 h2
      exact (first y h1 h2).deriv
    have d2 : HasDerivAt f' (κ ^ 2 * f x) x := by
      refine ((((hasDerivAt_expAbs κ 0 es).const_mul (-κ * s)).add
        (((hasDerivAt_expAbs κ d eu).const_mul (-κ * u)).const_mul σ)).congr_of_eventuallyEq
          near).congr_deriv ?_
      rw [hf, moleculeMode, sub_zero]
      linear_combination κ ^ 2 * Real.exp (-κ * |x|) * hs
        + κ ^ 2 * σ * Real.exp (-κ * |x - d|) * hu
    refine ⟨?_, ?_⟩
    · beta_reduce
      have : f' x = _ := near.eq_of_nhds
      rw [this]
      exact d1.ofReal_comp
    · rw [real_smul, ← ofReal_mul]
      exact d2.ofReal_comp
  · -- the jumps
    intro c hc
    have side : ∀ (t : Set ℝ) (c a b : ℝ), c ∈ t →
        HasDerivWithinAt (fun y => Real.exp (-κ * |y - 0|)) a t c →
        HasDerivWithinAt (fun y => Real.exp (-κ * |y - d|)) b t c →
        HasDerivWithinAt (fun x => (f x : ℂ)) ((a + σ * b : ℝ) : ℂ) t c := by
      intro t c a b _ h1 h2
      have e : f = fun z => Real.exp (-κ * |z - 0|) + σ * Real.exp (-κ * |z - d|) := by
        funext z
        rw [hf, moleculeMode, sub_zero]
      rw [e]
      exact (h1.add (h2.const_mul σ)).ofReal_comp
    have κf : κ = g * f 0 := by rw [f0]; exact h
    have smooth : ∀ (c c' : ℝ), c ≠ c' → ∃ a, ∀ t : Set ℝ,
        HasDerivWithinAt (fun y => Real.exp (-κ * |y - c'|)) a t c := by
      intro c c' hcc
      obtain ⟨s, -, es⟩ := abs_sub_eventually hcc
      exact ⟨_, fun t => (hasDerivAt_expAbs κ c' es).hasDerivWithinAt⟩
    have left : ∀ c : ℝ, HasDerivWithinAt (fun y => Real.exp (-κ * |y - c|)) (-κ * -1) (Iic c) c :=
      fun c => hasDerivWithinAt_expAbs_self κ c (-1) (fun y hy => by
        rw [abs_of_nonpos (sub_nonpos.2 hy), neg_one_mul]) self_mem_Iic
    have right : ∀ c : ℝ, HasDerivWithinAt (fun y => Real.exp (-κ * |y - c|)) (-κ * 1) (Ici c) c :=
      fun c => hasDerivWithinAt_expAbs_self κ c 1 (fun y hy => by
        rw [abs_of_nonneg (sub_nonneg.2 hy), one_mul]) self_mem_Ici
    rw [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · obtain ⟨a, ha⟩ := smooth 0 d hd.ne
      refine ⟨_, _, side _ 0 _ _ self_mem_Iic (left 0) (ha _),
        side _ 0 _ _ self_mem_Ici (right 0) (ha _), ?_⟩
      rw [real_smul, ← ofReal_sub, ← ofReal_mul, ofReal_inj]
      linear_combination -2 * κf
    · obtain ⟨a, ha⟩ := smooth c 0 hd.ne'
      refine ⟨_, _, side _ c _ _ self_mem_Iic (ha _) (left c),
        side _ c _ _ self_mem_Ici (ha _) (right c), ?_⟩
      rw [real_smul, ← ofReal_sub, ← ofReal_mul, ofReal_inj, fd]
      linear_combination -2 * σ * κf
  · intro z
    have := congrFun z 0
    simp only [Pi.zero_apply, ofReal_eq_zero] at this
    have pos : 0 < g * f 0 := by
      rw [f0, ← h]
      exact hκ
    rw [this, mul_zero] at pos
    exact lt_irrefl _ pos
  all_goals
    have lim : ∀ (l : Filter ℝ) (c : ℝ), Tendsto (fun y => |y - c|) l atTop →
        Tendsto (fun y => Real.exp (-κ * |y - c|)) l (𝓝 0) := fun l c h =>
      Real.tendsto_exp_atBot.comp (h.const_mul_atTop_of_neg (neg_neg_of_pos hκ))
    have total : ∀ l : Filter ℝ, (∀ c : ℝ, Tendsto (fun y => |y - c|) l atTop) →
        Tendsto (fun x => (f x : ℂ)) l (𝓝 0) := fun l h => by
      have := ((lim l 0 (h 0)).add ((lim l d (h d)).const_mul σ)).ofReal
      simp only [mul_zero, add_zero, sub_zero, ofReal_zero] at this
      exact this
  · exact total _ fun c => tendsto_abs_atTop_atTop.comp (tendsto_atTop_add_const_right _ _
      tendsto_id)
  · exact total _ fun c => tendsto_abs_atBot_atTop.comp (tendsto_atBot_add_const_right _ _
      tendsto_id)

/-- **The levels of the molecule** are the solutions of `κ = g(1 ± e^{-κd})`. -/
theorem isMoleculeLevel_iff {g d κ : ℝ} (hd : 0 < d) (hκ : 0 < κ) :
    IsMoleculeLevel g d κ ↔
      κ = g * (1 + Real.exp (-(κ * d))) ∨ κ = g * (1 - Real.exp (-(κ * d))) := by
  refine ⟨level_of_isMoleculeLevel hd hκ, fun h => h.elim (fun h => ?_) fun h => ?_⟩
  · exact isMoleculeLevel_of_mode (σ := 1) hd hκ (one_pow 2) (by rwa [one_mul])
  · exact isMoleculeLevel_of_mode (σ := -1) hd hκ neg_one_sq
      (by rwa [neg_one_mul, ← sub_eq_add_neg])

end PhysicsMath.QuantumMechanics.OneDimension
