module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Electromagnetism.Electrostatics.Static
public import PhysicsMath.Mathematics.PathSpeed
public import PhysicsMath.Mathematics.RadialLaplacianPointwise

/-!
# The retarded time of a moving point charge

A charge moves on the path `r(s)`. A signal with the speed of light (`c = 1`) that leaves the
charge at the time `s` reaches the point `x` at the time `s + |x - r(s)|`. For a charge that is
slower than light by a fixed margin, `|r'(s)| ≤ β < 1`, there is exactly one time of emission for
every event `(t, x)`: the retarded time `s`, with `t - s = |x - r(s)|`. With `R = x - r(s)`,
`n = R/|R|`, `v = r'(s)` and `κ = 1 - n·v > 0`, it has away from the path the derivatives
`∂s/∂t = 1/κ` and `∇s = -n/κ`, and it is as smooth as the path.

## Physical assumptions
- None beyond the Maxwell theory. The path `r` describes the system.

## Main definitions
- `SlowerThanLight r β`: the path is `C²` and `|r'| ≤ β < 1`
- `retardedTime r x`, `retardedSeparation r x` (`R`), `retardedDirection r x` (`n`),
  `dopplerFactor r x` (`κ`), `retardedDistance r x` (`κ |R|`)
- `hyperbolicPath`: the charge with constant proper acceleration

## Main results
- `existsUnique_retardedTime`, `continuous_retardedTime`
- `contDiffAt_retardedTime`, `partialDeriv_zero_retardedTime`, `partialDeriv_succ_retardedTime`
- `hasDerivAt_arrivalTime`: the time of arrival grows with the rate `κ` of the time of emission
- `retardedTime_unique_of_radius_deriv_lt_one`: for `|r'| < 1` alone there is at most one
- `not_exists_retardedTime_hyperbolicPath`: but possibly none

## Not covered
- Charges that reach the speed of light.

## References
- A. Liénard, *Champ électrique et magnétique produit par une charge électrique concentrée en un
  point et animée d'un mouvement quelconque*, L'Éclairage Électrique **16** (1898) 5
- E. Wiechert, *Elektrodynamische Elementargesetze*, Ann. Phys. **309** (1901) 667
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §63
-/

@[expose] public section

open Filter Matrix PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology ContDiff

namespace PhysicsMath.Electromagnetism.MovingCharge

/-- The path `r` of a charge is `C²` and its speed stays below `β < 1`. -/
structure SlowerThanLight (r : ℝ → Space) (β : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 r
  lt_one : β < 1
  speed_le : ∀ t, radius (deriv r t) ≤ β

variable {r : ℝ → Space} {β : ℝ} {x : FourVector} {s : ℝ} {y : Space}

theorem SlowerThanLight.nonneg (h : SlowerThanLight r β) : 0 ≤ β :=
  (radius_nonneg _).trans (h.speed_le 0)

theorem SlowerThanLight.differentiable (h : SlowerThanLight r β) : Differentiable ℝ r :=
  h.contDiff.differentiable two_ne_zero

theorem SlowerThanLight.radius_sub_le (h : SlowerThanLight r β) (a b : ℝ) :
    radius (r b - r a) ≤ β * |b - a| :=
  radius_sub_le_of_radius_deriv_le h.differentiable h.speed_le a b

/-! ### The time of arrival -/

/-- The time `s + |y - r(s)|` at which a signal that leaves the charge at the time `s` arrives at
the point `y`. -/
noncomputable def arrivalTime (r : ℝ → Space) (y : Space) (s : ℝ) : ℝ :=
  s + radius (y - r s)

theorem SlowerThanLight.mul_le_arrivalTime_sub (h : SlowerThanLight r β) (y : Space) {a b : ℝ}
    (hab : a ≤ b) : (1 - β) * (b - a) ≤ arrivalTime r y b - arrivalTime r y a := by
  have h1 := radius_add_le (y - r b) (r b - r a)
  rw [sub_add_sub_cancel] at h1
  have h2 := h.radius_sub_le a b
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at h2
  unfold arrivalTime
  linarith

theorem SlowerThanLight.strictMono_arrivalTime (h : SlowerThanLight r β) (y : Space) :
    StrictMono (arrivalTime r y) := fun a b hab => by
  have h1 := h.mul_le_arrivalTime_sub y hab.le
  have h2 := mul_pos (sub_pos.2 h.lt_one) (sub_pos.2 hab)
  linarith

theorem SlowerThanLight.continuous_arrivalTime (h : SlowerThanLight r β) (y : Space) :
    Continuous (arrivalTime r y) :=
  continuous_id.add (continuous_radius.comp (continuous_const.sub h.differentiable.continuous))

theorem SlowerThanLight.exists_arrivalTime_eq (h : SlowerThanLight r β) (y : Space) (t : ℝ) :
    ∃ s, arrivalTime r y s = t := by
  set b : ℝ := (t - arrivalTime r y 0) / (1 - β) with hb
  have h1 : (1 - β) * b = t - arrivalTime r y 0 :=
    mul_div_cancel₀ _ (sub_pos.2 h.lt_one).ne'
  have hmem : t ∈ Set.uIcc (arrivalTime r y 0) (arrivalTime r y b) := by
    rcases le_total 0 b with h0 | h0
    · have h2 := h.mul_le_arrivalTime_sub y h0
      have h3 := mul_nonneg (sub_pos.2 h.lt_one).le h0
      exact Set.mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    · have h2 := h.mul_le_arrivalTime_sub y h0
      have h3 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.2 h.lt_one).le h0
      exact Set.mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (h.continuous_arrivalTime y).continuousOn hmem
  exact ⟨s, hs⟩

/-! ### The retarded time -/

/-- The retarded time of the event `x`: the time `s` with `t - s = |x - r(s)|`. It is meaningful
if such a time exists and is unique, as for a path that is `SlowerThanLight`. -/
noncomputable def retardedTime (r : ℝ → Space) (x : FourVector) : ℝ :=
  Classical.epsilon fun s => x 0 - s = radius (spatial x - r s)

/-- **There is exactly one retarded time** for every event. -/
theorem SlowerThanLight.existsUnique_retardedTime (h : SlowerThanLight r β) (x : FourVector) :
    ∃! s, x 0 - s = radius (spatial x - r s) := by
  obtain ⟨s, hs⟩ := h.exists_arrivalTime_eq (spatial x) (x 0)
  have key : ∀ u, x 0 - u = radius (spatial x - r u) ↔ arrivalTime r (spatial x) u = x 0 := by
    intro u
    unfold arrivalTime
    constructor <;> intro hu <;> linarith
  refine ⟨s, (key s).2 hs, fun u hu => ?_⟩
  exact (h.strictMono_arrivalTime (spatial x)).injective (((key u).1 hu).trans hs.symm)

/-- The defining equation `t - s = |x - r(s)|`. -/
theorem SlowerThanLight.retardedTime_spec (h : SlowerThanLight r β) (x : FourVector) :
    x 0 - retardedTime r x = radius (spatial x - r (retardedTime r x)) :=
  Classical.epsilon_spec (h.existsUnique_retardedTime x).exists

theorem SlowerThanLight.retardedTime_eq (h : SlowerThanLight r β)
    (hs : x 0 - s = radius (spatial x - r s)) : retardedTime r x = s :=
  (h.existsUnique_retardedTime x).unique (h.retardedTime_spec x) hs

/-- The retarded time depends on the event in a Lipschitz way. -/
theorem SlowerThanLight.abs_retardedTime_sub_le (h : SlowerThanLight r β) (x x' : FourVector) :
    (1 - β) * |retardedTime r x' - retardedTime r x|
      ≤ |x' 0 - x 0| + radius (spatial x' - spatial x) := by
  set s := retardedTime r x with hs
  set s' := retardedTime r x' with hs'
  have h1 : arrivalTime r (spatial x') s' = x' 0 := by
    have := h.retardedTime_spec x'
    unfold arrivalTime
    linarith
  have h2 := h.retardedTime_spec x
  rw [← hs] at h2
  have h3 : |arrivalTime r (spatial x') s - x 0| ≤ radius (spatial x' - spatial x) := by
    have e : arrivalTime r (spatial x') s - x 0
        = radius (spatial x' - r s) - radius (spatial x - r s) := by
      unfold arrivalTime
      linarith
    rw [e, abs_le]
    have a := radius_sub_le_radius_sub (spatial x' - r s) (spatial x - r s)
    have b := radius_sub_le_radius_sub (spatial x - r s) (spatial x' - r s)
    rw [sub_sub_sub_cancel_right] at a b
    have c := radius_sub_comm (spatial x) (spatial x')
    constructor <;> linarith
  have h4 : (1 - β) * |s' - s| ≤ |x' 0 - arrivalTime r (spatial x') s| := by
    rw [← h1]
    rcases le_total s s' with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]
      exact (h.mul_le_arrivalTime_sub _ hle).trans (le_abs_self _)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hle),
        abs_sub_comm (arrivalTime r (spatial x') s')]
      exact (h.mul_le_arrivalTime_sub _ hle).trans (le_abs_self _)
  refine h4.trans ?_
  have := abs_sub_le (x' 0) (x 0) (arrivalTime r (spatial x') s)
  rw [abs_sub_comm (x 0)] at this
  linarith

/-- The retarded time is continuous everywhere, also on the path. -/
theorem SlowerThanLight.continuous_retardedTime (h : SlowerThanLight r β) :
    Continuous (retardedTime r) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hpos := sub_pos.2 h.lt_one
  have hb : Continuous fun x' : FourVector =>
      (|x' 0 - x 0| + radius (spatial x' - spatial x)) / (1 - β) := by fun_prop
  have h0 := hb.tendsto x
  simp only [sub_self, abs_zero, radius_zero, add_zero, zero_div] at h0
  refine tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) (fun x' => ?_) h0)
  rw [Real.norm_eq_abs, le_div_iff₀ hpos, mul_comm]
  exact h.abs_retardedTime_sub_le x x'

/-! ### The quantities at the retarded time -/

/-- The vector `R = x - r(s)` from the charge at the retarded time to the point of observation. -/
noncomputable def retardedSeparation (r : ℝ → Space) (x : FourVector) : Space :=
  spatial x - r (retardedTime r x)

/-- The unit vector `n = R/|R|`. -/
noncomputable def retardedDirection (r : ℝ → Space) (x : FourVector) : Space :=
  (radius (retardedSeparation r x))⁻¹ • retardedSeparation r x

/-- The factor `κ = 1 - n·v`, the rate of the time of arrival per time of emission. -/
noncomputable def dopplerFactor (r : ℝ → Space) (x : FourVector) : ℝ :=
  1 - retardedDirection r x ⬝ᵥ deriv r (retardedTime r x)

/-- The distance `κ |R| = |R| - R·v` in the denominator of the potential. -/
noncomputable def retardedDistance (r : ℝ → Space) (x : FourVector) : ℝ :=
  radius (retardedSeparation r x)
    - retardedSeparation r x ⬝ᵥ deriv r (retardedTime r x)

theorem SlowerThanLight.radius_retardedSeparation (h : SlowerThanLight r β) (x : FourVector) :
    radius (retardedSeparation r x) = x 0 - retardedTime r x :=
  (h.retardedTime_spec x).symm

/-- Away from the path the retarded separation is not zero. -/
theorem SlowerThanLight.retardedSeparation_ne_zero (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) : retardedSeparation r x ≠ 0 := by
  intro h0
  have h1 := h.radius_retardedSeparation x
  rw [h0, radius_zero] at h1
  rw [retardedSeparation, sub_eq_zero, ← sub_eq_zero.1 h1.symm] at h0
  exact hx h0

/-- The events away from the path form an open set. -/
theorem SlowerThanLight.isOpen_ne_path (h : SlowerThanLight r β) :
    IsOpen {x : FourVector | spatial x ≠ r (x 0)} :=
  isOpen_ne_fun spatial.continuous (h.differentiable.continuous.comp (continuous_apply 0))

theorem SlowerThanLight.retardedDistance_eq (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) :
    retardedDistance r x = dopplerFactor r x * radius (retardedSeparation r x) := by
  have h0 := (radius_pos (h.retardedSeparation_ne_zero hx)).ne'
  rw [retardedDistance, dopplerFactor, retardedDirection, smul_dotProduct, smul_eq_mul]
  field_simp

theorem SlowerThanLight.mul_radius_le_retardedDistance (h : SlowerThanLight r β)
    (x : FourVector) :
    (1 - β) * radius (retardedSeparation r x) ≤ retardedDistance r x := by
  have h1 := dotProduct_le_radius_mul (retardedSeparation r x) (deriv r (retardedTime r x))
  have h2 := mul_le_mul_of_nonneg_left (h.speed_le (retardedTime r x))
    (radius_nonneg (retardedSeparation r x))
  unfold retardedDistance
  linarith

theorem SlowerThanLight.retardedDistance_pos (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) : 0 < retardedDistance r x :=
  (mul_pos (sub_pos.2 h.lt_one) (radius_pos (h.retardedSeparation_ne_zero hx))).trans_le
    (h.mul_radius_le_retardedDistance x)

theorem SlowerThanLight.dopplerFactor_pos (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) : 0 < dopplerFactor r x := by
  have h1 := h.retardedDistance_pos hx
  rw [h.retardedDistance_eq hx] at h1
  exact pos_of_mul_pos_left h1 (radius_nonneg _)

/-- A signal from the charge at the time `s` arrives at the time `s + |y - r(s)|`, which grows
with the rate `κ = 1 - n·v`. -/
theorem hasDerivAt_arrivalTime (hr : DifferentiableAt ℝ r s) (hy : y ≠ r s) :
    HasDerivAt (arrivalTime r y)
      (1 - ((radius (y - r s))⁻¹ • (y - r s)) ⬝ᵥ deriv r s) s := by
  have h := (hasDerivAt_id' s).add
    ((hr.hasDerivAt.const_sub y).radius (sub_ne_zero.2 hy))
  refine h.congr_deriv ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_neg]
  ring

/-! ### Smoothness -/

/-- The linear map `(h_t, h) ↦ (h_t + n·(h - h_t v), h)`. -/
private noncomputable def shearMap (n v : Space) : FourVector →L[ℝ] FourVector :=
  LinearMap.toContinuousLinearMap
    { toFun := fun h => Fin.cons (h 0 + n ⬝ᵥ (spatial h - h 0 • v)) (spatial h)
      map_add' := fun a b => by
        funext μ
        refine Fin.cases ?_ (fun i => ?_) μ
        · simp only [Pi.add_apply, Fin.cons_zero, map_add, add_smul, dotProduct_sub,
            dotProduct_add]
          ring
        · simp
      map_smul' := fun c a => by
        funext μ
        refine Fin.cases ?_ (fun i => ?_) μ
        · simp only [Pi.smul_apply, Fin.cons_zero, map_smul, smul_eq_mul, mul_smul,
            dotProduct_sub, dotProduct_smul, RingHom.id_apply]
          ring
        · simp }

/-- The inverse `(k_t, k) ↦ ((k_t - n·k)/(1 - n·v), k)` of `shearMap n v`. -/
private noncomputable def shearInv (n v : Space) : FourVector →L[ℝ] FourVector :=
  LinearMap.toContinuousLinearMap
    { toFun := fun k => Fin.cons ((k 0 - n ⬝ᵥ spatial k) / (1 - n ⬝ᵥ v)) (spatial k)
      map_add' := fun a b => by
        funext μ
        refine Fin.cases ?_ (fun i => ?_) μ
        · simp only [Pi.add_apply, Fin.cons_zero, map_add, dotProduct_add]
          ring
        · simp
      map_smul' := fun c a => by
        funext μ
        refine Fin.cases ?_ (fun i => ?_) μ
        · simp only [Pi.smul_apply, Fin.cons_zero, map_smul, smul_eq_mul, dotProduct_smul,
            RingHom.id_apply]
          ring
        · simp }

private noncomputable def shear (n v : Space) (h : 1 - n ⬝ᵥ v ≠ 0) :
    FourVector ≃L[ℝ] FourVector :=
  ContinuousLinearEquiv.ofContinuousLinearMap (shearMap n v) (shearInv n v)
    (ContinuousLinearMap.ext fun a => by
      funext μ
      refine Fin.cases ?_ (fun i => ?_) μ
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, shearMap,
          shearInv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.cons_zero, spatial_cons, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        field_simp
        ring
      · simp [shearMap, shearInv])
    (ContinuousLinearMap.ext fun a => by
      funext μ
      refine Fin.cases ?_ (fun i => ?_) μ
      · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, shearMap,
          shearInv, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          Fin.cons_zero, spatial_cons, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        rw [div_eq_iff h]
        ring
      · simp [shearMap, shearInv])

private theorem SlowerThanLight.hasStrictFDerivAt_retarded (h : SlowerThanLight r β) {n : ℕ∞ω}
    (hr : ContDiff ℝ n r) (hn : n ≠ 0) (hx : spatial x ≠ r (x 0)) :
    ∃ e : FourVector ≃L[ℝ] FourVector,
      (e.symm : FourVector →L[ℝ] FourVector)
          = shearInv (retardedDirection r x) (deriv r (retardedTime r x)) ∧
      ∃ g : FourVector → FourVector,
        (∀ᶠ y in 𝓝 x, g y = Fin.cons (retardedTime r y) (spatial y)) ∧
        ContDiffAt ℝ n g x ∧ HasFDerivAt g (e.symm : FourVector →L[ℝ] FourVector) x := by
  set s := retardedTime r x with hs
  set Φ : FourVector → FourVector := fun y =>
    Fin.cons (arrivalTime r (spatial y) (y 0)) (spatial y) with hΦ
  set a : FourVector := Fin.cons s (spatial x) with ha
  have ha0 : a 0 = s := by simp only [ha, Fin.cons_zero]
  have has : spatial a = spatial x := spatial_cons _ _
  have hΦa : Φ a = x := by
    have h1 : arrivalTime r (spatial x) s = x 0 := by
      have := h.retardedTime_spec x
      unfold arrivalTime
      linarith
    simp only [hΦ, ha0, has, h1]
    exact Fin.cons_self_tail x
  have hR : spatial x - r s ≠ 0 := h.retardedSeparation_ne_zero hx
  have hrn : ContDiff ℝ n fun y : FourVector => r (y 0) := hr.comp (contDiff_pi.1 contDiff_id 0)
  have hΦc : ContDiffAt ℝ n Φ a := by
    refine contDiffAt_pi.2 fun μ => ?_
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp only [hΦ, Fin.cons_zero, arrivalTime]
      refine (contDiff_pi.1 contDiff_id 0).contDiffAt.add ?_
      have h1 : spatial a - r (a 0) ≠ 0 := by rwa [ha0, has]
      have h2 := (contDiffAt_radius (n := n) h1).comp a
        (f := fun y : FourVector => spatial y - r (y 0)) (spatial.contDiff.sub hrn).contDiffAt
      exact h2
    · simp only [hΦ, Fin.cons_succ, spatial_apply]
      exact (contDiff_pi.1 contDiff_id i.succ).contDiffAt
  have hv : 1 - retardedDirection r x ⬝ᵥ deriv r s ≠ 0 := (h.dopplerFactor_pos hx).ne'
  set e := shear (retardedDirection r x) (deriv r s) hv with he
  have hΦd : HasFDerivAt Φ (e : FourVector →L[ℝ] FourVector) a := by
    refine hasFDerivAt_pi'' fun μ => ?_
    have h0 : HasFDerivAt (fun y : FourVector => y 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) a :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt
    refine Fin.cases ?_ (fun i => ?_) μ
    · simp only [hΦ, Fin.cons_zero, arrivalTime]
      have h1 : HasFDerivAt (fun y : FourVector => r (y 0))
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).smulRight
            (deriv r s)) a := by
        have := (h.differentiable s).hasDerivAt.hasFDerivAt
        rw [← ha0] at this ⊢
        refine (this.comp a h0).congr_fderiv ?_
        refine ContinuousLinearMap.ext fun w => ?_
        simp
      have h2 := spatial.hasFDerivAt.sub h1
      have h3 : spatial a - r (a 0) = spatial x - r s := by rw [ha0, has]
      have h4 := h0.add ((hasFDerivAt_radius (x := spatial a - r (a 0)) (by rwa [h3])).comp a h2)
      refine h4.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      have h5 : (e : FourVector →L[ℝ] FourVector) w 0
          = w 0 + retardedDirection r x ⬝ᵥ (spatial w - w 0 • deriv r s) := by
        simp [he, shear, shearMap]
      simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, h3, h5]
      rw [retardedDirection, smul_dotProduct]
      simp only [retardedSeparation, ← hs, _root_.smul_apply, _root_.sum_apply,
        _root_.sub_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.smulRight_apply,
        dotProduct]
      rfl
    · have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).hasFDerivAt
        (x := a)
      simp only [hΦ, Fin.cons_succ, spatial_apply]
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      rfl
  have hstrict := hΦc.hasStrictFDerivAt hΦd hn
  have hleft : ∀ᶠ y in 𝓝 a, Fin.cons (retardedTime r (Φ y)) (spatial (Φ y)) = y := by
    refine Eventually.of_forall fun y => ?_
    have h1 : spatial (Φ y) = spatial y := spatial_cons _ _
    have h2 : retardedTime r (Φ y) = y 0 := by
      refine h.retardedTime_eq ?_
      have h3 : Φ y 0 = arrivalTime r (spatial y) (y 0) := by simp only [hΦ, Fin.cons_zero]
      rw [h1, h3, arrivalTime]
      ring
    rw [h1, h2]
    exact Fin.cons_self_tail y
  have hu := hstrict.localInverse_unique
    (g := fun y => Fin.cons (retardedTime r y) (spatial y)) hleft
  rw [hΦa] at hu
  refine ⟨e, rfl, hstrict.localInverse Φ e a, hu.mono fun y hy => hy.symm, ?_, ?_⟩
  · have := hΦc.to_localInverse hΦd hn
    rwa [hΦa] at this
  · have := hstrict.to_localInverse.hasFDerivAt
    rwa [hΦa] at this

/-- **The retarded time is as smooth as the path** away from the path. -/
theorem SlowerThanLight.contDiffAt_retardedTime (h : SlowerThanLight r β) {n : ℕ∞ω}
    (hr : ContDiff ℝ n r) (hn : n ≠ 0) (hx : spatial x ≠ r (x 0)) :
    ContDiffAt ℝ n (retardedTime r) x := by
  obtain ⟨e, -, g, hg, hgc, -⟩ := h.hasStrictFDerivAt_retarded hr hn hx
  refine (contDiffAt_pi.1 hgc 0).congr_of_eventuallyEq (hg.mono fun y hy => ?_)
  simp only [hy, Fin.cons_zero]

theorem SlowerThanLight.differentiableAt_retardedTime (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) : DifferentiableAt ℝ (retardedTime r) x :=
  (h.contDiffAt_retardedTime h.contDiff two_ne_zero hx).differentiableAt two_ne_zero

theorem SlowerThanLight.partialDeriv_retardedTime (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) (μ : Fin 4) :
    partialDeriv μ (retardedTime r) x
      = ((Pi.single μ 1 : FourVector) 0 - retardedDirection r x ⬝ᵥ spatial (Pi.single μ 1))
        / dopplerFactor r x := by
  obtain ⟨e, he, g, hg, -, hgd⟩ := h.hasStrictFDerivAt_retarded h.contDiff two_ne_zero hx
  have h1 : HasFDerivAt (retardedTime r)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).comp
        (e.symm : FourVector →L[ℝ] FourVector)) x := by
    refine ((hasFDerivAt_pi'.1 hgd) 0).congr_of_eventuallyEq (hg.mono fun y hy => ?_)
    simp only [hy, Fin.cons_zero]
  rw [partialDeriv, h1.fderiv, he]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, shearInv,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_zero,
    dopplerFactor]

/-- `∂s/∂t = 1/κ`. -/
theorem SlowerThanLight.partialDeriv_zero_retardedTime (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) :
    partialDeriv 0 (retardedTime r) x = (dopplerFactor r x)⁻¹ := by
  have h1 : spatial (Pi.single (0 : Fin 4) (1 : ℝ)) = 0 := by
    funext i
    simp [Fin.succ_ne_zero]
  rw [h.partialDeriv_retardedTime hx, h1, dotProduct_zero, Pi.single_eq_same, sub_zero, one_div]

/-- `∇s = -n/κ`. -/
theorem SlowerThanLight.partialDeriv_succ_retardedTime (h : SlowerThanLight r β)
    (hx : spatial x ≠ r (x 0)) (i : Fin 3) :
    partialDeriv i.succ (retardedTime r) x = -(retardedDirection r x i / dopplerFactor r x) := by
  have h1 : spatial (Pi.single i.succ (1 : ℝ)) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply, Fin.succ_inj]
  have h2 : (Pi.single i.succ 1 : FourVector) 0 = 0 := by
    simp [(Fin.succ_ne_zero i).symm]
  rw [h.partialDeriv_retardedTime hx, h1, h2, dotProduct_single, mul_one, zero_sub, neg_div]

/-! ### Paths that are slower than light only pointwise -/

/-- For `|r'| < 1` alone there is still at most one retarded time. -/
theorem retardedTime_unique_of_radius_deriv_lt_one (hr : Differentiable ℝ r)
    (hv : ∀ t, radius (deriv r t) < 1) {a b : ℝ}
    (ha : x 0 - a = radius (spatial x - r a)) (hb : x 0 - b = radius (spatial x - r b)) :
    a = b := by
  have key : ∀ a b : ℝ, a < b → radius (r b - r a) < b - a := by
    intro a b hab
    set w := r b - r a with hw
    rcases eq_or_ne w 0 with h0 | h0
    · rw [h0, radius_zero]
      linarith
    set e := (radius w)⁻¹ • w with he
    have hew : e ⬝ᵥ w = radius w := by
      have := (radius_pos h0).ne'
      rw [he, smul_dotProduct, smul_eq_mul, ← radiusSq_eq_dotProduct, ← radius_sq]
      field_simp
    have he1 : radius e = 1 := by
      rw [he, radius_smul, abs_of_pos (inv_pos.2 (radius_pos h0)),
        inv_mul_cancel₀ (radius_pos h0).ne']
    have hd : ∀ t, HasDerivAt (fun t => e ⬝ᵥ r t - t) (e ⬝ᵥ deriv r t - 1) t := fun t => by
      have h1 := (hasDerivAt_const t e).dotProduct_fin (hr t).hasDerivAt
      rw [zero_dotProduct, zero_add] at h1
      exact h1.sub (hasDerivAt_id' t)
    have hanti : StrictAnti fun t => e ⬝ᵥ r t - t := by
      refine strictAnti_of_hasDerivAt_neg hd fun t => ?_
      have h1 := dotProduct_le_radius_mul e (deriv r t)
      rw [he1, one_mul] at h1
      linarith [hv t]
    have := hanti hab
    simp only at this
    rw [← hew, hw, dotProduct_sub]
    linarith
  have main : ∀ a b : ℝ, x 0 - a = radius (spatial x - r a) →
      x 0 - b = radius (spatial x - r b) → ¬a < b := by
    intro a b ha hb hab
    have h1 := key a b hab
    have h2 := radius_add_le (spatial x - r b) (r b - r a)
    rw [sub_add_sub_cancel] at h2
    linarith
  exact le_antisymm (not_lt.1 (main b a hb ha)) (not_lt.1 (main a b ha hb))

/-- The charge with constant proper acceleration, `r(t) = (√(1 + t²), 0, 0)`. -/
noncomputable def hyperbolicPath : ℝ → Space :=
  fun t => ![√(1 + t ^ 2), 0, 0]

theorem differentiable_hyperbolicPath : Differentiable ℝ hyperbolicPath := by
  refine differentiable_pi.2 fun i => ?_
  fin_cases i
  · simp only [hyperbolicPath, Fin.zero_eta, Matrix.cons_val_zero]
    exact Differentiable.sqrt (by fun_prop) fun t => by positivity
  · simp [hyperbolicPath]
  · simp [hyperbolicPath]

/-- It is slower than light at every time. -/
theorem radius_deriv_hyperbolicPath_lt_one (t : ℝ) : radius (deriv hyperbolicPath t) < 1 := by
  have hpos : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h0 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) (t / √(1 + t ^ 2)) t := by
    have h := ((hasDerivAt_pow 2 t).const_add 1).sqrt hpos.ne'
    refine h.congr_deriv ?_
    have := (Real.sqrt_pos.2 hpos).ne'
    push_cast
    field_simp
  have hd : HasDerivAt hyperbolicPath ![t / √(1 + t ^ 2), 0, 0] t := by
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · exact h0
    · exact hasDerivAt_const t (0 : ℝ)
    · exact hasDerivAt_const t (0 : ℝ)
  have hsq : radiusSq (deriv hyperbolicPath t) = t ^ 2 / (1 + t ^ 2) := by
    rw [hd.deriv, radiusSq, Fin.sum_univ_three]
    simp [div_pow, Real.sq_sqrt hpos.le]
  rw [radius, Real.sqrt_lt' one_pos, hsq, one_pow, div_lt_one hpos]
  linarith

/-- The charge with constant proper acceleration is never seen at events with `t + x₁ ≤ 0`. -/
theorem not_exists_retardedTime_hyperbolicPath (hx : x 0 + spatial x 0 ≤ 0) :
    ¬∃ s, x 0 - s = radius (spatial x - hyperbolicPath s) := by
  rintro ⟨s, hs⟩
  have h1 := (le_abs_self _).trans
    ((abs_sub_comm _ _).trans_le (abs_apply_le_radius (spatial x - hyperbolicPath s) 0))
  rw [← hs] at h1
  have h2 : hyperbolicPath s 0 = √(1 + s ^ 2) := by simp [hyperbolicPath]
  rw [h2] at h1
  have h3 : |s| < √(1 + s ^ 2) := by
    rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
    linarith
  have h4 := neg_abs_le s
  linarith

end PhysicsMath.Electromagnetism.MovingCharge
