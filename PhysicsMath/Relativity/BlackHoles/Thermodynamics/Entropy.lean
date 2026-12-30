module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.Relativity.BlackHoles.Thermodynamics.Mechanics
public import PhysicsMath.Relativity.BlackHoles.Thermodynamics.Temperature
public import PhysicsMath.Thermodynamics.StateFunctions.Postulates

/-!
# The entropy of a black hole and its heat capacity

With the Hawking temperature `T = ħ c k/(2π)` the first law of black hole mechanics
`d(M c²) = (k/κ) dA + Φ dQ` reads `d(M c²) = T dS + Φ dQ` with `S = 2π A/(ħ c κ)`, and no other
function of the area does this, up to a constant. With `κ = 8π G/c⁴` this is the
Bekenstein–Hawking entropy `S = A c³/(4 G ħ)` (`k_B = 1`). The black hole with the states `(A, Q)`
is then a thermodynamic system in the sense of `IsFundamentalRelation`, with `(-Φ, Q)` in the place
of `(p, V)`.

A black hole has `A ≥ κ Q²/(8π)`, that is, `r_+ ≥ r_-`. The formulas make sense for all `A > 0`,
but below this area `r = √(A/4π)` is the inner horizon, and the temperature is negative.

The heat capacity of the Schwarzschild black hole is negative: its temperature falls when its mass
grows. At fixed charge the temperature rises with the mass near the extremal black hole and falls
far from it; it changes at `r_q² = (3/4)(r_s/2)²` (Davies). Here `r_s = κ M c²/(4π)` is
proportional to the mass.

## Physical assumptions
- The metric is the solution of the Einstein–Maxwell equations of `Charged/ReissnerNordstrom.lean`.
- The temperature of a black hole is the Hawking temperature, `hawkingTemperature`.

## Main definitions
- `blackHoleEntropy`, `blackHoleTemperature`

## Main results
- `isFundamentalRelation_blackHole`
- `blackHoleTemperature_pos_iff`
- `entropy_eq_of_first_law`
- `blackHoleEntropy_gravitationalConstant`: `S = A c³/(4 G ħ)`
- `strictAntiOn_hawkingTemperature_schwarzschild`
- `hasDerivAt_hawkingTemperature_charged`: the sign of the heat capacity at fixed charge

## Not covered
That the entropy counts states, and the generalized second law.

## References
- J. D. Bekenstein, *Black Holes and Entropy*, Phys. Rev. D 7, 2333 (1973)
- S. W. Hawking, *Particle creation by black holes*, Commun. Math. Phys. 43, 199 (1975)
- P. C. W. Davies, *The thermodynamic theory of black holes*, Proc. R. Soc. Lond. A 353, 499 (1977)
-/

@[expose] public section

open scoped Topology ContDiff
open Filter Set PhysicsMath.Thermodynamics.StateFunctions

namespace PhysicsMath.Relativity.BlackHoles

/-- The **Bekenstein–Hawking entropy** `S = 2π A/(ħ c κ)` of a horizon with the area `A`, with
`k_B = 1`. -/
noncomputable def blackHoleEntropy (ħ c κ A : ℝ) : ℝ := 2 * Real.pi * A / (ħ * c * κ)

/-- With `κ = 8π G/c⁴` the entropy is `S = A c³/(4 G ħ)`. -/
theorem blackHoleEntropy_gravitationalConstant (ħ c G A : ℝ) :
    blackHoleEntropy ħ c (8 * Real.pi * G / c ^ 4) A = A * c ^ 3 / (4 * G * ħ) := by
  have := Real.pi_ne_zero
  rcases eq_or_ne c 0 with rfl | hc
  · simp [blackHoleEntropy]
  rw [blackHoleEntropy]
  field_simp
  ring

/-- The Hawking temperature of the black hole with the horizon area `A` and the charge `Q`: the
horizon radius is `r_+ = √(A/4π)` and `r_- = κ Q²/(32 π² r_+)`. -/
noncomputable def blackHoleTemperature (ħ c κ A Q : ℝ) : ℝ :=
  hawkingTemperature ħ c (surfaceGravity √(A / (4 * Real.pi))
    (κ * Q ^ 2 / (32 * Real.pi ^ 2 * √(A / (4 * Real.pi)))))

private theorem state_facts (κ Q : ℝ) {A : ℝ} (hA : 0 < A) :
    0 < √(A / (4 * Real.pi)) ∧ horizonArea √(A / (4 * Real.pi)) = A
      ∧ √(A / (4 * Real.pi)) * (κ * Q ^ 2 / (32 * Real.pi ^ 2 * √(A / (4 * Real.pi))))
        = κ * Q ^ 2 / (32 * Real.pi ^ 2) := by
  have hπ := Real.pi_pos
  have h0 : 0 < A / (4 * Real.pi) := div_pos hA (by positivity)
  have hs := Real.sqrt_pos.2 h0
  refine ⟨hs, ?_, ?_⟩
  · rw [horizonArea, Real.sq_sqrt h0.le]
    field_simp
  · field_simp

/-- **The first law of black hole thermodynamics**, `d(M c²) = T dS + Φ dQ`: the black hole is a
thermodynamic system with the states `(A, Q)`, the temperature `T`, the entropy `S`, the energy
`M c²`, and `-Φ`, `Q` in the place of the pressure and the volume.

The set `A > 0` of states also contains pairs with `A < κ Q²/(8π)`, where `r_+ < r_-`: these belong
to inner horizons, and there the temperature is negative. A black hole has `A ≥ κ Q²/(8π)`
(`blackHoleTemperature_pos_iff`). -/
theorem isFundamentalRelation_blackHole {ħ c κ : ℝ} (hħ : ħ ≠ 0) (hc : c ≠ 0) (hκ : κ ≠ 0) :
    IsFundamentalRelation (Ioi 0 ×ˢ univ) (fun x => blackHoleTemperature ħ c κ x.1 x.2)
      (fun x => -horizonPotential √(x.1 / (4 * Real.pi)) x.2) Prod.snd
      (fun x => blackHoleEntropy ħ c κ x.1) (fun x => blackHoleEnergy κ x.1 x.2) := by
  have hπ := Real.pi_ne_zero
  have hr : ContDiffOn ℝ 1 (fun x : ℝ × ℝ => √(x.1 / (4 * Real.pi))) (Ioi 0 ×ˢ univ) :=
    (contDiffOn_fst.div_const _).sqrt fun x hx =>
      (div_pos hx.1 (mul_pos four_pos Real.pi_pos)).ne'
  have hr0 : ∀ x ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), √(x.1 / (4 * Real.pi)) ≠ 0 := fun x hx =>
    (state_facts κ x.2 hx.1).1.ne'
  refine ⟨isOpen_Ioi.prod isOpen_univ, ?_, ?_, contDiffOn_snd, ?_, fun x hx => ?_⟩
  · unfold blackHoleTemperature hawkingTemperature surfaceGravity
    refine (contDiffOn_const.mul ((hr.sub ((contDiffOn_const.mul (contDiffOn_snd.pow 2)).div
      (contDiffOn_const.mul hr) fun x hx => ?_)).div (contDiffOn_const.mul (hr.pow 2))
        fun x hx => ?_)).div_const _
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hπ)) (hr0 x hx)
    · exact mul_ne_zero two_ne_zero (pow_ne_zero 2 (hr0 x hx))
  · unfold horizonPotential
    exact (contDiffOn_snd.div (contDiffOn_const.mul hr) fun x hx =>
      mul_ne_zero (mul_ne_zero four_ne_zero hπ) (hr0 x hx)).neg
  · unfold blackHoleEntropy
    exact (contDiffOn_const.mul contDiffOn_fst).div_const _
  · obtain ⟨hrp, hA, hprod⟩ := state_facts κ x.2 hx.1
    have h := hasFDerivAt_blackHoleEnergy (Q := x.2) hκ hrp hprod
    rw [hA] at h
    have hS : HasFDerivAt (fun x : ℝ × ℝ => blackHoleEntropy ħ c κ x.1)
        ((2 * Real.pi / (ħ * c * κ)) • ContinuousLinearMap.fst ℝ ℝ ℝ) x := by
      have e : (fun x : ℝ × ℝ => blackHoleEntropy ħ c κ x.1)
          = fun x => 2 * Real.pi / (ħ * c * κ) * x.1 := by
        funext x
        rw [blackHoleEntropy]
        ring
      rw [e]
      exact (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).const_mul _
    refine h.congr_fderiv ?_
    rw [hS.fderiv, fderiv_snd]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      blackHoleTemperature, hawkingTemperature]
    field_simp
    ring

/-- **The temperature is positive exactly for `A > κ Q²/(8π)`**, that is, if `√(A/4π)` is the outer
horizon of a black hole that is not extremal. -/
theorem blackHoleTemperature_pos_iff {ħ c κ A Q : ℝ} (hħ : 0 < ħ) (hc : 0 < c) (hκ : 0 < κ)
    (hA : 0 < A) : 0 < blackHoleTemperature ħ c κ A Q ↔ κ * Q ^ 2 / (8 * Real.pi) < A := by
  have hπ := Real.pi_pos
  obtain ⟨hr, harea, hprod⟩ := state_facts κ Q hA
  rw [blackHoleTemperature]
  set r := √(A / (4 * Real.pi)) with hrdef
  rw [hawkingTemperature, surfaceGravity, div_pos_iff_of_pos_right Real.two_pi_pos,
    mul_pos_iff_of_pos_left (mul_pos hħ hc),
    div_pos_iff_of_pos_right (mul_pos two_pos (pow_pos hr 2)), sub_pos, ← harea, horizonArea]
  have e : κ * Q ^ 2 / (32 * Real.pi ^ 2 * r) = κ * Q ^ 2 / (32 * Real.pi ^ 2) / r := by
    rw [div_div]
  have e' : κ * Q ^ 2 / (8 * Real.pi) = 4 * Real.pi * (κ * Q ^ 2 / (32 * Real.pi ^ 2)) := by
    field_simp
    ring
  rw [e, e', div_lt_iff₀ hr, ← sq, mul_lt_mul_iff_right₀ (by positivity)]

/-- **The entropy follows from the first law and the temperature.** Let `S` be a function of the
horizon area on an interval of areas of black holes with the charge `Q` that are not extremal, with
`T dS = d(M c²)` at fixed charge. Then `S = 2π A/(ħ c κ)` up to a constant. -/
theorem entropy_eq_of_first_law {ħ c κ Q : ℝ} (hħ : ħ ≠ 0) (hc : c ≠ 0) (hκ : κ ≠ 0)
    {I : Set ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) (hpos : ∀ A ∈ I, 0 < A)
    (hT : ∀ A ∈ I, blackHoleTemperature ħ c κ A Q ≠ 0) {S : ℝ → ℝ}
    (hS : ∀ A ∈ I, ∃ S' : ℝ, HasDerivAt S S' A
      ∧ blackHoleTemperature ħ c κ A Q * S' = deriv (fun B => blackHoleEnergy κ B Q) A) :
    ∃ S₀ : ℝ, ∀ A ∈ I, S A = blackHoleEntropy ħ c κ A + S₀ := by
  have hd : ∀ A ∈ I, HasDerivAt (fun A => S A - blackHoleEntropy ħ c κ A) 0 A := fun A hA => by
    obtain ⟨S', hS', hlaw⟩ := hS A hA
    obtain ⟨hrp, harea, hprod⟩ := state_facts κ Q (hpos A hA)
    have h := hasFDerivAt_blackHoleEnergy (Q := Q) hκ hrp hprod
    rw [harea] at h
    have hE : HasDerivAt (fun B => blackHoleEnergy κ B Q)
        (surfaceGravity √(A / (4 * Real.pi))
          (κ * Q ^ 2 / (32 * Real.pi ^ 2 * √(A / (4 * Real.pi)))) / κ) A := by
      refine (h.comp_hasDerivAt A ((hasDerivAt_id A).prodMk (hasDerivAt_const A Q))).congr_deriv ?_
      simp
    have hSB : HasDerivAt (blackHoleEntropy ħ c κ) (2 * Real.pi / (ħ * c * κ)) A := by
      refine (((hasDerivAt_id A).const_mul (2 * Real.pi)).div_const (ħ * c * κ)).congr_deriv ?_
      rw [mul_one]
    have hS'' : S' = 2 * Real.pi / (ħ * c * κ) := by
      refine mul_left_cancel₀ (hT A hA) ?_
      rw [hlaw, hE.deriv, blackHoleTemperature, hawkingTemperature]
      have := Real.pi_ne_zero
      field_simp
    exact (hS'.sub hSB).congr_deriv (by rw [hS'', sub_self])
  obtain ⟨S₀, h⟩ := hI.exists_is_const_of_deriv_eq_zero hI'
    (fun A hA => (hd A hA).differentiableAt.differentiableWithinAt)
    (fun A hA => (hd A hA).deriv)
  exact ⟨S₀, fun A hA => by linear_combination h A hA⟩

/-! ### The heat capacity -/

/-- **The Schwarzschild black hole has a negative heat capacity**: its temperature decreases with
its radius `r_s = 2 G M / c²`, that is, with its mass. -/
theorem strictAntiOn_hawkingTemperature_schwarzschild {ħ c : ℝ} (hħ : 0 < ħ) (hc : 0 < c) :
    StrictAntiOn (fun rs => hawkingTemperature ħ c (surfaceGravity rs 0)) (Ioi 0) := by
  intro a (ha : 0 < a) b _ hab
  have hπ := Real.pi_pos
  simp only [hawkingTemperature_schwarzschild]
  exact div_lt_div_of_pos_left (mul_pos hħ hc) (by positivity)
    (mul_lt_mul_of_pos_left hab (by positivity))

/-- **The heat capacity of the charged black hole** (Davies). At fixed charge the temperature of the
black hole that is not extremal has a derivative in `r_s` (that is, in the mass), which is positive
exactly if `r_q² > (3/4)(r_s/2)²`. -/
theorem hasDerivAt_hawkingTemperature_charged {ħ c rs rq : ℝ} (hħ : 0 < ħ) (hc : 0 < c)
    (h : 2 * |rq| < rs) :
    ∃ d : ℝ, HasDerivAt
        (fun rs => hawkingTemperature ħ c (surfaceGravity (rPlus rs rq) (rMinus rs rq))) d rs
      ∧ (0 < d ↔ 3 / 4 * (rs / 2) ^ 2 < rq ^ 2) := by
  have hrs : 0 < rs := lt_of_le_of_lt (by positivity) h
  have hD : 0 < rs ^ 2 - 4 * rq ^ 2 := by
    have h1 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
    rw [mul_pow, sq_abs] at h1
    linarith
  set s := √(rs ^ 2 - 4 * rq ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hD
  have hss : s ^ 2 = rs ^ 2 - 4 * rq ^ 2 := Real.sq_sqrt hD.le
  have hsd : HasDerivAt (fun r => √(r ^ 2 - 4 * rq ^ 2)) (rs / s) rs := by
    refine (((hasDerivAt_pow 2 rs).sub_const (4 * rq ^ 2)).sqrt hD.ne').congr_deriv ?_
    rw [← hs]
    push_cast
    field_simp
  have hfun : (fun r => hawkingTemperature ħ c (surfaceGravity (rPlus r rq) (rMinus r rq)))
      = fun r => ħ * c * (2 * √(r ^ 2 - 4 * rq ^ 2)
          / (r + √(r ^ 2 - 4 * rq ^ 2)) ^ 2) / (2 * Real.pi) := by
    funext r
    have e : ∀ a b : ℝ, ((a + b) / 2 - (a - b) / 2) / (2 * ((a + b) / 2) ^ 2)
        = 2 * b / (a + b) ^ 2 := fun a b => by
      rcases eq_or_ne (a + b) 0 with h0 | h0
      · simp [h0]
      · field_simp
        ring
    rw [hawkingTemperature, surfaceGravity, rPlus, rMinus, e]
  have hsum : rs + s ≠ 0 := (add_pos hrs hs0).ne'
  have hk : HasDerivAt (fun r => 2 * √(r ^ 2 - 4 * rq ^ 2)
      / (r + √(r ^ 2 - 4 * rq ^ 2)) ^ 2) (2 * (rs - 2 * s) / (s * (rs + s) ^ 2)) rs := by
    refine ((hsd.const_mul 2).fun_div (((hasDerivAt_id rs).fun_add hsd).fun_pow 2)
      (pow_ne_zero 2 hsum)).congr_deriv ?_
    simp only [id_eq, ← hs]
    push_cast
    field_simp
    ring
  refine ⟨ħ * c * (2 * (rs - 2 * s) / (s * (rs + s) ^ 2)) / (2 * Real.pi), ?_, ?_⟩
  · rw [hfun]
    exact (hk.const_mul (ħ * c)).div_const _
  · have hden : 0 < s * (rs + s) ^ 2 := mul_pos hs0 (pow_pos (add_pos hrs hs0) 2)
    rw [div_pos_iff_of_pos_right Real.two_pi_pos, mul_pos_iff_of_pos_left (mul_pos hħ hc),
      div_pos_iff_of_pos_right hden, mul_pos_iff_of_pos_left two_pos, sub_pos,
      ← pow_lt_pow_iff_left₀ (by positivity) hrs.le two_ne_zero, mul_pow, hss]
    constructor <;> intro h' <;> linarith

end PhysicsMath.Relativity.BlackHoles
