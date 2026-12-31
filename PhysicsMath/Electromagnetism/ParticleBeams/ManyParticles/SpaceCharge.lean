module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.LinearAlgebra.CrossProduct
public import PhysicsMath.Electromagnetism.Electrostatics.Static

/-!
# The space charge of a round beam

A round beam with the constant charge density `ρ` that moves along its axis with the speed `v`
carries inside the electric field `E = ρ r/2` and the magnetic field `B = ρvr/2` around the axis
(Gauss's and Ampère's laws). A charge that moves with the beam feels the force
`qρ(1 - v²) r/2`: electric push and magnetic pull cancel like `1/γ²`.

## Physical assumptions
- Static fields of stationary currents, `∇·E = ρ`, `∇ × B = j`, `∇ × E = 0`, `∇·B = 0`
  (`Electrostatics/Static.lean` derives them from Maxwell's equations).
- Inputs that describe the system: an infinitely long round beam with constant density, fields with
  the symmetry of the beam and regular on the axis.

Heaviside–Lorentz units with `c = 1`.

## Main definitions
- `radialField e`, `azimuthalField b`

## Main results
- `eq_of_divergence_radialField`, `eq_of_curl_azimuthalField`: Gauss's and Ampère's laws fix
  the fields
- `spaceCharge_force`: the force, proportional to `1 - v² = 1/γ²`

## Not covered
The field outside the beam, the tune shift.

## References
- F. J. Sacherer, *RMS Envelope Equations with Space Charge*, IEEE Trans. Nucl. Sci. **18**, 1105
  (1971), doi 10.1109/TNS.1971.4326293
-/

@[expose] public section

open Matrix Set

namespace PhysicsMath.Electromagnetism.ParticleBeams

open PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics

variable {e b : ℝ → ℝ} {ρ v q : ℝ}

/-- The field `e(x² + y²) (x, y, 0)`, away from the axis of the beam. -/
def radialField (e : ℝ → ℝ) (y : Space) : Space := e (y 0 ^ 2 + y 1 ^ 2) • ![y 0, y 1, 0]

/-- The field `b(x² + y²) (-y, x, 0)`, around the axis of the beam. -/
def azimuthalField (b : ℝ → ℝ) (y : Space) : Space := b (y 0 ^ 2 + y 1 ^ 2) • ![-y 1, y 0, 0]

private theorem partialDeriv_profile_mul (he : Differentiable ℝ e) (y : Space) (j : Fin 2)
    (i : Fin 3) :
    partialDeriv i (fun z => e (z 0 ^ 2 + z 1 ^ 2) * z (Fin.castSucc j)) y
      = e (y 0 ^ 2 + y 1 ^ 2) * (if i = Fin.castSucc j then 1 else 0)
        + y (Fin.castSucc j) * (deriv e (y 0 ^ 2 + y 1 ^ 2)
          * (2 * y 0 * (if i = 0 then 1 else 0) + 2 * y 1 * (if i = 1 then 1 else 0))) := by
  have hp : ∀ k : Fin 3, HasFDerivAt (fun z : Space => z k)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k) y := fun k =>
    hasFDerivAt_apply k y
  have hs := ((hp 0).pow 2).add ((hp 1).pow 2)
  have h := ((he (y 0 ^ 2 + y 1 ^ 2)).hasDerivAt.comp_hasFDerivAt y hs).mul (hp (Fin.castSucc j))
  rw [partialDeriv]
  refine (congrArg (· (Pi.single i 1)) h.fderiv).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Pi.single_apply, Function.comp_apply, Pi.add_apply, nsmul_eq_mul,
    Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, eq_comm]

/-- The divergence of a radial field. -/
theorem divergence_radialField (he : Differentiable ℝ e) (y : Space) :
    divergence (radialField e) y = 2 * e (y 0 ^ 2 + y 1 ^ 2)
      + 2 * (y 0 ^ 2 + y 1 ^ 2) * deriv e (y 0 ^ 2 + y 1 ^ 2) := by
  have h0 : (fun z : Space => radialField e z 0)
      = fun z => e (z 0 ^ 2 + z 1 ^ 2) * z (Fin.castSucc 0) := by
    funext z
    simp [radialField]
  have h1 : (fun z : Space => radialField e z 1)
      = fun z => e (z 0 ^ 2 + z 1 ^ 2) * z (Fin.castSucc 1) := by
    funext z
    simp [radialField]
  have h2 : (fun z : Space => radialField e z 2) = fun _ => 0 := by
    funext z
    simp [radialField]
  rw [divergence, Fin.sum_univ_three, h0, h1, h2, partialDeriv_profile_mul he,
    partialDeriv_profile_mul he, partialDeriv_const]
  simp
  ring

/-- The curl of an azimuthal field has only the component along the axis. -/
theorem curl_azimuthalField (hb : Differentiable ℝ b) (y : Space) :
    curl (azimuthalField b) y = ![0, 0, 2 * b (y 0 ^ 2 + y 1 ^ 2)
      + 2 * (y 0 ^ 2 + y 1 ^ 2) * deriv b (y 0 ^ 2 + y 1 ^ 2)] := by
  have hn : Differentiable ℝ fun s => -b s := hb.neg
  have h0 : (fun z : Space => azimuthalField b z 0)
      = fun z => -b (z 0 ^ 2 + z 1 ^ 2) * z (Fin.castSucc 1) := by
    funext z
    simp [azimuthalField]
  have h1 : (fun z : Space => azimuthalField b z 1)
      = fun z => b (z 0 ^ 2 + z 1 ^ 2) * z (Fin.castSucc 0) := by
    funext z
    simp [azimuthalField]
  have h2 : (fun z : Space => azimuthalField b z 2) = fun _ => 0 := by
    funext z
    simp [azimuthalField]
  have hd : deriv (fun s => -b s) (y 0 ^ 2 + y 1 ^ 2) = -deriv b (y 0 ^ 2 + y 1 ^ 2) :=
    deriv.fun_neg
  rw [curl, h0, h1, h2, partialDeriv_profile_mul hn, partialDeriv_profile_mul hn,
    partialDeriv_profile_mul hb, partialDeriv_profile_mul hb, hd]
  simp
  ring

/-- A regular profile with `2f + 2s f' = c` for all `s ≥ 0` is constant, `c/2`. -/
private theorem profile_eq {f : ℝ → ℝ} (hf : Differentiable ℝ f) {c : ℝ}
    (h : ∀ s, 0 ≤ s → 2 * f s + 2 * s * deriv f s = c) {s : ℝ} (hs : 0 ≤ s) : f s = c / 2 := by
  rcases hs.eq_or_lt with rfl | hs'
  · linarith [h 0 le_rfl]
  have hd : ∀ t, HasDerivAt (fun t => t * (2 * f t - c)) (2 * f t + 2 * t * deriv f t - c) t :=
    fun t => by
      refine ((hasDerivAt_id' t).mul (((hf t).hasDerivAt.const_mul 2).sub_const c)).congr_deriv ?_
      ring
  have e := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun t => t * (2 * f t - c))
    (fun t _ => (hd t).differentiableAt.differentiableWithinAt) (fun t ht => by
      rw [fderivWithin_eq_fderiv (uniqueDiffOn_Ici 0 t ht) (hd t).differentiableAt]
      have h0 := (hd t).congr_deriv (sub_eq_zero.2 (h t ht))
      rw [h0.hasFDerivAt.fderiv]
      simp) (self_mem_Ici) hs
  rw [zero_mul, eq_comm, mul_eq_zero] at e
  have := e.resolve_left hs'.ne'
  linarith

/-- **Gauss's law** for the round beam: a regular radial field with `∇·E = ρ` is `(ρ/2)(x, y)`. -/
theorem eq_of_divergence_radialField (he : Differentiable ℝ e)
    (h : ∀ y, divergence (radialField e) y = ρ) (y : Space) :
    radialField e y = (ρ / 2) • ![y 0, y 1, 0] := by
  rw [radialField, profile_eq he (c := ρ) (fun s hs => ?_) (by positivity)]
  have h1 := h ![√s, 0, 0]
  rw [divergence_radialField he] at h1
  simpa [Real.sq_sqrt hs] using h1

/-- **Ampère's law** for the round beam: a regular azimuthal field with `∇ × B = (0, 0, j)` is
`(j/2)(-y, x)`; for the current density `j = ρv`. -/
theorem eq_of_curl_azimuthalField {j : ℝ} (hb : Differentiable ℝ b)
    (h : ∀ y, curl (azimuthalField b) y = ![0, 0, j]) (y : Space) :
    azimuthalField b y = (j / 2) • ![-y 1, y 0, 0] := by
  rw [azimuthalField, profile_eq hb (c := j) (fun s hs => ?_) (by positivity)]
  have h1 := congrFun (h ![√s, 0, 0]) 2
  rw [curl_azimuthalField hb] at h1
  simpa [Real.sq_sqrt hs] using h1

/-- The fields exist: the constant profile solves both laws. -/
theorem divergence_curl_uniform_beam (ρ v : ℝ) (y : Space) :
    divergence (radialField fun _ => ρ / 2) y = ρ ∧
      curl (azimuthalField fun _ => ρ * v / 2) y = ![0, 0, ρ * v] := by
  rw [divergence_radialField (differentiable_const _),
    curl_azimuthalField (differentiable_const _)]
  simp only [deriv_const, mul_zero, add_zero]
  constructor
  · ring
  · rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)]

/-- **The force on a charge of the beam** is `qρ(1 - v²)/2` times the distance from the axis:
the fields fixed by Gauss's and Ampère's laws give an electric push and a magnetic pull. -/
theorem spaceCharge_force (he : Differentiable ℝ e) (hb : Differentiable ℝ b)
    (hE : ∀ y, divergence (radialField e) y = ρ)
    (hB : ∀ y, curl (azimuthalField b) y = ![0, 0, ρ * v]) (q : ℝ) (y : Space) :
    q • (radialField e y + ![0, 0, v] ⨯₃ azimuthalField b y)
      = (q * ρ / 2 * (1 - v ^ 2)) • ![y 0, y 1, 0] := by
  rw [eq_of_divergence_radialField he hE, eq_of_curl_azimuthalField hb hB]
  funext i
  fin_cases i <;> simp [cross_apply] <;> ring

end PhysicsMath.Electromagnetism.ParticleBeams
