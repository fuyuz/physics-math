module

public import PhysicsMath.Mathematics.UniformFarField
public import PhysicsMath.CondensedMatter.Micromagnetism.Basic
public import PhysicsMath.CondensedMatter.Micromagnetism.Derrick
public import PhysicsMath.Mathematics.JacobianIntegral

/-!
# Thiele's equation for a moving texture

A magnetization `m(x, t)` on the plane obeys Gilbert's equation with the field of exchange,
interaction of Dzyaloshinskii and Moriya, a potential `V(m)` and an applied field `b(x)`. If it
moves rigidly, `m(x, t) = m₀(x - v t)`, and is uniform far away, then with the dissipation tensor
`𝒟ᵢⱼ = ∫ ∂ᵢm · ∂ⱼm` and the force `fᵢ = γ ∫ b · ∂ᵢm`

  `4πQ v₂ - α (𝒟v)₁ = f₁`,  `-4πQ v₁ - α (𝒟v)₂ = f₂`.

Exchange, the interaction, the potential and uniform fields give no force. A skyrmion (`Q ≠ 0`)
with `𝒟 = 𝒟₀ · 1` and weak damping moves mostly perpendicular to the force: the angle between the
velocity and the normal to the force has the tangent `α𝒟₀/(4πQ)`.

## Physical assumptions
Gilbert's equation and the energy of the texture are inputs that describe the model.
The force of the text books is `-(M/γ) f`.

Not covered: the existence of rigidly moving textures, which in general is only approximate, and
deformations of the texture.

## Main definitions
- `textureField A D M V b m x`, `IsTextureSolution γ α B T m`
- `dissipationTensor m i j`, `drivingForce γ b m i`

## Main results
- `thiele_equation`
- `drivingForce_const`: a uniform field gives no force
- `thiele_angle`

## References
- A. A. Thiele, *Steady-State Motion of Magnetic Domains*, Phys. Rev. Lett. **30**, 230 (1973)
-/

@[expose] public section

open Real Matrix MeasureTheory Filter Set PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The effective field `(2A Δm + 2D ∇ × m - ∇V(m))/M + b` of a texture. -/
noncomputable def textureField (A D M : ℝ) (V : (Fin 3 → ℝ) → ℝ) (b : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (m : (Fin 2 → ℝ) → Fin 3 → ℝ) (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (2 * A / M) • (partialDeriv 0 (partialDeriv 0 m) x + partialDeriv 1 (partialDeriv 1 m) x)
    + (2 * D / M) • planarCurl m x + momentField M V (m x) + b x

/-- Gilbert's equation for a field `m t x`, with an effective field `B` and a further torque `T`
that may depend on the whole texture at the time `t`. -/
def IsTextureSolution (γ α : ℝ)
    (B T : ((Fin 2 → ℝ) → Fin 3 → ℝ) → (Fin 2 → ℝ) → Fin 3 → ℝ)
    (m : ℝ → (Fin 2 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ t x, ∃ w, HasDerivAt (fun s => m s x) w t ∧ GilbertAt γ α (m t x) (B (m t) x) (T (m t) x) w

/-- The dissipation tensor `𝒟ᵢⱼ = ∫ ∂ᵢm · ∂ⱼm`. -/
noncomputable def dissipationTensor (m : (Fin 2 → ℝ) → Fin 3 → ℝ) (i j : Fin 2) : ℝ :=
  ∫ x, partialDeriv i m x ⬝ᵥ partialDeriv j m x

/-- The force `fᵢ = γ ∫ b · ∂ᵢm` of the applied field. -/
noncomputable def drivingForce (γ : ℝ) (b m : (Fin 2 → ℝ) → Fin 3 → ℝ) (i : Fin 2) : ℝ :=
  γ * ∫ x, b x ⬝ᵥ partialDeriv i m x

/-- The time derivative of a rigidly moving texture. -/
theorem hasDerivAt_rigid {m : (Fin 2 → ℝ) → Fin 3 → ℝ} {v x : Fin 2 → ℝ} {t : ℝ}
    (hm : DifferentiableAt ℝ m (x - t • v)) :
    HasDerivAt (fun s => m (x - s • v))
      (-(v 0 • partialDeriv 0 m (x - t • v) + v 1 • partialDeriv 1 m (x - t • v))) t := by
  have h1 : HasDerivAt (fun s : ℝ => x - s • v) (-v) t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_sub x
  refine (hm.hasFDerivAt.comp_hasDerivAt t h1).congr_deriv ?_
  rw [map_neg, fderiv_apply_eq_sum, Fin.sum_univ_two]

variable {m : (Fin 2 → ℝ) → Fin 3 → ℝ} {R : ℝ}

private theorem integrable_of_far {f : (Fin 2 → ℝ) → ℝ} (hc : Continuous f)
    (hf : ∀ x, R < ‖x‖ → f x = 0) : Integrable f :=
  hc.integrable_of_hasCompactSupport (hasCompactSupport_of_forall_lt_norm hf)

/-- **Exchange gives no force**: `∫ Δm · ∂ᵢm = 0`. -/
private theorem integral_laplacian_dot (hm : ContDiff ℝ 2 m)
    (hR : ∀ x, R ≤ ‖x‖ → m x = ![0, 0, 1]) (i j : Fin 2) :
    ∫ x, partialDeriv j (partialDeriv j m) x ⬝ᵥ partialDeriv i m x = 0 := by
  have hd : ∀ k : Fin 2, ContDiff ℝ 1 (partialDeriv k m) := fun k =>
    contDiff_partialDeriv (n := 1) hm
  have hzero := fun x (hx : R < ‖x‖) k => partialDeriv_eq_zero_of_forall_le_norm hR hx k
  set F : (Fin 2 → ℝ) → ℝ := fun x => partialDeriv j m x ⬝ᵥ partialDeriv i m x with hF
  set G : (Fin 2 → ℝ) → ℝ := fun x => partialDeriv j m x ⬝ᵥ partialDeriv j m x with hG
  have hFc : ContDiff ℝ 1 F := (hd j).dotProduct_three (hd i)
  have hGc : ContDiff ℝ 1 G := (hd j).dotProduct_three (hd j)
  have hFs : HasCompactSupport F := hasCompactSupport_of_forall_lt_norm (R := R) fun x hx => by
    simp [hF, hzero x hx]
  have hGs : HasCompactSupport G := hasCompactSupport_of_forall_lt_norm (R := R) fun x hx => by
    simp [hG, hzero x hx]
  have e : ∀ x, partialDeriv j (partialDeriv j m) x ⬝ᵥ partialDeriv i m x
      = partialDeriv j F x - partialDeriv i G x / 2 := fun x => by
    have h1 := (hd j).differentiable one_ne_zero x
    have h2 := (hd i).differentiable one_ne_zero x
    have h3 : partialDeriv i (partialDeriv j m) x = partialDeriv j (partialDeriv i m) x :=
      partialDeriv_comm hm i j x
    rw [hF, hG, partialDeriv_dotProduct h1 h2, partialDeriv_dotProduct h1 h1, h3,
      dotProduct_comm (partialDeriv j (partialDeriv i m) x)]
    ring
  have hFi : Integrable (partialDeriv j F) :=
    (continuous_partialDeriv hFc).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv hFs)
  have hGi : Integrable (partialDeriv i G) :=
    (continuous_partialDeriv hGc).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv hGs)
  simp only [e]
  rw [integral_sub hFi (hGi.div_const 2), integral_div, integral_partialDeriv_eq_zero hFc hFs,
    integral_partialDeriv_eq_zero hGc hGs, zero_div, sub_zero]

/-- **The interaction of Dzyaloshinskii and Moriya gives no force**: `∫ (∇ × m) · ∂ᵢm = 0`. -/
private theorem integral_curl_dot (hm : ContDiff ℝ 2 m)
    (hR : ∀ x, R ≤ ‖x‖ → m x = ![0, 0, 1]) (i : Fin 2) :
    ∫ x, planarCurl m x ⬝ᵥ partialDeriv i m x = 0 := by
  have hc : ∀ k : Fin 3, ContDiff ℝ 2 fun x => m x k := fun k => contDiff_pi.1 hm k
  set k : Fin 3 := i.castSucc with hk
  have hk2 : k ≠ 2 := by
    rw [hk]
    exact (Fin.castSucc_lt_last i).ne
  have hks : HasCompactSupport fun x => m x k :=
    hasCompactSupport_of_forall_lt_norm (R := R) fun x hx => by
    rw [hR x hx.le]
    fin_cases i <;> simp [hk]
  have e : ∀ x, planarCurl m x ⬝ᵥ partialDeriv i m x
      = partialDeriv 0 (fun y => m y k) x * partialDeriv 1 (fun y => m y 2) x
        - partialDeriv 1 (fun y => m y k) x * partialDeriv 0 (fun y => m y 2) x := fun x => by
    have h := hm.differentiable two_ne_zero x
    simp only [← partialDeriv_apply_coord h]
    simp only [planarCurl, dotProduct, Fin.sum_univ_three, cons_val]
    fin_cases i <;> simp only [hk, Fin.zero_eta, Fin.mk_one, Fin.castSucc_zero,
      Fin.castSucc_one] <;> ring
  simp only [e]
  exact integral_jacobian_eq_zero ((hc k).of_le one_le_two) hks (hc 2)

/-- **A potential gives no force**: `∫ (∂V/∂m) · ∂ᵢm = 0`. -/
private theorem integral_momentField_dot {M : ℝ} (hM : M ≠ 0) {V : (Fin 3 → ℝ) → ℝ}
    (hV : ContDiff ℝ 1 V) (hm : ContDiff ℝ 1 m) (hR : ∀ x, R ≤ ‖x‖ → m x = ![0, 0, 1])
    (i : Fin 2) : ∫ x, momentField M V (m x) ⬝ᵥ partialDeriv i m x = 0 := by
  set G : (Fin 2 → ℝ) → ℝ := fun x => V (m x) - V ![0, 0, 1] with hG
  have hGc : ContDiff ℝ 1 G := (hV.comp hm).sub contDiff_const
  have hGs : HasCompactSupport G := hasCompactSupport_of_forall_lt_norm (R := R) fun x hx => by
    simp [hG, hR x hx.le]
  have e : ∀ x, momentField M V (m x) ⬝ᵥ partialDeriv i m x = -M⁻¹ * partialDeriv i G x := by
    intro x
    have h1 : HasFDerivAt G ((fderiv ℝ V (m x)).comp (fderiv ℝ m x)) x :=
      (((hV.differentiable one_ne_zero _).hasFDerivAt).comp x
        (hm.differentiable one_ne_zero x).hasFDerivAt).sub_const _
    have h2 : partialDeriv i G x = fderiv ℝ V (m x) (partialDeriv i m x) := by
      rw [partialDeriv, h1.fderiv]
      rfl
    rw [h2, fderiv_eq_neg_momentField hM]
    field_simp
  simp only [e]
  rw [integral_const_mul, integral_partialDeriv_eq_zero hGc hGs, mul_zero]

/-- **A uniform field gives no force**: `∫ b · ∂ᵢm = 0` for a constant `b`. -/
theorem drivingForce_const (γ : ℝ) (b : Fin 3 → ℝ) (hm : ContDiff ℝ 1 m)
    (hR : ∀ x, R ≤ ‖x‖ → m x = ![0, 0, 1]) (i : Fin 2) : drivingForce γ (fun _ => b) m i = 0 := by
  have hGc : ContDiff ℝ 1 fun x => b ⬝ᵥ m x - b ⬝ᵥ ![0, 0, 1] :=
    (contDiff_const.dotProduct_three hm).sub contDiff_const
  have hGs : HasCompactSupport fun x => b ⬝ᵥ m x - b ⬝ᵥ ![0, 0, 1] :=
    hasCompactSupport_of_forall_lt_norm (R := R) fun x hx => by simp [hR x hx.le]
  have e : ∀ x, b ⬝ᵥ partialDeriv i m x
      = partialDeriv i (fun x => b ⬝ᵥ m x - b ⬝ᵥ ![0, 0, 1]) x := fun x => by
    have h := partialDeriv_dotProduct (i := i) (differentiableAt_const b (x := x))
      (hm.differentiable one_ne_zero x)
    simp only [partialDeriv, fderiv_sub_const, fderiv_fun_const, _root_.zero_apply,
      zero_dotProduct, zero_add] at h ⊢
    exact h.symm
  simp only [drivingForce, e, integral_partialDeriv_eq_zero hGc hGs, mul_zero]

/-- A product of a continuous field with one of compact support is integrable. -/
private theorem integrable_dot_of_far {f g : (Fin 2 → ℝ) → Fin 3 → ℝ} (hf : Continuous f)
    (hg : Continuous g) (h0 : ∀ x, R < ‖x‖ → g x = 0) : Integrable fun x => f x ⬝ᵥ g x := by
  refine integrable_of_far (R := R) ?_ fun x hx => by rw [h0 x hx, dotProduct_zero]
  unfold dotProduct
  fun_prop

private theorem continuous_textureField {A D M : ℝ} {V : (Fin 3 → ℝ) → ℝ}
    {b : (Fin 2 → ℝ) → Fin 3 → ℝ} (hV : ContDiff ℝ 1 V) (hb : Continuous b)
    (hm : ContDiff ℝ 2 m) : Continuous fun x => textureField A D M V b m x := by
  have hm1 : ContDiff ℝ 1 m := hm.of_le one_le_two
  have h0 := continuous_partialDeriv (i := 0) hm1
  have h1 := continuous_partialDeriv (i := 1) hm1
  have h00 := continuous_partialDeriv (i := 0) (contDiff_partialDeriv (n := 1) (i := 0) hm)
  have h11 := continuous_partialDeriv (i := 1) (contDiff_partialDeriv (n := 1) (i := 1) hm)
  have hcurl : Continuous (planarCurl m) := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp only [planarCurl, Fin.reduceFinMk, cons_val] <;> fun_prop
  have hW : Continuous fun x => momentField M V (m x) := continuous_pi fun k =>
    ((continuous_partialDeriv hV).comp hm.continuous).neg.div_const M
  unfold textureField
  fun_prop

/-- The equation of a rigidly moving texture, projected on `m × ∂ᵢm`. -/
private theorem rigid_texture_projected {γ α : ℝ} {B : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {v : Fin 2 → ℝ}
    (hm1 : ContDiff ℝ 1 m) (h1 : ∀ x, m x ⬝ᵥ m x = 1) {x : Fin 2 → ℝ} {w : Fin 3 → ℝ}
    (hw : HasDerivAt (fun s : ℝ => m (x - s • v)) w 0) (hg : GilbertAt γ α (m x) (B x) 0 w)
    (i : Fin 2) :
    -(v 0 * (partialDeriv 0 m x ⬝ᵥ (m x ⨯₃ partialDeriv i m x))
        + v 1 * (partialDeriv 1 m x ⬝ᵥ (m x ⨯₃ partialDeriv i m x)))
      = -γ * (B x ⬝ᵥ partialDeriv i m x)
        - α * (v 0 * (partialDeriv i m x ⬝ᵥ partialDeriv 0 m x)
          + v 1 * (partialDeriv i m x ⬝ᵥ partialDeriv 1 m x)) := by
  have hx0 : x - (0 : ℝ) • v = x := by rw [zero_smul, sub_zero]
  have hw' := hasDerivAt_rigid (m := m) (v := v) (x := x) (t := 0)
    (hm1.differentiable one_ne_zero _)
  rw [hx0] at hw'
  have e := hw.unique hw'
  rw [e] at hg
  have horth := fun k => dotProduct_partialDeriv_eq_zero_of_const (x := x)
    (hm1.differentiable one_ne_zero x) h1 k
  set H := B x
  set d0 := partialDeriv 0 m x
  set d1 := partialDeriv 1 m x
  set di := partialDeriv i m x
  set w' := -(v 0 • d0 + v 1 • d1) with hw'def
  have hmw : m x ⬝ᵥ w' = 0 := by
    simp [hw'def, dotProduct_add, dotProduct_smul, d0, d1, horth]
  have h2 := congrArg (fun u => u ⬝ᵥ (m x ⨯₃ di)) (show w' = _ from hg)
  simp only [add_zero, add_dotProduct, smul_dotProduct, smul_eq_mul] at h2
  have hc : ∀ u : Fin 3 → ℝ, (m x ⨯₃ u) ⬝ᵥ (m x ⨯₃ di) = u ⬝ᵥ di := fun u => by
    rw [dotProduct_comm, cross_dot_cross_of_orthogonal (h1 x) (horth i) u, dotProduct_comm]
  rw [hc H, hc w'] at h2
  rw [hw'def] at h2
  simp only [neg_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h2
  rw [h2, dotProduct_comm di d0, dotProduct_comm di d1]
  ring

/-- **Only the applied field drives**: `∫ B · ∂ᵢm = ∫ b · ∂ᵢm` for the effective field `B` of a
texture that is uniform far away. -/
private theorem integral_textureField_dot {A D M : ℝ} {V : (Fin 3 → ℝ) → ℝ}
    {b : (Fin 2 → ℝ) → Fin 3 → ℝ} (hM : M ≠ 0) (hV : ContDiff ℝ 1 V) (hb : Continuous b)
    (hm : ContDiff ℝ 2 m) (hR : ∀ x, R ≤ ‖x‖ → m x = ![0, 0, 1]) (i : Fin 2) :
    ∫ x, textureField A D M V b m x ⬝ᵥ partialDeriv i m x = ∫ x, b x ⬝ᵥ partialDeriv i m x := by
  have hm1 : ContDiff ℝ 1 m := hm.of_le one_le_two
  have hzero := fun x (hx : R < ‖x‖) k => partialDeriv_eq_zero_of_forall_le_norm hR hx k
  have hdc : ∀ k, Continuous (partialDeriv k m) := fun k => continuous_partialDeriv hm1
  have hddc : ∀ k, Continuous (partialDeriv k (partialDeriv k m)) := fun k =>
    continuous_partialDeriv (contDiff_partialDeriv (n := 1) hm)
  have hint : ∀ {f : (Fin 2 → ℝ) → Fin 3 → ℝ}, Continuous f →
      Integrable fun x => f x ⬝ᵥ partialDeriv i m x := fun hf =>
    integrable_dot_of_far hf (hdc i) fun x hx => hzero x hx i
  have hL : ∀ j, Integrable fun x =>
      partialDeriv j (partialDeriv j m) x ⬝ᵥ partialDeriv i m x := fun j =>
    hint (hddc j)
  have hC : Integrable fun x => planarCurl m x ⬝ᵥ partialDeriv i m x := by
    refine hint ?_
    have h0 := hdc 0
    have h1' := hdc 1
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp only [planarCurl, Fin.reduceFinMk, cons_val] <;> fun_prop
  have hW : Integrable fun x => momentField M V (m x) ⬝ᵥ partialDeriv i m x :=
    hint (continuous_pi fun k =>
      ((continuous_partialDeriv hV).comp hm.continuous).neg.div_const M)
  have hB : Integrable fun x => b x ⬝ᵥ partialDeriv i m x := hint hb
  have e : ∀ x, textureField A D M V b m x ⬝ᵥ partialDeriv i m x
      = 2 * A / M * (partialDeriv 0 (partialDeriv 0 m) x ⬝ᵥ partialDeriv i m x
          + partialDeriv 1 (partialDeriv 1 m) x ⬝ᵥ partialDeriv i m x)
        + 2 * D / M * (planarCurl m x ⬝ᵥ partialDeriv i m x)
        + momentField M V (m x) ⬝ᵥ partialDeriv i m x + b x ⬝ᵥ partialDeriv i m x := fun x => by
    simp only [textureField, add_dotProduct, smul_dotProduct, smul_eq_mul]
  have hL2 : Integrable fun x => 2 * A / M
      * (partialDeriv 0 (partialDeriv 0 m) x ⬝ᵥ partialDeriv i m x
        + partialDeriv 1 (partialDeriv 1 m) x ⬝ᵥ partialDeriv i m x) :=
    ((hL 0).add (hL 1)).const_mul _
  have hC2 : Integrable fun x => 2 * D / M * (planarCurl m x ⬝ᵥ partialDeriv i m x) :=
    hC.const_mul _
  have h12 : Integrable fun x => 2 * A / M
      * (partialDeriv 0 (partialDeriv 0 m) x ⬝ᵥ partialDeriv i m x
        + partialDeriv 1 (partialDeriv 1 m) x ⬝ᵥ partialDeriv i m x)
      + 2 * D / M * (planarCurl m x ⬝ᵥ partialDeriv i m x) := hL2.add hC2
  have h123 : Integrable fun x => 2 * A / M
      * (partialDeriv 0 (partialDeriv 0 m) x ⬝ᵥ partialDeriv i m x
        + partialDeriv 1 (partialDeriv 1 m) x ⬝ᵥ partialDeriv i m x)
      + 2 * D / M * (planarCurl m x ⬝ᵥ partialDeriv i m x)
      + momentField M V (m x) ⬝ᵥ partialDeriv i m x := h12.add hW
  simp only [e]
  rw [integral_add h123 hB, integral_add h12 hW, integral_add hL2 hC2, integral_const_mul,
    integral_const_mul, integral_add (hL 0) (hL 1), integral_laplacian_dot hm hR,
    integral_laplacian_dot hm hR, integral_curl_dot hm hR,
    integral_momentField_dot hM hV hm1 hR]
  ring

/-- **Thiele's equation.** For a rigidly moving texture `m₀(x - v t)` that solves Gilbert's
equation, `4πQ v₂ - α (𝒟v)₁ = f₁` and `-4πQ v₁ - α (𝒟v)₂ = f₂`. -/
theorem thiele_equation {γ α A D M : ℝ} {V : (Fin 3 → ℝ) → ℝ} {b : (Fin 2 → ℝ) → Fin 3 → ℝ}
    {v : Fin 2 → ℝ} (hM : M ≠ 0) (hV : ContDiff ℝ 1 V) (hb : Continuous b)
    (hm : ContDiff ℝ 2 m) (h1 : ∀ x, m x ⬝ᵥ m x = 1) (hR : ∀ x, R ≤ ‖x‖ → m x = ![0, 0, 1])
    (h : IsTextureSolution γ α (textureField A D M V b) 0 fun t x => m (x - t • v)) :
    4 * π * charge m * v 1
          - α * (dissipationTensor m 0 0 * v 0 + dissipationTensor m 0 1 * v 1)
        = drivingForce γ b m 0 ∧
      -(4 * π * charge m * v 0)
          - α * (dissipationTensor m 1 0 * v 0 + dissipationTensor m 1 1 * v 1)
        = drivingForce γ b m 1 := by
  have hm1 : ContDiff ℝ 1 m := hm.of_le one_le_two
  have hzero := fun x (hx : R < ‖x‖) k => partialDeriv_eq_zero_of_forall_le_norm hR hx k
  have hdc : ∀ k, Continuous (partialDeriv k m) := fun k => continuous_partialDeriv hm1
  -- the equation of motion, projected on `m × ∂ᵢm`
  have hpt : ∀ (i : Fin 2) x,
      -(v 0 * (partialDeriv 0 m x ⬝ᵥ (m x ⨯₃ partialDeriv i m x))
          + v 1 * (partialDeriv 1 m x ⬝ᵥ (m x ⨯₃ partialDeriv i m x)))
        = -γ * (textureField A D M V b m x ⬝ᵥ partialDeriv i m x)
          - α * (v 0 * (partialDeriv i m x ⬝ᵥ partialDeriv 0 m x)
            + v 1 * (partialDeriv i m x ⬝ᵥ partialDeriv 1 m x)) := by
    intro i x
    obtain ⟨w, hw, hg⟩ := h 0 x
    have hm0 : (fun y => m (y - (0 : ℝ) • v)) = m := by
      funext y
      rw [zero_smul, sub_zero]
    dsimp only at hg
    rw [hm0, zero_smul, sub_zero, Pi.zero_apply, Pi.zero_apply] at hg
    exact rigid_texture_projected hm1 h1 hw hg i
  have hrhs : ∀ i, ∫ x, (-γ * (textureField A D M V b m x ⬝ᵥ partialDeriv i m x)
        - α * (v 0 * (partialDeriv i m x ⬝ᵥ partialDeriv 0 m x)
          + v 1 * (partialDeriv i m x ⬝ᵥ partialDeriv 1 m x)))
      = -drivingForce γ b m i
        - α * (dissipationTensor m i 0 * v 0 + dissipationTensor m i 1 * v 1) := by
    intro i
    have hD : ∀ j, Integrable fun x => partialDeriv i m x ⬝ᵥ partialDeriv j m x := fun j =>
      integrable_dot_of_far (hdc i) (hdc j) fun x hx => hzero x hx j
    have hT : Integrable fun x => textureField A D M V b m x ⬝ᵥ partialDeriv i m x :=
      integrable_dot_of_far (continuous_textureField hV hb hm) (hdc i) fun x hx => hzero x hx i
    have hD2 : Integrable fun x => α * (v 0 * (partialDeriv i m x ⬝ᵥ partialDeriv 0 m x)
        + v 1 * (partialDeriv i m x ⬝ᵥ partialDeriv 1 m x)) :=
      (((hD 0).const_mul _).add ((hD 1).const_mul _)).const_mul _
    rw [integral_sub (hT.const_mul _) hD2, integral_const_mul, integral_const_mul,
      integral_add ((hD 0).const_mul _) ((hD 1).const_mul _), integral_const_mul,
      integral_const_mul, integral_textureField_dot hM hV hb hm hR, drivingForce, dissipationTensor,
      dissipationTensor]
    ring
  -- the left sides are the charge
  have hρ : ∫ x, chargeDensity m x = 4 * π * charge m := by
    rw [charge]
    field_simp
  have hl0 : ∀ x, -(v 0 * (partialDeriv 0 m x ⬝ᵥ (m x ⨯₃ partialDeriv 0 m x))
      + v 1 * (partialDeriv 1 m x ⬝ᵥ (m x ⨯₃ partialDeriv 0 m x)))
      = -(v 1) * chargeDensity m x := fun x => by
    rw [chargeDensity, areaDensity]
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val]
    ring
  have hl1 : ∀ x, -(v 0 * (partialDeriv 0 m x ⬝ᵥ (m x ⨯₃ partialDeriv 1 m x))
      + v 1 * (partialDeriv 1 m x ⬝ᵥ (m x ⨯₃ partialDeriv 1 m x)))
      = v 0 * chargeDensity m x := fun x => by
    rw [chargeDensity, areaDensity]
    simp only [cross_apply, dotProduct, Fin.sum_univ_three, cons_val]
    ring
  have h0 := hrhs 0
  have h1'' := hrhs 1
  simp only [← hpt, hl0] at h0
  simp only [← hpt, hl1] at h1''
  rw [integral_const_mul, hρ] at h0 h1''
  exact ⟨by linear_combination -h0, by linear_combination -h1''⟩

/-- **The skyrmion Hall angle**: for `𝒟 = 𝒟₀ · 1` the force and the velocity satisfy
`f · v = -(α𝒟₀/(4πQ)) (f₁v₂ - f₂v₁)`, so that the angle between the velocity and the normal to
the force has the tangent `α𝒟₀/(4πQ)`. -/
theorem thiele_angle {q α D₀ : ℝ} {v f : Fin 2 → ℝ} (hq : q ≠ 0)
    (h0 : 4 * π * q * v 1 - α * (D₀ * v 0) = f 0)
    (h1 : -(4 * π * q * v 0) - α * (D₀ * v 1) = f 1) :
    f ⬝ᵥ v = -(α * D₀ / (4 * π * q)) * (f 0 * v 1 - f 1 * v 0) := by
  rw [dotProduct, Fin.sum_univ_two, ← h0, ← h1]
  have := pi_ne_zero
  field_simp
  ring

end PhysicsMath.CondensedMatter.Micromagnetism
