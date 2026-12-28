module

public import PhysicsMath.PlasmaPhysics.Magnetohydrodynamics.Basic

/-!
# Elsasser variables and Alfvén waves of any amplitude

For a constant density the equations of ideal magnetohydrodynamics take a symmetric form in
`z± = v ± b`, with `b = B/√ρ`:
`∂_t z± + (z∓·∇) z± = -∇Π`, `∇·z± = 0`, `Π = p/ρ + b²/2`.
Hence a disturbance that consists of one of `z±` only, on a uniform field `b₀`, travels along the
field without changing its shape, however large it is.

## Physical assumptions
- `SolvesIdealMHD` (`Basic.lean`) with a constant density (an incompressible fluid).

## Main results
- `solvesIdealMHD_const_density_iff_elsasser`: the equations in Elsasser variables
- `solvesIdealMHD_alfvenWave`: **exact Alfvén waves**, `v = s w(x + s t b₀)`,
  `b = b₀ + w(x + s t b₀)` with `s = ±1`, for every `C¹` field `w` with `∇·w = 0`. They travel with
  the velocity `-s b₀`, of magnitude `|B₀|/√ρ`

## Not covered
- The interaction of waves that travel in opposite directions, and turbulence.
- Resistance and viscosity, which damp the waves.

## References
- H. Alfvén, *Existence of electromagnetic-hydrodynamic waves*, Nature **150**, 405 (1942)
- W. M. Elsasser, *The hydromagnetic equations*, Phys. Rev. **79**, 183 (1950)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped ContDiff

namespace PhysicsMath.PlasmaPhysics

variable {v B : VectorField} {p : ScalarField} {ρ₀ : ℝ}

/-- **Elsasser's form** of ideal magnetohydrodynamics for a constant density `ρ₀`: with
`z± = v ± B/√ρ₀` and `Π = p/ρ₀ + B²/(2ρ₀)`, `∂_t z± + (z∓·∇) z± = -∇Π` and `∇·v = ∇·B = 0`. -/
theorem solvesIdealMHD_const_density_iff_elsasser (hρ : 0 < ρ₀) (hv : ContDiff ℝ 1 v)
    (hp : ContDiff ℝ 1 p) (hB : ContDiff ℝ 1 B) :
    SolvesIdealMHD (fun _ => ρ₀) v p B ↔
      (∀ x, spatialDiv v x = 0) ∧ (∀ x, spatialDiv B x = 0) ∧
      ∀ x i,
        let zp : VectorField := fun y => v y + (√ρ₀)⁻¹ • B y
        let zm : VectorField := fun y => v y - (√ρ₀)⁻¹ • B y
        let q : ScalarField := fun y => p y / ρ₀ + B y ⬝ᵥ B y / 2 / ρ₀
        partialDeriv 0 (fun y => zp y i) x + convectiveDeriv zm zp x i
            = -partialDeriv i.succ q x ∧
          partialDeriv 0 (fun y => zm y i) x + convectiveDeriv zp zm x i
            = -partialDeriv i.succ q x := by
  set c := (√ρ₀)⁻¹ with hc
  have hc0 : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hρ).ne'
  have hc2 : c ^ 2 = ρ₀⁻¹ := by rw [hc, inv_pow, Real.sq_sqrt hρ.le]
  have hcont : ∀ x, partialDeriv 0 (fun _ => ρ₀) x + spatialDiv (fun y j => ρ₀ * v y j) x
      = ρ₀ * spatialDiv v x := by
    intro x
    rw [partialDeriv_const, zero_add, spatialDiv, spatialDiv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => partialDeriv_const_mul _
      ((contDiff_pi.1 hv j).differentiable one_ne_zero x)
  -- the two residuals of the equations in terms of those of momentum and of induction
  have key : (∀ x, spatialDiv v x = 0) → (∀ x, spatialDiv B x = 0) → ∀ x i,
      let zp : VectorField := fun y => v y + c • B y
      let zm : VectorField := fun y => v y - c • B y
      let q : ScalarField := fun y => p y / ρ₀ + B y ⬝ᵥ B y / 2 / ρ₀
      let M : ℝ := ρ₀ * materialDeriv v (fun y => v y i) x
        - (-partialDeriv i.succ p x + magneticForce B x i)
      let N : ℝ := partialDeriv 0 (fun y => B y i) x - spatialCurl (fun y => v y ⨯₃ B y) x i
      partialDeriv 0 (fun y => zp y i) x + convectiveDeriv zm zp x i + partialDeriv i.succ q x
          = M / ρ₀ + c * N ∧
        partialDeriv 0 (fun y => zm y i) x + convectiveDeriv zp zm x i + partialDeriv i.succ q x
          = M / ρ₀ - c * N := by
    intro hdv hdB x i zp zm q M N
    have hvd : DifferentiableAt ℝ v x := hv.differentiable one_ne_zero x
    have hBd : DifferentiableAt ℝ B x := hB.differentiable one_ne_zero x
    have hvi := differentiableAt_pi.1 hvd
    have hBi := differentiableAt_pi.1 hBd
    have hpd : DifferentiableAt ℝ p x := hp.differentiable one_ne_zero x
    have hsq : DifferentiableAt ℝ (fun y => B y ⬝ᵥ B y / 2) x := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact ((((hBi 0).mul (hBi 0)).add ((hBi 1).mul (hBi 1))).add
        ((hBi 2).mul (hBi 2))).mul_const _
    have hzp : ∀ κ, partialDeriv κ (fun y => zp y i) x
        = partialDeriv κ (fun y => v y i) x + c * partialDeriv κ (fun y => B y i) x := by
      intro κ
      simp only [zp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [partialDeriv_add (hvi i) ((hBi i).const_mul c), partialDeriv_const_mul _ (hBi i)]
    have hzm : ∀ κ, partialDeriv κ (fun y => zm y i) x
        = partialDeriv κ (fun y => v y i) x - c * partialDeriv κ (fun y => B y i) x := by
      intro κ
      simp only [zm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [partialDeriv_sub (hvi i) ((hBi i).const_mul c), partialDeriv_const_mul _ (hBi i)]
    have hq : partialDeriv i.succ q x = ρ₀⁻¹ * partialDeriv i.succ p x
        + ρ₀⁻¹ * partialDeriv i.succ (fun y => B y ⬝ᵥ B y / 2) x := by
      have h : q = fun y => ρ₀⁻¹ * p y + ρ₀⁻¹ * (B y ⬝ᵥ B y / 2) := by
        funext y
        simp only [q]
        ring
      rw [h, partialDeriv_add (hpd.const_mul _) (hsq.const_mul _), partialDeriv_const_mul _ hpd,
        partialDeriv_const_mul _ hsq]
    have hN : N = partialDeriv 0 (fun y => B y i) x
        - (convectiveDeriv B v x i - convectiveDeriv v B x i) := by
      simp only [N]
      rw [spatialCurl_cross hvd hBd, hdv, hdB]
      simp
    have hM : M = ρ₀ * (partialDeriv 0 (fun y => v y i) x + convectiveDeriv v v x i)
        + partialDeriv i.succ p x - convectiveDeriv B B x i
        + partialDeriv i.succ (fun y => B y ⬝ᵥ B y / 2) x := by
      simp only [M, magneticForce_eq hBd, materialDeriv, convectiveDeriv, spatialGradient,
        Pi.sub_apply]
      ring
    have hρ0 := hρ.ne'
    have hcc : convectiveDeriv zm zp x i = convectiveDeriv v v x i + c * convectiveDeriv v B x i
        - c * convectiveDeriv B v x i - ρ₀⁻¹ * convectiveDeriv B B x i := by
      rw [← hc2]
      simp only [convectiveDeriv, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h : partialDeriv j.succ (fun y => zp y i) x = partialDeriv j.succ (fun y => v y i) x
          + c * partialDeriv j.succ (fun y => B y i) x := by
        simp only [zp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [partialDeriv_add (hvi i) ((hBi i).const_mul c), partialDeriv_const_mul _ (hBi i)]
      rw [h]
      simp only [zm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hcc' : convectiveDeriv zp zm x i = convectiveDeriv v v x i - c * convectiveDeriv v B x i
        + c * convectiveDeriv B v x i - ρ₀⁻¹ * convectiveDeriv B B x i := by
      rw [← hc2]
      simp only [convectiveDeriv, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h : partialDeriv j.succ (fun y => zm y i) x = partialDeriv j.succ (fun y => v y i) x
          - c * partialDeriv j.succ (fun y => B y i) x := by
        simp only [zm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        rw [partialDeriv_sub (hvi i) ((hBi i).const_mul c), partialDeriv_const_mul _ (hBi i)]
      rw [h]
      simp only [zp, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    constructor
    · rw [hzp, hcc, hq, hM, hN]
      field_simp
      ring
    · rw [hzm, hcc', hq, hM, hN]
      field_simp
      ring
  constructor
  · intro h
    have hdv : ∀ x, spatialDiv v x = 0 := fun x => by
      have h1 := h.continuity.eq x
      rw [hcont] at h1
      exact (mul_eq_zero.1 h1).resolve_left hρ.ne'
    refine ⟨hdv, h.div_free, fun x i => ?_⟩
    have hk := key hdv h.div_free x i
    simp only [h.momentum x i, h.induction.eq x i, sub_self, zero_div, mul_zero, add_zero] at hk
    exact ⟨eq_neg_of_add_eq_zero_left hk.1, eq_neg_of_add_eq_zero_left hk.2⟩
  · rintro ⟨hdv, hdB, h⟩
    have hres : ∀ x i, ρ₀ * materialDeriv v (fun y => v y i) x
          = -partialDeriv i.succ p x + magneticForce B x i ∧
        partialDeriv 0 (fun y => B y i) x = spatialCurl (fun y => v y ⨯₃ B y) x i := by
      intro x i
      have hk := key hdv hdB x i
      have h1 := h x i
      simp only at hk h1
      rw [h1.1, h1.2, neg_add_cancel] at hk
      obtain ⟨hk1, hk2⟩ := hk
      have hM := (div_eq_zero_iff.1 (by linarith : (ρ₀ * materialDeriv v (fun y => v y i) x
        - (-partialDeriv i.succ p x + magneticForce B x i)) / ρ₀ = 0)).resolve_right hρ.ne'
      refine ⟨sub_eq_zero.1 hM, sub_eq_zero.1 ((mul_eq_zero.1 (?_ : c * _ = 0)).resolve_left hc0)⟩
      linarith
    exact ⟨⟨contDiff_const, hv, fun x => by rw [hcont, hdv, mul_zero]⟩,
      ⟨hv, hB, fun x i => (hres x i).2⟩, hp, hdB, fun x i => (hres x i).1⟩

/-- **Alfvén waves of any amplitude**: in an incompressible fluid with the density `ρ₀` in a
uniform field `√ρ₀ b₀`, every divergence-free `C¹` field `w` gives the exact solution
`v = s w(x + s t b₀)`, `B = √ρ₀ (b₀ + w(x + s t b₀))`, `p = P - B²/2`, where `s = ±1`. The shape
moves with the velocity `-s b₀`, along or against the field, with the speed `|b₀|`. -/
theorem solvesIdealMHD_alfvenWave (hρ : 0 < ρ₀) {s : ℝ} (hs : s ^ 2 = 1) (b₀ : Fin 3 → ℝ)
    {w : (Fin 3 → ℝ) → Fin 3 → ℝ} (hw : ContDiff ℝ 1 w)
    (hdiv : ∀ y, ∑ j, partialDeriv j (fun z => w z j) y = 0) (P : ℝ) :
    let y : Event → Fin 3 → ℝ := fun x => Fin.tail x + (s * x 0) • b₀
    let B : VectorField := fun x => √ρ₀ • (b₀ + w (y x))
    SolvesIdealMHD (fun _ => ρ₀) (fun x => s • w (y x)) (fun x => P - B x ⬝ᵥ B x / 2) B := by
  intro y B
  set v : VectorField := fun x => s • w (y x) with hv
  -- the argument of `w` is a linear function of the event
  set L : Event →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ
      + (s * b₀ i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0 with hL
  have hyL : y = L := by
    funext x i
    simp [y, hL, Fin.tail]
    ring
  have hwi : ∀ i, ContDiff ℝ 1 fun z => w z i := contDiff_pi.1 hw
  have hwL : ∀ i, ContDiff ℝ 1 fun x => w (y x) i := fun i => by
    rw [hyL]
    exact (hwi i).comp L.contDiff
  have hwd : ∀ x i, DifferentiableAt ℝ (fun x => w (y x) i) x := fun x i =>
    (hwL i).differentiable one_ne_zero x
  have hchain : ∀ x κ i, partialDeriv κ (fun x => w (y x) i) x
      = ∑ j, L (Pi.single κ 1) j * partialDeriv j (fun z => w z i) (y x) := by
    intro x κ i
    have h : HasFDerivAt (fun x => w (y x) i) ((fderiv ℝ (fun z => w z i) (L x)).comp L) x := by
      rw [hyL]
      exact ((hwi i).differentiable one_ne_zero (L x)).hasFDerivAt.comp x L.hasFDerivAt
    rw [partialDeriv, h.fderiv, ContinuousLinearMap.comp_apply, fderiv_apply_eq_sum, hyL]
    simp only [smul_eq_mul]
  have h0 : ∀ j, L (Pi.single 0 1) j = s * b₀ j := fun j => by
    simp [hL, Fin.succ_ne_zero]
  have hsucc : ∀ k j : Fin 3, L (Pi.single k.succ 1) j = (Pi.single k 1 : Fin 3 → ℝ) j :=
    fun k j => by
      have h : (0 : Fin 4) ≠ k.succ := (Fin.succ_ne_zero k).symm
      simp [hL, Pi.single_apply, Fin.succ_inj, h]
  have ht : ∀ x i, partialDeriv 0 (fun x => w (y x) i) x
      = s * ∑ j, b₀ j * partialDeriv j (fun z => w z i) (y x) := by
    intro x i
    simp only [hchain, h0, Finset.mul_sum, mul_assoc]
  have hx : ∀ x (k : Fin 3) i, partialDeriv k.succ (fun x => w (y x) i) x
      = partialDeriv k (fun z => w z i) (y x) := by
    intro x k i
    simp [hchain, hsucc, Pi.single_apply]
  have hvi : ∀ i, (fun x => v x i) = fun x => s * w (y x) i := fun i => by
    funext x
    simp only [v, Pi.smul_apply, smul_eq_mul]
  have hBi : ∀ i, (fun x => B x i) = fun x => √ρ₀ * (b₀ i + w (y x) i) := fun i => by
    funext x
    simp only [B, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have hvd : ∀ x κ i, partialDeriv κ (fun x => v x i) x
      = s * partialDeriv κ (fun x => w (y x) i) x := fun x κ i => by
    rw [hvi, partialDeriv_const_mul _ (hwd x i)]
  have hBd : ∀ x κ i, partialDeriv κ (fun x => B x i) x
      = √ρ₀ * partialDeriv κ (fun x => w (y x) i) x := fun x κ i => by
    rw [hBi, partialDeriv_const_mul _ ((hwd x i).const_add _),
      partialDeriv_add (differentiableAt_const _) (hwd x i), partialDeriv_const, zero_add]
  have hvC : ContDiff ℝ 1 v := contDiff_pi.2 fun i => contDiff_const.mul (hwL i)
  have hBC : ContDiff ℝ 1 B := contDiff_pi.2 fun i => contDiff_const.mul
    (contDiff_const.add (hwL i))
  have hdv : ∀ x, spatialDiv v x = 0 := fun x => by
    simp only [spatialDiv, hvd, hx, ← Finset.mul_sum, hdiv, mul_zero]
  have hdB : ∀ x, spatialDiv B x = 0 := fun x => by
    simp only [spatialDiv, hBd, hx, ← Finset.mul_sum, hdiv, mul_zero]
  have hcont : ∀ x, partialDeriv 0 (fun _ => ρ₀) x + spatialDiv (fun y j => ρ₀ * v y j) x = 0 := by
    intro x
    have h : spatialDiv (fun y j => ρ₀ * v y j) x = ρ₀ * spatialDiv v x := by
      rw [spatialDiv, spatialDiv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => partialDeriv_const_mul _
        ((contDiff_pi.1 hvC j).differentiable one_ne_zero x)
    rw [partialDeriv_const, h, hdv, mul_zero, add_zero]
  have hsqC : ContDiff ℝ 1 fun x => B x ⬝ᵥ B x / 2 :=
    (ContDiff.sum fun i _ => (contDiff_pi.1 hBC i).mul (contDiff_pi.1 hBC i)).div_const _
  refine ⟨⟨contDiff_const, hvC, hcont⟩, ⟨hvC, hBC, fun x i => ?_⟩, contDiff_const.sub hsqC,
    hdB, fun x i => ?_⟩
  · rw [spatialCurl_cross (hvC.differentiable one_ne_zero x) (hBC.differentiable one_ne_zero x),
      hdv, hdB]
    simp only [zero_smul, sub_zero, zero_add, Pi.sub_apply, convectiveDeriv, hvd, hBd, ht, hx,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [B, v, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  · have hpx : partialDeriv i.succ (fun x => P - B x ⬝ᵥ B x / 2) x
        = -partialDeriv i.succ (fun x => B x ⬝ᵥ B x / 2) x := by
      rw [partialDeriv_sub (differentiableAt_const _) (hsqC.differentiable one_ne_zero x),
        partialDeriv_const, zero_sub]
    have hf : -partialDeriv i.succ (fun x => P - B x ⬝ᵥ B x / 2) x + magneticForce B x i
        = convectiveDeriv B B x i := by
      rw [magneticForce_eq (hBC.differentiable one_ne_zero x), hpx]
      simp only [Pi.sub_apply, spatialGradient]
      ring
    rw [hf]
    simp only [materialDeriv, convectiveDeriv, hvd, hBd, ht, hx, Finset.mul_sum, mul_add,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsq : √ρ₀ ^ 2 = ρ₀ := Real.sq_sqrt hρ.le
    simp only [B, v, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linear_combination (-(b₀ j + w (y x) j) * partialDeriv j (fun z => w z i) (y x)) * hsq
      + (ρ₀ * partialDeriv j (fun z => w z i) (y x) * (b₀ j + w (y x) j)) * hs

end PhysicsMath.PlasmaPhysics
