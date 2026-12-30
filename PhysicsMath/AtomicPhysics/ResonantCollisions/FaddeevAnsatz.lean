module

public import PhysicsMath.Mathematics.RadialLaplacianPointwise
public import PhysicsMath.Mathematics.RotationLaplacian

/-!
# Three identical bosons: the ansatz of Faddeev and the free equation

Three particles of equal mass at `x₁, x₂, x₃`, in Jacobi coordinates `r = x₂ - x₁`,
`ρ = (2x₃ - x₁ - x₂)/√3` (units `ħ²/m = 1`). The free equation is `-(Δ_r + Δ_ρ)ψ = Eψ`, and a
cyclic permutation of the particles acts on `(r, ρ)` by a rotation that mixes the two vectors.
The **Faddeev ansatz** for zero total angular momentum is

`ψ = ∑_{three pairs} χ(|r_p|, |ρ_p|)/(|r_p| |ρ_p|)`.

It solves the free equation if `χ_aa + χ_bb = -Eχ`. The condition at contact is in
`FaddeevContact.lean`.

## Physical assumptions
- Input: three identical bosons of equal mass, a free motion between collisions, and the ansatz of
  Faddeev with total angular momentum zero (s-wave in each pair).

## Main definitions
- `jacobi`, `pairTwo`, `pairThree`, `faddeevWave`, `IsFaddeevComponent`

## Main results
- `jacobi_cycle`, `faddeevWave_cycle`, `faddeevWave_exchange`: the symmetry of bosons
- `faddeevWave_free`: **the free equation**

## References
- L. D. Faddeev, *Scattering theory for a three-particle system*, Sov. Phys. JETP **12**, 1014
  (1961)
- E. Braaten, H.-W. Hammer, *Universality in few-body systems with large scattering length*,
  Phys. Rep. **428**, 259 (2006)
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.AtomicPhysics.ResonantCollisions

open Mathematics

/-! ### Jacobi coordinates -/

/-- The Jacobi coordinates `r = x₂ - x₁`, `ρ = (2x₃ - x₁ - x₂)/√3`. -/
noncomputable def jacobi (x₁ x₂ x₃ : Fin 3 → ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (x₂ - x₁, (√3)⁻¹ • ((2 : ℝ) • x₃ - x₁ - x₂))

/-- The coordinates of the pair `(2, 3)`: `r' = -r/2 + (√3/2)ρ`, `ρ' = -(√3/2)r - ρ/2`. -/
noncomputable def pairTwo : (Fin 3 → ℝ) × (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  mixVariables (-(1 / 2)) (√3 / 2)

/-- The coordinates of the pair `(3, 1)`: `r' = -r/2 - (√3/2)ρ`, `ρ' = (√3/2)r - ρ/2`. -/
noncomputable def pairThree : (Fin 3 → ℝ) × (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  mixVariables (-(1 / 2)) (-(√3 / 2))

private theorem sqrt_three_mul_self : √3 * √3 = (3 : ℝ) := mul_self_sqrt (by norm_num)

private theorem sq_add_sq_half : (-(1 / 2) : ℝ) ^ 2 + (√3 / 2) ^ 2 = 1 := by
  rw [div_pow √3, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- A cyclic permutation of the particles is the rotation `pairTwo`, and twice it is
`pairThree`. -/
theorem jacobi_cycle (x₁ x₂ x₃ : Fin 3 → ℝ) :
    jacobi x₂ x₃ x₁ = pairTwo (jacobi x₁ x₂ x₃) ∧
      jacobi x₃ x₁ x₂ = pairThree (jacobi x₁ x₂ x₃) := by
  have h3 : √3 * √3 = (3 : ℝ) := sqrt_three_mul_self
  have h0 : √3 ≠ 0 := (sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)).ne'
  have hi : (√3)⁻¹ = √3 / 3 := by
    field_simp
    linear_combination -h3
  constructor <;> refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [jacobi, pairTwo, pairThree, mixVariables_apply, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, hi]
  · linear_combination (-(2 * x₃ i - x₁ i - x₂ i) / 6) * h3
  · ring
  · linear_combination ((2 * x₃ i - x₁ i - x₂ i) / 6) * h3
  · ring

private theorem pairTwo_pairTwo (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    pairTwo (pairTwo p) = pairThree p := by
  have h3 : √3 * √3 = (3 : ℝ) := sqrt_three_mul_self
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [pairTwo, pairThree, mixVariables_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination (-p.1 i / 4) * h3
  · linear_combination (-p.2 i / 4) * h3

private theorem pairTwo_pairThree (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    pairTwo (pairThree p) = p := by
  have h3 : √3 * √3 = (3 : ℝ) := sqrt_three_mul_self
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [pairTwo, pairThree, mixVariables_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · linear_combination (p.1 i / 4) * h3
  · linear_combination (p.2 i / 4) * h3

/-! ### The wave function -/

/-- One term `χ(|r|, |ρ|)/(|r| |ρ|)` of the ansatz. -/
noncomputable def pairWave (χ : ℝ → ℝ → ℝ) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  χ (radius p.1) (radius p.2) / (radius p.1 * radius p.2)

/-- **The Faddeev ansatz**: the same function for each of the three pairs. -/
noncomputable def faddeevWave (χ : ℝ → ℝ → ℝ) (p : (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  pairWave χ p + pairWave χ (pairTwo p) + pairWave χ (pairThree p)

/-- The wave function does not change under a cyclic permutation of the particles. -/
theorem faddeevWave_cycle (χ : ℝ → ℝ → ℝ) (x₁ x₂ x₃ : Fin 3 → ℝ) :
    faddeevWave χ (jacobi x₂ x₃ x₁) = faddeevWave χ (jacobi x₁ x₂ x₃) := by
  have h : pairThree (pairTwo (jacobi x₁ x₂ x₃)) = jacobi x₁ x₂ x₃ := by
    rw [← pairTwo_pairTwo (pairTwo _), pairTwo_pairTwo (jacobi x₁ x₂ x₃), pairTwo_pairThree]
  rw [(jacobi_cycle x₁ x₂ x₃).1]
  unfold faddeevWave
  rw [pairTwo_pairTwo, h]
  ring

/-- The wave function does not change if two particles are exchanged. -/
theorem faddeevWave_exchange (χ : ℝ → ℝ → ℝ) (x₁ x₂ x₃ : Fin 3 → ℝ) :
    faddeevWave χ (jacobi x₂ x₁ x₃) = faddeevWave χ (jacobi x₁ x₂ x₃) := by
  have e : jacobi x₂ x₁ x₃ = (-(jacobi x₁ x₂ x₃).1, (jacobi x₁ x₂ x₃).2) := by
    simp only [jacobi, neg_sub]
    rw [sub_right_comm]
  set p := jacobi x₁ x₂ x₃
  have h2 : (pairTwo (-p.1, p.2)).1 = -(pairThree p).1 ∧
      (pairTwo (-p.1, p.2)).2 = (pairThree p).2 := by
    constructor <;> refine funext fun i => ?_ <;>
      simp only [pairTwo, pairThree, mixVariables_apply, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul] <;> ring
  have h3 : (pairThree (-p.1, p.2)).1 = -(pairTwo p).1 ∧
      (pairThree (-p.1, p.2)).2 = (pairTwo p).2 := by
    constructor <;> refine funext fun i => ?_ <;>
      simp only [pairTwo, pairThree, mixVariables_apply, Pi.add_apply, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul] <;> ring
  rw [e]
  simp only [faddeevWave, pairWave, h2.1, h2.2, h3.1, h3.2, radius_neg]
  ring

/-! ### The free equation -/

/-- A function `χ(a, b)` of the two lengths that is twice continuously differentiable for
`a, b > 0`, solves `χ_aa + χ_bb = -Eχ` there and vanishes as `b → 0`, so that `ψ` has no source at
`ρ = 0`. -/
structure IsFaddeevComponent (E : ℝ) (χ : ℝ → ℝ → ℝ) : Prop where
  /-- `χ` is twice continuously differentiable. -/
  contDiffOn : ContDiffOn ℝ 2 (Function.uncurry χ) (Ioi 0 ×ˢ Ioi 0)
  /-- The equation in the two lengths. -/
  equation : ∀ a b, 0 < a → 0 < b →
    deriv (deriv fun x => χ x b) a + deriv (deriv fun y => χ a y) b = -E * χ a b
  /-- The regularity condition `χ(a, 0) = 0`. -/
  boundary : ∀ a, 0 < a → Tendsto (χ a) (𝓝[>] 0) (𝓝 0)

/-- An example: a product of two sine waves. -/
theorem isFaddeevComponent_sin (k q : ℝ) :
    IsFaddeevComponent (k ^ 2 + q ^ 2) fun a b => sin (k * a) * sin (q * b) := by
  refine ⟨by unfold Function.uncurry; fun_prop, fun a b _ _ => ?_, fun a _ => ?_⟩
  swap
  · have c : Continuous fun b => sin (k * a) * sin (q * b) := by fun_prop
    have h := c.tendsto 0
    rw [mul_zero, sin_zero, mul_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have s : ∀ c x : ℝ, HasDerivAt (fun x => sin (c * x)) (c * cos (c * x)) x := fun c x => by
    have h : HasDerivAt (fun x => c * x) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact h.sin.congr_deriv (mul_comm _ _)
  have t : ∀ c x : ℝ, HasDerivAt (fun x => c * cos (c * x)) (-c ^ 2 * sin (c * x)) x :=
    fun c x => by
      have h : HasDerivAt (fun x => c * x) c x := by
        simpa using (hasDerivAt_id x).const_mul c
      exact (h.cos.const_mul c).congr_deriv (by ring)
  have d1 : deriv (fun x => sin (k * x) * sin (q * b))
      = fun x => k * cos (k * x) * sin (q * b) :=
    funext fun x => ((s k x).mul_const _).deriv
  have d2 : deriv (fun y => sin (k * a) * sin (q * y))
      = fun y => sin (k * a) * (q * cos (q * y)) :=
    funext fun y => ((s q y).const_mul _).deriv
  rw [d1, d2, ((t k a).mul_const _).deriv, ((t q b).const_mul _).deriv]
  ring

private theorem contDiffAt_radius {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (radius (d := 3)) x := by
  have h : ContDiffAt ℝ 2 (radiusSq (d := 3)) x := by
    unfold radiusSq
    exact ContDiffAt.sum fun i _ =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).contDiff.contDiffAt.pow 2
  exact h.sqrt (radiusSq_pos hx).ne'

private theorem contDiffAt_pairWave {E : ℝ} {χ : ℝ → ℝ → ℝ} (h : IsFaddeevComponent E χ)
    {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    ContDiffAt ℝ 2 (pairWave χ) p := by
  have r1 : ContDiffAt ℝ 2 (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => radius p.1) p :=
    (contDiffAt_radius h1).comp p contDiffAt_fst
  have r2 : ContDiffAt ℝ 2 (fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => radius p.2) p :=
    (contDiffAt_radius h2).comp p contDiffAt_snd
  have hc : ContDiffAt ℝ 2 (Function.uncurry χ) (radius p.1, radius p.2) :=
    h.contDiffOn.contDiffAt
      ((isOpen_Ioi.prod isOpen_Ioi).mem_nhds ⟨radius_pos h1, radius_pos h2⟩)
  exact (hc.comp p (r1.prodMk r2)).div (r1.mul r2) (mul_ne_zero (radius_pos h1).ne'
    (radius_pos h2).ne')

/-- `Δ (u(|x|)/|x|) = u''(|x|)/|x|` in three dimensions. -/
private theorem laplacian_div_radius {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Ioi 0))
    {x : Fin 3 → ℝ} (hx : x ≠ 0) (c : ℝ) :
    laplacian (fun y => u (radius y) / (radius y * c)) x
      = deriv (deriv u) (radius x) / (radius x * c) := by
  have hr := radius_pos hx
  have d0 : ∀ r, 0 < r → HasDerivAt u (deriv u r) r := fun r hr =>
    ((hu.differentiableOn two_ne_zero).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
  have hu' : ContDiffOn ℝ 1 (deriv u) (Ioi 0) := by
    rw [← one_add_one_eq_two, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi] at hu
    exact hu.2.2
  have d1 : HasDerivAt (deriv u) (deriv (deriv u) (radius x)) (radius x) :=
    ((hu'.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hr)).hasDerivAt
  set v : ℝ → ℝ := fun r => u r / r / c with hv
  set v' : ℝ → ℝ := fun r => (deriv u r / r - u r / r ^ 2) / c with hv'
  have e1 : ∀ r, 0 < r → HasDerivAt v (v' r) r := by
    intro r hr
    refine (((d0 r hr).div (hasDerivAt_id r) hr.ne').div_const c).congr_deriv ?_
    have := hr.ne'
    simp only [hv', id_eq]
    field_simp
  have e2 : HasDerivAt v' ((deriv (deriv u) (radius x) / radius x
      - 2 * deriv u (radius x) / radius x ^ 2 + 2 * u (radius x) / radius x ^ 3) / c)
      (radius x) := by
    have h1 := d1.div (hasDerivAt_id (radius x)) hr.ne'
    have h2 := (d0 _ hr).div (hasDerivAt_pow 2 (radius x)) (pow_ne_zero 2 hr.ne')
    refine ((h1.sub h2).div_const c).congr_deriv ?_
    have := hr.ne'
    simp only [id_eq]
    push_cast
    field_simp
    ring
  have e : (fun y : Fin 3 → ℝ => u (radius y) / (radius y * c)) = fun y => v (radius y) := by
    funext y
    simp only [hv, div_div]
  rw [e, laplacian_comp_radius hx ((eventually_gt_nhds hr).mono e1) e2]
  have := hr.ne'
  simp only [hv']
  push_cast
  field_simp
  ring

private theorem laplacianPair_pairWave {E : ℝ} {χ : ℝ → ℝ → ℝ} (h : IsFaddeevComponent E χ)
    {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0) :
    laplacianPair (pairWave χ) p = -E * pairWave χ p := by
  have ha := radius_pos h1
  have hb := radius_pos h2
  have s1 : ContDiffOn ℝ 2 (fun a => χ a (radius p.2)) (Ioi 0) :=
    h.contDiffOn.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun a ha => ⟨ha, hb⟩
  have s2 : ContDiffOn ℝ 2 (fun b => χ (radius p.1) b) (Ioi 0) :=
    h.contDiffOn.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun b hb => ⟨ha, hb⟩
  have l1 : laplacian (fun x => pairWave χ (x, p.2)) p.1
      = deriv (deriv fun a => χ a (radius p.2)) (radius p.1) / (radius p.1 * radius p.2) :=
    laplacian_div_radius s1 h1 (radius p.2)
  have l2 : laplacian (fun y => pairWave χ (p.1, y)) p.2
      = deriv (deriv fun b => χ (radius p.1) b) (radius p.2)
        / (radius p.2 * radius p.1) := by
    have e : (fun y => pairWave χ (p.1, y))
        = fun y => χ (radius p.1) (radius y) / (radius y * radius p.1) := by
      funext y
      rw [pairWave, mul_comm (radius p.1)]
    rw [e]
    exact laplacian_div_radius s2 h2 (radius p.1)
  rw [laplacianPair_eq (contDiffAt_pairWave h h1 h2), l1, l2, mul_comm (radius p.2),
    ← add_div, h.equation _ _ ha hb, pairWave, mul_div_assoc]

/-- **The ansatz solves the free equation** `-(Δ_r + Δ_ρ)ψ = Eψ` wherever the lengths of the
Jacobi vectors of all three pairs are not zero. -/
theorem faddeevWave_free {E : ℝ} {χ : ℝ → ℝ → ℝ} (h : IsFaddeevComponent E χ)
    {p : (Fin 3 → ℝ) × (Fin 3 → ℝ)} (h1 : p.1 ≠ 0) (h2 : p.2 ≠ 0)
    (h3 : (pairTwo p).1 ≠ 0) (h4 : (pairTwo p).2 ≠ 0)
    (h5 : (pairThree p).1 ≠ 0) (h6 : (pairThree p).2 ≠ 0) :
    laplacian (fun x => faddeevWave χ (x, p.2)) p.1
      + laplacian (fun y => faddeevWave χ (p.1, y)) p.2 = -E * faddeevWave χ p := by
  have c1 := contDiffAt_pairWave h h1 h2
  have c2 : ContDiffAt ℝ 2 (fun q => pairWave χ (pairTwo q)) p :=
    (contDiffAt_pairWave h h3 h4).comp p pairTwo.contDiff.contDiffAt
  have c3 : ContDiffAt ℝ 2 (fun q => pairWave χ (pairThree q)) p :=
    (contDiffAt_pairWave h h5 h6).comp p pairThree.contDiff.contDiffAt
  have c : ContDiffAt ℝ 2 (faddeevWave χ) p := (c1.add c2).add c3
  have m2 : laplacianPair (fun q => pairWave χ (pairTwo q)) p
      = laplacianPair (pairWave χ) (pairTwo p) :=
    laplacianPair_mix sq_add_sq_half (contDiffAt_pairWave h h3 h4)
  have m3 : laplacianPair (fun q => pairWave χ (pairThree q)) p
      = laplacianPair (pairWave χ) (pairThree p) :=
    laplacianPair_mix (by rw [neg_sq (√3 / 2)]; exact sq_add_sq_half)
      (contDiffAt_pairWave h h5 h6)
  have c12 : ContDiffAt ℝ 2 (fun q => pairWave χ q + pairWave χ (pairTwo q)) p := c1.add c2
  rw [← laplacianPair_eq c]
  unfold faddeevWave
  rw [laplacianPair_add c12 c3, laplacianPair_add c1 c2, m2, m3, laplacianPair_pairWave h h1 h2,
    laplacianPair_pairWave h h3 h4, laplacianPair_pairWave h h5 h6]
  ring

end PhysicsMath.AtomicPhysics.ResonantCollisions
