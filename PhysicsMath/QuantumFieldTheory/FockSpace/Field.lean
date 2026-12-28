module

public import PhysicsMath.Mathematics.GramDerivative
public import PhysicsMath.Mathematics.Stone
public import PhysicsMath.QuantumFieldTheory.FockSpace.Weyl
public import PhysicsMath.QuantumMechanics.Unbounded.Basic

/-!
# Creation, annihilation and the field operator

The creation and annihilation operators are unbounded. They are given here by their values on
exponential vectors,

`a(f) e(g) = ⟪f, g⟫ e(g)`,  `a†(f) e(g) = d/ds e(g + s f)` at `s = 0`.

The field `Φ(f) = a(f) + a†(f)` is an observable: it is the self-adjoint generator of the unitary
group `t ↦ W(t i f)`, that is, `W(t i f) = e^{i t Φ(f)}`, and exponential vectors are in its
domain.

## Physical assumptions
- None.

## Main definitions
- `annihilationExp f g`, `creationExp f g`, `fieldExp f g`: `a(f) e(g)`, `a†(f) e(g)`,
  `Φ(f) e(g)`
- `fieldGroup f`: the unitary group `t ↦ W(-t i f) = e^{-itΦ(f)}`
- `fieldObservable f`: the self-adjoint operator `Φ(f)`

## Main results
- `hasDerivAt_expVec`
- `hasDerivAt_weyl_expVec`: `d/dt W(t i f) e(g) = i Φ(f) e(g)` at `t = 0`
- `fieldObservable_expVec`
- `commutator_creation_annihilation`: `[a(f), a†(g)] = ⟪f, g⟫`, between exponential vectors
- `inner_fieldExp_vacuum`: the two-point function `⟪Φ(f) Ω, Φ(g) Ω⟫ = ⟪f, g⟫`

## Not covered
A common dense domain of all polynomials in the fields.

## References
- V. Fock, *Konfigurationsraum und zweite Quantelung*, Z. Phys. **75**, 622 (1932)
- I. E. Segal, *Tensor algebras over Hilbert spaces. I*, Trans. Am. Math. Soc. **81**, 106 (1956)
-/

@[expose] public section

open Filter PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Unbounded
open scoped InnerProductSpace ComplexConjugate Topology

namespace PhysicsMath.QuantumFieldTheory.FockSpace

variable {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

theorem tendsto_cexp_mul_sub_one_div (c : ℂ) :
    Tendsto (fun s : ℂ => (Complex.exp (s * c) - 1) / s) (𝓝[≠] 0) (𝓝 c) := by
  have h : HasDerivAt (fun s : ℂ => Complex.exp (s * c)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const c).cexp
  refine (hasDerivAt_iff_tendsto_slope_zero.1 h).congr fun s => ?_
  simp [div_eq_inv_mul]

theorem exists_hasDerivAt_expVec (f g : 𝓗) :
    ∃ v : Fock 𝓗, HasDerivAt (fun s : ℂ => expVec (g + s • f)) v 0 := by
  set a := ⟪g, g⟫_ℂ with ha
  set b := ⟪g, f⟫_ℂ with hb
  set c := ⟪f, f⟫_ℂ with hc
  refine exists_hasDerivAt_of_tendsto_inner
    (L := Complex.exp a * (conj b * b + 1 * c)) ?_
  have h1 : Tendsto (fun p : ℂ × ℂ => (Complex.exp (conj p.1 * conj b) - 1) / conj p.1)
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 (conj b)) := by
    have h := (Complex.continuous_conj.tendsto b).comp
      ((tendsto_cexp_mul_sub_one_div b).comp
        (tendsto_fst (f := 𝓝[≠] (0 : ℂ)) (g := 𝓝[≠] (0 : ℂ))))
    refine h.congr fun p => ?_
    simp [← Complex.exp_conj]
  have h2 : Tendsto (fun p : ℂ × ℂ => (Complex.exp (p.2 * b) - 1) / p.2)
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 b) := (tendsto_cexp_mul_sub_one_div b).comp tendsto_snd
  have h00 : 𝓝[≠] (0 : ℂ) ×ˢ 𝓝[≠] (0 : ℂ) ≤ 𝓝 (0, 0) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds
  have hm : Tendsto (fun p : ℂ × ℂ => conj p.1 * p.2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun p : ℂ × ℂ => conj p.1 * p.2) (𝓝 (0, 0)) (𝓝 0) := by
        have hcont : Continuous fun p : ℂ × ℂ => conj p.1 * p.2 :=
          (Complex.continuous_conj.comp continuous_fst).mul continuous_snd
        simpa using hcont.tendsto (0, 0)
      exact this.mono_left h00
    · filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
      exact mul_ne_zero ((map_ne_zero _).2 hp.1) hp.2
  have h3 : Tendsto (fun p : ℂ × ℂ => (Complex.exp (conj p.1 * p.2 * c) - 1) / (conj p.1 * p.2))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 c) := (tendsto_cexp_mul_sub_one_div c).comp hm
  have h4 : Tendsto (fun p : ℂ × ℂ => Complex.exp (conj p.1 * conj b + p.2 * b))
      (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 1) := by
    have : Tendsto (fun p : ℂ × ℂ => Complex.exp (conj p.1 * conj b + p.2 * b))
        (𝓝 (0, 0)) (𝓝 1) := by
      have hcont : Continuous fun p : ℂ × ℂ => Complex.exp (conj p.1 * conj b + p.2 * b) :=
        Complex.continuous_exp.comp (((Complex.continuous_conj.comp continuous_fst).mul
          continuous_const).add (continuous_snd.mul continuous_const))
      simpa using hcont.tendsto (0, 0)
    exact this.mono_left h00
  refine (((h1.mul h2).add (h4.mul h3)).const_mul (Complex.exp a)).congr fun p => ?_
  have e : ∀ s t : ℂ, ⟪expVec (g + s • f), expVec (g + t • f)⟫_ℂ
      = Complex.exp a * (Complex.exp (conj s * conj b) * Complex.exp (t * b)
          * Complex.exp (conj s * t * c)) := by
    intro s t
    rw [inner_expVec, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [ha, hb, hc, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      inner_conj_symm]
    ring
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [e, map_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one, one_mul]
  rw [Complex.exp_add]
  ring

/-- `a(f) e(g) = ⟪f, g⟫ e(g)`. -/
noncomputable def annihilationExp (f g : 𝓗) : Fock 𝓗 := ⟪f, g⟫_ℂ • expVec g

/-- `a†(f) e(g) = d/ds e(g + s f)` at `s = 0`. -/
noncomputable def creationExp (f g : 𝓗) : Fock 𝓗 :=
  deriv (fun s : ℂ => expVec (g + s • f)) 0

/-- `Φ(f) e(g) = a(f) e(g) + a†(f) e(g)`. -/
noncomputable def fieldExp (f g : 𝓗) : Fock 𝓗 := annihilationExp f g + creationExp f g

/-- `s ↦ e(g + s f)` is holomorphic at `0`, with derivative `a†(f) e(g)`. -/
theorem hasDerivAt_expVec (f g : 𝓗) :
    HasDerivAt (fun s : ℂ => expVec (g + s • f)) (creationExp f g) 0 := by
  obtain ⟨v, hv⟩ := exists_hasDerivAt_expVec f g
  rwa [creationExp, hv.deriv]

/-- `⟪e(h), a†(f) e(g)⟫ = ⟪h, f⟫ e^{⟪h, g⟫}`. -/
theorem inner_expVec_creationExp (f g h : 𝓗) :
    ⟪expVec h, creationExp f g⟫_ℂ = ⟪h, f⟫_ℂ * Complex.exp ⟪h, g⟫_ℂ := by
  have h1 := (innerSL ℂ (expVec h)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expVec f g)
  have h2 : HasDerivAt (fun s : ℂ => Complex.exp (⟪h, g⟫_ℂ + s * ⟪h, f⟫_ℂ))
      (⟪h, f⟫_ℂ * Complex.exp ⟪h, g⟫_ℂ) 0 := by
    simpa [mul_comm] using
      (((hasDerivAt_id (0 : ℂ)).mul_const ⟪h, f⟫_ℂ).const_add ⟪h, g⟫_ℂ).cexp
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  simp [inner_add_right, inner_smul_right]

/-- `⟪a†(f) e(g), e(h)⟫ = ⟪f, h⟫ e^{⟪g, h⟫}`. -/
theorem inner_creationExp_expVec (f g h : 𝓗) :
    ⟪creationExp f g, expVec h⟫_ℂ = ⟪f, h⟫_ℂ * Complex.exp ⟪g, h⟫_ℂ := by
  rw [← inner_conj_symm, inner_expVec_creationExp, map_mul, ← Complex.exp_conj,
    inner_conj_symm, inner_conj_symm]

theorem inner_creationExp_creationExp (f g h k : 𝓗) :
    ⟪creationExp f h, creationExp g k⟫_ℂ
      = (⟪f, g⟫_ℂ + ⟪f, k⟫_ℂ * ⟪h, g⟫_ℂ) * Complex.exp ⟪h, k⟫_ℂ := by
  have h1 := (innerSL ℂ (creationExp f h)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_expVec g k)
  have h2 : HasDerivAt
      (fun s : ℂ => (⟪f, k⟫_ℂ + s * ⟪f, g⟫_ℂ) * Complex.exp (⟪h, k⟫_ℂ + s * ⟪h, g⟫_ℂ))
      ((⟪f, g⟫_ℂ + ⟪f, k⟫_ℂ * ⟪h, g⟫_ℂ) * Complex.exp ⟪h, k⟫_ℂ) 0 := by
    have d : ∀ a b : ℂ, HasDerivAt (fun s : ℂ => a + s * b) b 0 := fun a b => by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const b).const_add a
    refine ((d ⟪f, k⟫_ℂ ⟪f, g⟫_ℂ).mul (d ⟪h, k⟫_ℂ ⟪h, g⟫_ℂ).cexp).congr_deriv ?_
    rw [zero_mul, zero_mul, add_zero, add_zero]
    ring
  refine h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_))
  simp [inner_creationExp_expVec, inner_add_right, inner_smul_right]

/-- **The canonical commutation relation** `[a(f), a†(g)] = ⟪f, g⟫`, as an identity of matrix
elements between exponential vectors:
`⟪a†(f) e(h), a†(g) e(k)⟫ - ⟪a(g) e(h), a(f) e(k)⟫ = ⟪f, g⟫ ⟪e(h), e(k)⟫`. -/
theorem commutator_creation_annihilation (f g h k : 𝓗) :
    ⟪creationExp f h, creationExp g k⟫_ℂ - ⟪annihilationExp g h, annihilationExp f k⟫_ℂ
      = ⟪f, g⟫_ℂ * ⟪expVec h, expVec k⟫_ℂ := by
  rw [inner_creationExp_creationExp, annihilationExp, annihilationExp, inner_smul_left,
    inner_smul_right, inner_conj_symm, inner_expVec]
  ring

/-- **The two-point function** of the field in the vacuum. -/
theorem inner_fieldExp_vacuum (f g : 𝓗) : ⟪fieldExp f 0, fieldExp g 0⟫_ℂ = ⟪f, g⟫_ℂ := by
  simp [fieldExp, annihilationExp, inner_creationExp_creationExp]

/-- `d/dt W(t i f) e(g) = i Φ(f) e(g)` at `t = 0`. -/
theorem hasDerivAt_weyl_expVec (f g : 𝓗) :
    HasDerivAt (fun t : ℝ => weyl (((t : ℂ) * Complex.I) • f) (expVec g))
      (Complex.I • fieldExp f g) 0 := by
  have he : (fun t : ℝ => weyl (((t : ℂ) * Complex.I) • f) (expVec g))
      = fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2 * (‖f‖ : ℂ) ^ 2 / 2)
          + (t : ℂ) * (Complex.I * ⟪f, g⟫_ℂ)) • expVec (g + ((t : ℂ) * Complex.I) • f) := by
    funext t
    rw [weyl_expVec, weylFactor, add_comm (((t : ℂ) * Complex.I) • f), norm_smul,
      inner_smul_left]
    congr 2
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, map_mul,
      Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, mul_pow, ← Complex.ofReal_pow |t|,
      sq_abs, Complex.ofReal_pow]
    ring
  rw [he]
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have hc : HasDerivAt (fun t : ℝ => Complex.exp (-((t : ℂ) ^ 2 * (‖f‖ : ℂ) ^ 2 / 2)
      + (t : ℂ) * (Complex.I * ⟪f, g⟫_ℂ))) (Complex.I * ⟪f, g⟫_ℂ) 0 := by
    refine ((((ht.pow 2).mul_const ((‖f‖ : ℂ) ^ 2)).div_const 2).neg.add
      (ht.mul_const (Complex.I * ⟪f, g⟫_ℂ))).cexp.congr_deriv ?_
    simp
  have hv : HasDerivAt (fun t : ℝ => expVec (g + ((t : ℂ) * Complex.I) • f))
      (Complex.I • creationExp f g) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ht.mul_const Complex.I
    have h2 : HasDerivAt (fun s : ℂ => expVec (g + s • f)) (creationExp f g)
        ((fun t : ℝ => (t : ℂ) * Complex.I) 0) := by
      simpa using hasDerivAt_expVec f g
    exact h2.scomp 0 h1
  refine (hc.smul hv).congr_deriv ?_
  simp [fieldExp, annihilationExp, smul_add, smul_smul, add_comm]

/-- The unitary group `t ↦ W(-t i f) = e^{-itΦ(f)}`. -/
noncomputable def fieldGroup (f : 𝓗) : UnitaryGroup (Fock 𝓗) where
  U t := weyl (((-t : ℝ) * Complex.I) • f)
  add_apply s t ψ := by
    have h : (⟪(((-s : ℝ) : ℂ) * Complex.I) • f, (((-t : ℝ) : ℂ) * Complex.I) • f⟫_ℂ).im = 0 := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp [pow_two]
    rw [weyl_weyl, h, ← add_smul, ← add_mul, ← Complex.ofReal_add, ← neg_add]
    simp
  continuous_apply ψ := (continuous_weyl ψ).comp (by fun_prop)

/-- The **field operator** `Φ(f)`: the self-adjoint generator of `t ↦ W(t i f)`. -/
noncomputable def fieldObservable (f : 𝓗) : UnboundedObservable (Fock 𝓗) :=
  ⟨(fieldGroup f).generator, (fieldGroup f).isSelfAdjoint_generator⟩

theorem hasDerivAt_fieldGroup_expVec (f g : 𝓗) :
    HasDerivAt (fun t => (fieldGroup f).U t (expVec g)) (-(Complex.I • fieldExp f g)) 0 := by
  have h := hasDerivAt_weyl_expVec f g
  rw [← neg_zero] at h
  exact (h.scomp 0 (hasDerivAt_neg (0 : ℝ))).congr_deriv (neg_one_smul ℝ _)

/-- Exponential vectors are in the domain of the field operator. -/
theorem expVec_mem_domain_fieldObservable (f g : 𝓗) :
    expVec g ∈ (fieldObservable f).1.domain :=
  (hasDerivAt_fieldGroup_expVec f g).differentiableAt

/-- The field operator on exponential vectors: `Φ(f) e(g) = a(f) e(g) + a†(f) e(g)`. -/
theorem fieldObservable_expVec (f g : 𝓗) :
    (fieldObservable f).1 ⟨expVec g, expVec_mem_domain_fieldObservable f g⟩ = fieldExp f g := by
  change Complex.I • deriv (fun t => (fieldGroup f).U t (expVec g)) 0 = _
  rw [(hasDerivAt_fieldGroup_expVec f g).deriv, smul_neg, smul_smul, Complex.I_mul_I,
    neg_one_smul, neg_neg]

end PhysicsMath.QuantumFieldTheory.FockSpace
