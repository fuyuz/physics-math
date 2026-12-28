module

public import PhysicsMath.CondensedMatter.QuantumHall.Basic

/-!
# Ladder operators and the guiding centre

On the smooth functions of the plane, which all the operators map to themselves, the commutator
`[π_x, π_y] = iħqB` says that `a = (π_x + i π_y)/√(2ħqB)` and `a† = (π_x - i π_y)/√(2ħqB)` are
ladder operators, `[a, a†] = 1`, and `H = π²/2m = ħω_c (a†a + 1/2)`. The guiding centre
`R = (x + π_y/qB, y - π_x/qB)`, the centre of the classical cyclotron orbit, commutes with `π` and
so with `H`, and its two components do not commute: `[R_x, R_y] = -iħ/qB`. So `b = (R_x - i R_y)/
√2ℓ` and `b†` are a second pair of ladder operators, which commutes with the first. All of this
holds for every smooth vector potential of the uniform field. That `a†` is the adjoint of `a`
needs a space of functions with an inner product: see `Spectrum.lean` and `Torus.lean`.

## Physical assumptions
Those of `Basic.lean`.

## Main definitions
- `smoothFns`: the smooth functions
- `πx`, `πy`, `hamiltonian`, `lower`, `raise`, `centreX`, `centreY`, `centreLower`,
  `centreRaise`

## Main results
- `πx_πy`: `[π_x, π_y] = iħqB`
- `lower_raise`: `[a, a†] = 1`; `hamiltonian_eq`: `H = ħω_c (a†a + 1/2)`
- `πx_centreX`, …: the guiding centre commutes with the kinetic momenta
- `centre_commutator`: `[R_x, R_y] = -iħ/(qB)`; `centreLower_centreRaise`: `[b, b†] = 1`

## References
- L. Landau, *Diamagnetismus der Metalle*, Z. Phys. **64**, 629 (1930)
-/

@[expose] public section

open Complex
open scoped ContDiff

namespace PhysicsMath.CondensedMatter.QuantumHall

/-- The smooth complex functions of the plane. -/
def smoothFns : Submodule ℂ (ℝ × ℝ → ℂ) where
  carrier := {ψ | ContDiff ℝ ∞ ψ}
  add_mem' {f g} hf hg := (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  zero_mem' := show ContDiff ℝ ∞ fun _ : ℝ × ℝ => (0 : ℂ) from contDiff_const
  smul_mem' c f hf := (show ContDiff ℝ ∞ f from hf).const_smul c

theorem mem_smoothFns {ψ : ℝ × ℝ → ℂ} : ψ ∈ smoothFns ↔ ContDiff ℝ ∞ ψ := Iff.rfl

theorem smoothFns.contDiff (ψ : smoothFns) : ContDiff ℝ ∞ (ψ : ℝ × ℝ → ℂ) :=
  mem_smoothFns.1 ψ.2

theorem smoothFns.differentiable (ψ : smoothFns) : Differentiable ℝ (ψ : ℝ × ℝ → ℂ) :=
  (smoothFns.contDiff ψ).differentiable (by simp)

/-- A partial derivative of a smooth function is smooth. -/
theorem contDiff_fderiv_apply_const {ψ : ℝ × ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ fun r => fderiv ℝ ψ r v :=
  ((contDiff_infty_iff_fderiv.1 hψ).2).clm_apply contDiff_const

/-- The derivative in the direction `v`, as an operator on the smooth functions. -/
noncomputable def derivEnd (v : ℝ × ℝ) : Module.End ℂ smoothFns where
  toFun ψ := ⟨fun r => fderiv ℝ ψ.1 r v,
    mem_smoothFns.2 (contDiff_fderiv_apply_const (smoothFns.contDiff ψ) v)⟩
  map_add' f g := Subtype.ext <| funext fun r => by
    change fderiv ℝ (f.1 + g.1) r v = _
    rw [fderiv_add (smoothFns.differentiable f r) (smoothFns.differentiable g r)]
    rfl
  map_smul' c f := Subtype.ext <| funext fun r => by
    change fderiv ℝ (c • f.1) r v = _
    rw [fderiv_const_smul (smoothFns.differentiable f r)]
    rfl

/-- Multiplication by a smooth real function. -/
noncomputable def mulEnd (g : ℝ × ℝ → ℝ) (hg : ContDiff ℝ ∞ g) : Module.End ℂ smoothFns where
  toFun ψ := ⟨fun r => (g r : ℂ) * ψ.1 r,
    mem_smoothFns.2 ((ofRealCLM.contDiff.comp hg).mul (smoothFns.contDiff ψ))⟩
  map_add' _ _ := Subtype.ext <| funext fun _ => mul_add _ _ _
  map_smul' _ _ := Subtype.ext <| funext fun _ => mul_left_comm _ _ _

theorem mulEnd_apply {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (ψ : smoothFns) (r : ℝ × ℝ) :
    (mulEnd g hg ψ).1 r = (g r : ℂ) * ψ.1 r := rfl

variable (p : ChargedParticle) (A : VectorPotential p)

/-- `π_x` on the smooth functions. -/
noncomputable def πx : Module.End ℂ smoothFns :=
  (-(I * p.hbar)) • derivEnd (1, 0)
    - (p.charge : ℂ) • mulEnd (fun r => (A.toFun r).1) A.smooth.fst

/-- `π_y` on the smooth functions. -/
noncomputable def πy : Module.End ℂ smoothFns :=
  (-(I * p.hbar)) • derivEnd (0, 1)
    - (p.charge : ℂ) • mulEnd (fun r => (A.toFun r).2) A.smooth.snd

theorem πx_apply (ψ : smoothFns) : (πx p A ψ).1 = kineticX p A.toFun ψ.1 := by
  funext r
  change -(I * p.hbar) * fderiv ℝ ψ.1 r (1, 0) - (p.charge : ℂ) * (((A.toFun r).1 : ℂ) * ψ.1 r) = _
  rw [kineticX, partialX]
  push_cast
  ring

theorem πy_apply (ψ : smoothFns) : (πy p A ψ).1 = kineticY p A.toFun ψ.1 := by
  funext r
  change -(I * p.hbar) * fderiv ℝ ψ.1 r (0, 1) - (p.charge : ℂ) * (((A.toFun r).2 : ℂ) * ψ.1 r) = _
  rw [kineticY, partialY]
  push_cast
  ring

/-- **The kinetic momenta do not commute**: `[π_x, π_y] = iħqB`. -/
theorem πx_πy (ψ : smoothFns) :
    πx p A (πy p A ψ) - πy p A (πx p A ψ) = (I * p.hbar * p.charge * p.field) • ψ := by
  refine Subtype.ext (funext fun r => ?_)
  change (πx p A (πy p A ψ)).1 r - (πy p A (πx p A ψ)).1 r = _ * ψ.1 r
  rw [πx_apply, πy_apply, πy_apply, πx_apply,
    kinetic_commutator p (A.smooth.differentiable (by simp) r)
      ((smoothFns.contDiff ψ).of_le (WithTop.coe_le_coe.2 le_top)), A.curl_eq]

/-- The **Hamiltonian** `π²/2m`. -/
noncomputable def hamiltonian : Module.End ℂ smoothFns :=
  (2 * p.mass : ℂ)⁻¹ • (πx p A * πx p A + πy p A * πy p A)

theorem hamiltonian_apply (ψ : smoothFns) :
    (hamiltonian p A ψ).1 = hamiltonianAt p A.toFun ψ.1 := by
  funext r
  change (2 * p.mass : ℂ)⁻¹ * ((πx p A (πx p A ψ)).1 r + (πy p A (πy p A ψ)).1 r) = _
  rw [πx_apply, πx_apply, πy_apply, πy_apply, hamiltonianAt, inv_mul_eq_div]

/-- The normalization `1/√(2ħqB)` of the ladder operators. -/
noncomputable def ladderScale : ℂ := (Real.sqrt (2 * p.hbar * p.charge * p.field) : ℂ)⁻¹

theorem ladderScale_sq : ladderScale p ^ 2 * (2 * p.hbar * p.charge * p.field) = 1 := by
  have h : 0 < 2 * p.hbar * p.charge * p.field := by
    have := mul_pos (mul_pos two_pos p.hbar_pos) p.charge_field_pos
    linear_combination this
  have h2 : (Real.sqrt (2 * p.hbar * p.charge * p.field) : ℂ) ^ 2
      = 2 * p.hbar * p.charge * p.field := by
    rw [← ofReal_pow, Real.sq_sqrt h.le]
    push_cast
    ring
  rw [ladderScale, inv_pow, h2, inv_mul_cancel₀]
  exact_mod_cast h.ne'

/-- The **lowering operator** `a = (π_x + i π_y)/√(2ħqB)`. -/
noncomputable def lower : Module.End ℂ smoothFns := ladderScale p • (πx p A + I • πy p A)

/-- The **raising operator** `a† = (π_x - i π_y)/√(2ħqB)`. -/
noncomputable def raise : Module.End ℂ smoothFns := ladderScale p • (πx p A - I • πy p A)

/-- **The ladder operators**: `[a, a†] = 1`. -/
theorem lower_raise (ψ : smoothFns) :
    lower p A (raise p A ψ) - raise p A (lower p A ψ) = ψ := by
  have h := sub_eq_iff_eq_add.1 (πx_πy p A ψ)
  simp only [lower, raise, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
    map_smul, map_add, map_sub, h]
  match_scalars <;> ring_nf
  rw [I_sq]
  linear_combination ladderScale_sq p

/-- **The Hamiltonian** is `ħω_c (a†a + 1/2)`. -/
theorem hamiltonian_eq (ψ : smoothFns) :
    hamiltonian p A ψ = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ)
      • (raise p A (lower p A ψ) + (1 / 2 : ℂ) • ψ) := by
  have h := sub_eq_iff_eq_add.1 (πx_πy p A ψ)
  have hm : (p.mass : ℂ) ≠ 0 := ofReal_ne_zero.2 p.mass_pos.ne'
  have hh : (p.hbar : ℂ) ≠ 0 := ofReal_ne_zero.2 p.hbar_pos.ne'
  have hq : (p.charge : ℂ) ≠ 0 := ofReal_ne_zero.2 p.charge_ne_zero
  have hB : (p.field : ℂ) ≠ 0 := ofReal_ne_zero.2 p.field_ne_zero
  have hs : ladderScale p ^ 2 = (2 * p.hbar * p.charge * p.field : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left (ladderScale_sq p)
  simp only [hamiltonian, lower, raise, ChargedParticle.cyclotronFreq, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, mul_apply_eq_comp, map_smul, map_add, h]
  match_scalars <;> ring_nf <;> simp only [hs, I_sq] <;>
    field_simp
  ring

/-! ### The guiding centre -/

/-- The first coordinate of the **guiding centre**, `R_x = x + π_y/qB`. -/
noncomputable def centreX : Module.End ℂ smoothFns :=
  mulEnd Prod.fst contDiff_fst + (p.charge * p.field : ℂ)⁻¹ • πy p A

/-- The second coordinate of the **guiding centre**, `R_y = y - π_x/qB`. -/
noncomputable def centreY : Module.End ℂ smoothFns :=
  mulEnd Prod.snd contDiff_snd - (p.charge * p.field : ℂ)⁻¹ • πx p A

private theorem derivEnd_mulEnd {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (v : ℝ × ℝ) {c : ℝ}
    (hc : ∀ r, fderiv ℝ g r v = c) (ψ : smoothFns) :
    derivEnd v (mulEnd g hg ψ) = mulEnd g hg (derivEnd v ψ) + (c : ℂ) • ψ := by
  refine Subtype.ext (funext fun r => ?_)
  have h : HasFDerivAt (fun x => (g x : ℂ) * ψ.1 x)
      ((g r : ℂ) • fderiv ℝ ψ.1 r + ψ.1 r • ofRealCLM.comp (fderiv ℝ g r)) r :=
    (ofRealCLM.hasFDerivAt.comp r (hg.differentiable (by simp) r).hasFDerivAt).mul
      (smoothFns.differentiable ψ r).hasFDerivAt
  change fderiv ℝ (fun x => (g x : ℂ) * ψ.1 x) r v
    = (g r : ℂ) * fderiv ℝ ψ.1 r v + (c : ℂ) * ψ.1 r
  rw [h.fderiv]
  simp [hc, mul_comm]

private theorem fderiv_fst_apply (v r : ℝ × ℝ) : fderiv ℝ Prod.fst r v = v.1 := by
  rw [hasFDerivAt_fst.fderiv, ContinuousLinearMap.coe_fst']

private theorem fderiv_snd_apply (v r : ℝ × ℝ) : fderiv ℝ Prod.snd r v = v.2 := by
  rw [hasFDerivAt_snd.fderiv, ContinuousLinearMap.coe_snd']

private theorem mulEnd_comm {f g : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ψ : smoothFns) : mulEnd f hf (mulEnd g hg ψ) = mulEnd g hg (mulEnd f hf ψ) :=
  Subtype.ext (funext fun _ => mul_left_comm _ _ _)

private theorem πx_mul {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ}
    (hc : ∀ r, fderiv ℝ g r (1, 0) = c) (ψ : smoothFns) :
    πx p A (mulEnd g hg ψ) = mulEnd g hg (πx p A ψ) + (-(I * p.hbar) * (c : ℂ)) • ψ := by
  simp only [πx, LinearMap.sub_apply, LinearMap.smul_apply, derivEnd_mulEnd hg _ hc, map_sub,
    map_smul, mulEnd_comm _ hg]
  module

private theorem πy_mul {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ}
    (hc : ∀ r, fderiv ℝ g r (0, 1) = c) (ψ : smoothFns) :
    πy p A (mulEnd g hg ψ) = mulEnd g hg (πy p A ψ) + (-(I * p.hbar) * (c : ℂ)) • ψ := by
  simp only [πy, LinearMap.sub_apply, LinearMap.smul_apply, derivEnd_mulEnd hg _ hc, map_sub,
    map_smul, mulEnd_comm _ hg]
  module

/-- `[π_x, x] = -iħ`. -/
theorem πx_mul_fst (ψ : smoothFns) :
    πx p A (mulEnd Prod.fst contDiff_fst ψ)
      = mulEnd Prod.fst contDiff_fst (πx p A ψ) + (-(I * p.hbar)) • ψ := by
  rw [πx_mul p A contDiff_fst (c := 1) (fderiv_fst_apply _), ofReal_one, mul_one]

/-- `[π_x, y] = 0`. -/
theorem πx_mul_snd (ψ : smoothFns) :
    πx p A (mulEnd Prod.snd contDiff_snd ψ) = mulEnd Prod.snd contDiff_snd (πx p A ψ) := by
  rw [πx_mul p A contDiff_snd (c := 0) (fderiv_snd_apply _), ofReal_zero, mul_zero, zero_smul,
    add_zero]

/-- `[π_y, x] = 0`. -/
theorem πy_mul_fst (ψ : smoothFns) :
    πy p A (mulEnd Prod.fst contDiff_fst ψ) = mulEnd Prod.fst contDiff_fst (πy p A ψ) := by
  rw [πy_mul p A contDiff_fst (c := 0) (fderiv_fst_apply _), ofReal_zero, mul_zero, zero_smul,
    add_zero]

/-- `[π_y, y] = -iħ`. -/
theorem πy_mul_snd (ψ : smoothFns) :
    πy p A (mulEnd Prod.snd contDiff_snd ψ)
      = mulEnd Prod.snd contDiff_snd (πy p A ψ) + (-(I * p.hbar)) • ψ := by
  rw [πy_mul p A contDiff_snd (c := 1) (fderiv_snd_apply _), ofReal_one, mul_one]

private theorem charge_field_ne_zero : (p.charge * p.field : ℂ) ≠ 0 := by
  exact_mod_cast p.charge_field_pos.ne'

/-- `[π_x, R_x] = 0`. -/
theorem πx_centreX (ψ : smoothFns) : πx p A (centreX p A ψ) = centreX p A (πx p A ψ) := by
  have h := sub_eq_iff_eq_add.1 (πx_πy p A ψ)
  have hq : (p.charge : ℂ) ≠ 0 := ofReal_ne_zero.2 p.charge_ne_zero
  have hB : (p.field : ℂ) ≠ 0 := ofReal_ne_zero.2 p.field_ne_zero
  simp only [centreX, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, πx_mul_fst, h]
  match_scalars <;> field_simp
  ring

/-- `[π_y, R_x] = 0`. -/
theorem πy_centreX (ψ : smoothFns) : πy p A (centreX p A ψ) = centreX p A (πy p A ψ) := by
  simp only [centreX, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, πy_mul_fst]

/-- `[π_x, R_y] = 0`. -/
theorem πx_centreY (ψ : smoothFns) : πx p A (centreY p A ψ) = centreY p A (πx p A ψ) := by
  simp only [centreY, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, πx_mul_snd]

/-- `[π_y, R_y] = 0`. -/
theorem πy_centreY (ψ : smoothFns) : πy p A (centreY p A ψ) = centreY p A (πy p A ψ) := by
  have h := sub_eq_iff_eq_add.1 (πx_πy p A ψ)
  have hq : (p.charge : ℂ) ≠ 0 := ofReal_ne_zero.2 p.charge_ne_zero
  have hB : (p.field : ℂ) ≠ 0 := ofReal_ne_zero.2 p.field_ne_zero
  simp only [centreY, LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, πy_mul_snd, h]
  match_scalars <;> field_simp

/-- **The components of the guiding centre do not commute**: `[R_x, R_y] = -iħ/(qB)`. -/
theorem centre_commutator (ψ : smoothFns) :
    centreX p A (centreY p A ψ) - centreY p A (centreX p A ψ)
      = (-(I * p.hbar) / (p.charge * p.field)) • ψ := by
  have h := sub_eq_iff_eq_add.1 (πx_πy p A ψ)
  have hq := charge_field_ne_zero p
  have hq' : (p.charge : ℂ) ≠ 0 := left_ne_zero_of_mul hq
  have hB : (p.field : ℂ) ≠ 0 := right_ne_zero_of_mul hq
  simp only [centreX, centreY, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    map_add, map_sub, map_smul, πx_mul_fst, πy_mul_snd, h,
    mulEnd_comm contDiff_snd contDiff_fst]
  match_scalars <;> field_simp <;> ring

/-- The normalization `1/(√2 ℓ)` of the ladder operators of the guiding centre. -/
noncomputable def centreScale : ℂ := (Real.sqrt 2 * p.magneticLength : ℂ)⁻¹

theorem centreScale_sq : centreScale p ^ 2 = (p.charge * p.field : ℂ) / (2 * p.hbar) := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]
  have hl : (p.magneticLength : ℂ) ^ 2 = p.hbar / (p.charge * p.field) := by
    exact_mod_cast p.magneticLength_sq
  rw [centreScale, inv_pow, mul_pow, h2, hl, mul_div_assoc', inv_div]

/-- The lowering operator of the guiding centre, `b = (R_x - i R_y)/(√2 ℓ)`. -/
noncomputable def centreLower : Module.End ℂ smoothFns :=
  centreScale p • (centreX p A - I • centreY p A)

/-- The raising operator of the guiding centre, `b† = (R_x + i R_y)/(√2 ℓ)`. -/
noncomputable def centreRaise : Module.End ℂ smoothFns :=
  centreScale p • (centreX p A + I • centreY p A)

/-- `[b, b†] = 1`. -/
theorem centreLower_centreRaise (ψ : smoothFns) :
    centreLower p A (centreRaise p A ψ) - centreRaise p A (centreLower p A ψ) = ψ := by
  have h := sub_eq_iff_eq_add.1 (centre_commutator p A ψ)
  have hq := charge_field_ne_zero p
  have hq' : (p.charge : ℂ) ≠ 0 := left_ne_zero_of_mul hq
  have hB : (p.field : ℂ) ≠ 0 := right_ne_zero_of_mul hq
  have hh : (p.hbar : ℂ) ≠ 0 := ofReal_ne_zero.2 p.hbar_pos.ne'
  simp only [centreLower, centreRaise, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, map_smul, map_add, map_sub, h]
  match_scalars <;> ring_nf
  rw [centreScale_sq, I_sq]
  field_simp

/-- The two pairs of ladder operators commute: `b` with `a`. -/
theorem commute_centreLower_lower : Commute (centreLower p A) (lower p A) := by
  refine LinearMap.ext fun ψ => ?_
  simp only [mul_apply_eq_comp, centreLower, lower, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, map_smul, map_add, map_sub, πx_centreX, πx_centreY, πy_centreX,
    πy_centreY]
  module

/-- `b†` commutes with `a†`. -/
theorem commute_centreRaise_raise : Commute (centreRaise p A) (raise p A) := by
  refine LinearMap.ext fun ψ => ?_
  simp only [mul_apply_eq_comp, centreRaise, raise, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.sub_apply, map_smul, map_add, map_sub, πx_centreX, πx_centreY, πy_centreX,
    πy_centreY]
  module

/-- `b†` commutes with `a`. -/
theorem commute_centreRaise_lower : Commute (centreRaise p A) (lower p A) := by
  refine LinearMap.ext fun ψ => ?_
  simp only [mul_apply_eq_comp, centreRaise, lower, LinearMap.smul_apply, LinearMap.add_apply,
    map_smul, map_add, πx_centreX, πx_centreY, πy_centreX, πy_centreY]
  module

/-- `b` commutes with `a†`. -/
theorem commute_centreLower_raise : Commute (centreLower p A) (raise p A) := by
  refine LinearMap.ext fun ψ => ?_
  simp only [mul_apply_eq_comp, centreLower, raise, LinearMap.smul_apply, LinearMap.sub_apply,
    map_smul, map_sub, πx_centreX, πx_centreY, πy_centreX, πy_centreY]
  module

end PhysicsMath.CondensedMatter.QuantumHall
