module

public import PhysicsMath.CondensedMatter.ChernInsulators.Examples.QiWuZhang
public import PhysicsMath.CondensedMatter.TopologicalChains.EdgeStates

/-!
# Edge states of the Qi–Wu–Zhang model on a half plane

The model on the half plane `n ≥ 1` with momentum `k` along the edge is a chain: on
`ℓ²(ℕ; ℂ²)`, with `M = m - cos k` and `R = -σ_z/2 + σ_x/(2i)`,
`(Hψ)_n = (sin k σ_y + M σ_z) ψ_n + R ψ_{n+1} + R† ψ_{n-1}`, where `ψ_{-1} = 0` (the first cell
of the half plane has the index `0` here). For `|M| < 1` there is an **edge state**
`ψ_n = Mⁿ (1, -i)` of energy `-sin k`, and no other state of energy in the window
`E² < sin² k + (1 - |M|)²`; for `|M| > 1` there is none. The proof rewrites `H` as a
Su–Schrieffer–Heeger chain plus a staggered energy.

## Physical assumptions
Non-interacting electrons in a clean half plane with a straight edge. The Hamiltonian is an input
that describes the system.

## Main definitions
- `onSite`, `edgeHop`: the matrices of the chain
- `edgeHamiltonian m k`, `edgeState m k`

## Main results
- `fromChiral_toChiral`, `inner_fromChiral`: the unitary equivalence with that chain
- `edgeHamiltonian_apply`, `bulkHamiltonian_eq`: it is the half plane version of the bulk model
- `isSelfAdjoint_edgeHamiltonian`
- `edgeHamiltonian_edgeState`: the edge state has the energy `-sin k`
- `eq_smul_edgeState_of_energy_lt`: it is the only state in the window
- `exists_zeroEnergy_iff`, `exists_zeroEnergy_iff_of_mem`: the edge states cross zero energy once
  for `0 < |m| < 2`, never for `|m| > 2`
- `bulk_edge_correspondence`: **the velocity at the crossing is minus the Chern number**

## Not covered
Edges in other directions, rough or disordered edges, the general bulk–edge correspondence,
interactions.

## References
- X.-L. Qi, Y.-S. Wu, S.-C. Zhang, *Topological quantization of the spin Hall effect in
  two-dimensional paramagnetic semiconductors*, Phys. Rev. B **74**, 085308 (2006)
- B. A. Bernevig, T. L. Hughes, S.-C. Zhang, Science **314**, 1757 (2006)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpinHall

open Matrix Complex Set
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.CondensedMatter.ChernInsulators
open PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.ChernInsulators.QiWuZhang (d)
open scoped Real ComplexConjugate InnerProductSpace

/-- The matrix `sin k σ_y + (m - cos k) σ_z` on each cell. -/
noncomputable def onSite (m k : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.sin k : ℂ) • pauliSigma 1 + ((m - Real.cos k : ℝ) : ℂ) • pauliSigma 2

/-- The hopping matrix `R = -σ_z/2 + σ_x/(2i)`. -/
noncomputable def edgeHop : Matrix (Fin 2) (Fin 2) ℂ :=
  (-(1 / 2) : ℂ) • pauliSigma 2 + (1 / (2 * I)) • pauliSigma 0

/-- The amplitudes in the cell `n`. -/
noncomputable def spinor (x : ChainSpace) (n : ℕ) : Fin 2 → ℂ := ![x.fst n, x.snd n]

/-- `1/√2`. -/
noncomputable def invSqrtTwo : ℂ := ((√2)⁻¹ : ℝ)

private theorem invSqrtTwo_mul_self : invSqrtTwo * invSqrtTwo = 1 / 2 := by
  rw [invSqrtTwo, ← ofReal_mul, ← mul_inv, Real.mul_self_sqrt zero_le_two]
  push_cast
  ring

/-- The change to the eigenbasis of `σ_y`. -/
noncomputable def toChiral : ChainSpace →L[ℂ] ChainSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Seq Seq).symm.toContinuousLinearMap.comp
    ((invSqrtTwo • (WithLp.fstL 2 ℂ Seq Seq + I • WithLp.sndL 2 ℂ Seq Seq)).prod
      (invSqrtTwo • (WithLp.fstL 2 ℂ Seq Seq - I • WithLp.sndL 2 ℂ Seq Seq)))

/-- The change back. -/
noncomputable def fromChiral : ChainSpace →L[ℂ] ChainSpace :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ Seq Seq).symm.toContinuousLinearMap.comp
    ((invSqrtTwo • (WithLp.fstL 2 ℂ Seq Seq + WithLp.sndL 2 ℂ Seq Seq)).prod
      ((invSqrtTwo * I) • (WithLp.sndL 2 ℂ Seq Seq - WithLp.fstL 2 ℂ Seq Seq)))

private theorem toChiral_fst (x : ChainSpace) :
    (toChiral x).fst = invSqrtTwo • (x.fst + I • x.snd) := rfl

private theorem toChiral_snd (x : ChainSpace) :
    (toChiral x).snd = invSqrtTwo • (x.fst - I • x.snd) := rfl

private theorem fromChiral_fst (y : ChainSpace) :
    (fromChiral y).fst = invSqrtTwo • (y.fst + y.snd) := rfl

private theorem fromChiral_snd (y : ChainSpace) :
    (fromChiral y).snd = (invSqrtTwo * I) • (y.snd - y.fst) := rfl

/-- The two changes of basis are inverse to each other. -/
theorem fromChiral_toChiral (x : ChainSpace) : fromChiral (toChiral x) = x := by
  refine chainSpace_ext (lp.ext (funext fun n => ?_)) (lp.ext (funext fun n => ?_))
  · simp only [fromChiral_fst, toChiral_fst, toChiral_snd, FunLike.coe_smul, FunLike.coe_add,
      FunLike.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (2 * x.fst n) * invSqrtTwo_mul_self
  · simp only [fromChiral_snd, toChiral_fst, toChiral_snd, FunLike.coe_smul, FunLike.coe_add,
      FunLike.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (-2 * I * I * x.snd n) * invSqrtTwo_mul_self - x.snd n * I_mul_I

/-- The two changes of basis are inverse to each other. -/
theorem toChiral_fromChiral (y : ChainSpace) : toChiral (fromChiral y) = y := by
  refine chainSpace_ext (lp.ext (funext fun n => ?_)) (lp.ext (funext fun n => ?_))
  · simp only [toChiral_fst, fromChiral_fst, fromChiral_snd, FunLike.coe_smul, FunLike.coe_add,
      FunLike.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (2 * y.fst n) * invSqrtTwo_mul_self
      + (invSqrtTwo * invSqrtTwo * (y.snd n - y.fst n)) * I_mul_I
  · simp only [toChiral_snd, fromChiral_fst, fromChiral_snd, FunLike.coe_smul, FunLike.coe_add,
      FunLike.coe_sub, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (2 * y.snd n) * invSqrtTwo_mul_self
      - (invSqrtTwo * invSqrtTwo * (y.snd n - y.fst n)) * I_mul_I

/-- The change of basis is unitary: its inverse is its adjoint. -/
theorem inner_fromChiral (y x : ChainSpace) :
    ⟪fromChiral y, x⟫_ℂ = ⟪y, toChiral x⟫_ℂ := by
  have hc : conj invSqrtTwo = invSqrtTwo := conj_ofReal _
  simp only [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, fromChiral_fst,
    fromChiral_snd, toChiral_fst, toChiral_snd, inner_smul_left, inner_smul_right,
    inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, map_mul, conj_I, hc]
  ring

/-- The Su–Schrieffer–Heeger chain with a staggered energy that the model is equivalent to. -/
noncomputable def chiralHamiltonian (m k : ℝ) : ChainSpace →L[ℂ] ChainSpace :=
  halfHamiltonian (constHopping ((m - Real.cos k : ℝ) : ℂ)) (constHopping (-1))
    - (Real.sin k : ℂ) • sublatticeSign

/-- The **Hamiltonian of the half plane** at the momentum `k` along the edge. -/
noncomputable def edgeHamiltonian (m k : ℝ) : ChainSpace →L[ℂ] ChainSpace :=
  fromChiral.comp ((chiralHamiltonian m k).comp toChiral)

/-- **The recursion of the chain**: `(Hψ)_n = (sin k σ_y + M σ_z) ψ_n + R ψ_{n+1} + R† ψ_{n-1}`,
with `ψ_{-1} = 0`. -/
theorem edgeHamiltonian_apply (m k : ℝ) (x : ChainSpace) (n : ℕ) :
    spinor (edgeHamiltonian m k x) n = onSite m k *ᵥ spinor x n + edgeHop *ᵥ spinor x (n + 1)
      + edgeHopᴴ *ᵥ (if n = 0 then 0 else spinor x (n - 1)) := by
  have hR : edgeHop = !![-(1 / 2), -(I / 2); -(I / 2), 1 / 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [edgeHop, pauliSigma, inv_I] <;> ring
  have hRa : edgeHopᴴ = !![-(1 / 2), I / 2; I / 2, 1 / 2] := by
    rw [hR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply, neg_div]
  have hO : onSite m k = !![((m - Real.cos k : ℝ) : ℂ), -(I * Real.sin k);
      I * Real.sin k, -((m - Real.cos k : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [onSite, pauliSigma, mul_comm]
  rw [hRa, hR, hO]
  set M : ℂ := ((m - Real.cos k : ℝ) : ℂ) with hM
  set s : ℂ := (Real.sin k : ℂ) with hs
  have hconj : conj M = M := conj_ofReal _
  set y := toChiral x with hy
  have ha : ∀ j, y.fst j = invSqrtTwo * (x.fst j + I * x.snd j) := fun j => rfl
  have hb : ∀ j, y.snd j = invSqrtTwo * (x.fst j - I * x.snd j) := fun j => rfl
  have h1 : ∀ j, (edgeHamiltonian m k x).fst j
      = invSqrtTwo * ((chiralHamiltonian m k y).fst j + (chiralHamiltonian m k y).snd j) :=
    fun j => rfl
  have h2 : ∀ j, (edgeHamiltonian m k x).snd j
      = invSqrtTwo * I * ((chiralHamiltonian m k y).snd j - (chiralHamiltonian m k y).fst j) :=
    fun j => rfl
  have hq : ∀ j, (chiralHamiltonian m k y).snd j
      = M * y.fst j - y.fst (j + 1) + s * y.snd j := by
    intro j
    have h : (chiralHamiltonian m k y).snd j
        = (halfHamiltonian (constHopping M) (constHopping (-1)) y).snd j - s * -(y.snd j) := rfl
    have h' : (halfHamiltonian (constHopping M) (constHopping (-1)) y).snd j
        = conj M * y.fst j + conj (-1) * y.fst (j + 1) := rfl
    rw [h, h', hconj, map_neg, map_one]
    ring
  have hp : ∀ j, (chiralHamiltonian m k y).fst j
      = (halfHamiltonian (constHopping M) (constHopping (-1)) y).fst j - s * y.fst j :=
    fun j => rfl
  have hp0 : (chiralHamiltonian m k y).fst 0 = M * y.snd 0 - s * y.fst 0 := by
    rw [hp, halfHamiltonian_apply_A_zero]
    rfl
  have hps : ∀ j, (chiralHamiltonian m k y).fst (j + 1)
      = M * y.snd (j + 1) - y.snd j - s * y.fst (j + 1) := by
    intro j
    rw [hp, halfHamiltonian_apply_A_succ]
    change M * y.snd (j + 1) + -1 * y.snd j - _ = _
    ring
  have h2c : invSqrtTwo ^ 2 = 1 / 2 := by rw [sq, invSqrtTwo_mul_self]
  cases n with
  | zero =>
    ext i
    fin_cases i <;>
      simp only [spinor, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one, h1, h2, hp0,
        hq, ha, hb, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        cons_val_fin_one, ite_true, Pi.zero_apply, mul_zero, add_zero] <;>
      ring_nf <;> simp only [h2c, I_sq] <;> ring
  | succ n =>
    ext i
    fin_cases i <;>
      simp only [spinor, Fin.zero_eta, Fin.mk_one, cons_val_zero, cons_val_one, h1, h2, hps,
        hq, ha, hb, Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
        cons_val_fin_one, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] <;>
      ring_nf <;> simp only [h2c, I_sq] <;> ring

/-- **The bulk of the chain is the Qi–Wu–Zhang model**: on a plane wave `e^{iqn}` the chain acts
as `d(q, k) · σ`. -/
theorem bulkHamiltonian_eq (m q k : ℝ) :
    onSite m k + exp (q * I) • edgeHop + exp (-(q * I)) • edgeHopᴴ
      = twoBandHamiltonian (d m) (q, k) := by
  have h1 : exp (q * I) = Real.cos q + Real.sin q * I := by
    rw [exp_mul_I, ofReal_cos, ofReal_sin]
  have h2 : exp (-(q * I)) = Real.cos q - Real.sin q * I := by
    rw [← neg_mul, exp_mul_I, Complex.cos_neg, Complex.sin_neg, neg_mul, ← sub_eq_add_neg,
      ofReal_cos, ofReal_sin]
  rw [h1, h2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [onSite, edgeHop, pauliSigma, twoBandHamiltonian, pauliVector, d, conjTranspose_apply,
      inv_I] <;>
    ring_nf <;> simp only [I_sq] <;> ring

/-- **The Hamiltonian is self-adjoint.** -/
theorem isSelfAdjoint_edgeHamiltonian (m k : ℝ) : IsSelfAdjoint (edgeHamiltonian m k) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have hΓ : (sublatticeSign : ChainSpace →L[ℂ] ChainSpace).toLinearMap.IsSymmetric := fun u v => by
    simp only [ContinuousLinearMap.coe_coe, WithLp.prod_inner_apply, WithLp.ofLp_fst,
      WithLp.ofLp_snd, sublatticeSign_fst, sublatticeSign_snd, inner_neg_left, inner_neg_right]
  have h : (chiralHamiltonian m k).toLinearMap.IsSymmetric :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1
      (isSelfAdjoint_halfHamiltonian _ _)).sub (hΓ.smul (conj_ofReal _))
  simp only [ContinuousLinearMap.coe_coe, edgeHamiltonian, ContinuousLinearMap.comp_apply]
  rw [inner_fromChiral, ← inner_conj_symm x, inner_fromChiral, inner_conj_symm]
  exact h _ _

/-- The sequence `Mⁿ` for `|M| < 1`, and `0` otherwise. -/
noncomputable def powerSeq (M : ℝ) : Seq :=
  if h : |M| < 1 then
    ⟨fun n => (M : ℂ) ^ n, memℓp_two_of_summable (by
      refine (summable_geometric_of_lt_one (sq_nonneg M)
        (by rwa [sq_lt_one_iff_abs_lt_one])).congr fun n => ?_
      rw [norm_pow, norm_real, Real.norm_eq_abs, ← pow_mul, ← pow_mul |M|, mul_comm n 2, 
        pow_mul |M|,
        sq_abs,
        pow_mul])⟩
  else 0

private theorem powerSeq_apply {M : ℝ} (h : |M| < 1) (n : ℕ) : powerSeq M n = (M : ℂ) ^ n := by
  rw [powerSeq, dite_eq_left h]
  rfl

/-- The **edge state** `ψ_n = Mⁿ (1, -i)` with `M = m - cos k`; it is `0` unless `|M| < 1`. -/
noncomputable def edgeState (m k : ℝ) : ChainSpace :=
  WithLp.toLp 2 (powerSeq (m - Real.cos k), (-I) • powerSeq (m - Real.cos k))

theorem spinor_edgeState {m k : ℝ} (h : |m - Real.cos k| < 1) (n : ℕ) :
    spinor (edgeState m k) n = ((m - Real.cos k : ℝ) : ℂ) ^ n • ![1, -I] := by
  ext i
  fin_cases i <;> simp [spinor, edgeState, powerSeq_apply h, mul_comm]

theorem edgeState_ne_zero {m k : ℝ} (h : |m - Real.cos k| < 1) : edgeState m k ≠ 0 := by
  intro h0
  have : powerSeq (m - Real.cos k) 0 = 0 := by
    have h1 : powerSeq (m - Real.cos k) = 0 := congrArg (fun y : ChainSpace => y.fst) h0
    rw [h1]
    rfl
  rw [powerSeq_apply h, pow_zero] at this
  exact one_ne_zero this

private theorem blockT_powerSeq {M : ℝ} (h : |M| < 1) :
    blockT (constHopping (M : ℂ)) (constHopping (-1)) (powerSeq M) = 0 := by
  refine lp.ext (funext fun n => ?_)
  change conj (M : ℂ) * powerSeq M n + conj (-1) * powerSeq M (n + 1) = 0
  rw [powerSeq_apply h, powerSeq_apply h, conj_ofReal, map_neg, map_one, pow_succ]
  ring

/-- `H` is equivalent to the chain: eigenvectors correspond. -/
private theorem edgeHamiltonian_eq_smul_iff (m k : ℝ) (E : ℂ) (x : ChainSpace) :
    edgeHamiltonian m k x = E • x
      ↔ chiralHamiltonian m k (toChiral x) = E • toChiral x := by
  constructor
  · intro h
    have := congrArg toChiral h
    rwa [map_smul, edgeHamiltonian, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, toChiral_fromChiral] at this
  · intro h
    rw [edgeHamiltonian, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h,
      map_smul, fromChiral_toChiral]

/-- **The edge state has the energy `-sin k`.** -/
theorem edgeHamiltonian_edgeState {m k : ℝ} (h : |m - Real.cos k| < 1) :
    edgeHamiltonian m k (edgeState m k) = (-(Real.sin k) : ℂ) • edgeState m k := by
  rw [edgeHamiltonian_eq_smul_iff]
  set φ := powerSeq (m - Real.cos k) with hφ
  have hy : toChiral (edgeState m k) = WithLp.toLp 2 ((2 * invSqrtTwo) • φ, 0) := by
    refine chainSpace_ext ?_ ?_
    · change invSqrtTwo • (φ + I • (-I) • φ) = (2 * invSqrtTwo) • φ
      rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, ← two_smul ℂ φ, smul_smul, mul_comm]
    · change invSqrtTwo • (φ - I • (-I) • φ) = 0
      rw [smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, sub_self, smul_zero]
  rw [hy]
  refine chainSpace_ext ?_ ?_
  · change ContinuousLinearMap.adjoint (blockT _ _) 0 - (Real.sin k : ℂ) • (2 * invSqrtTwo) • φ
      = (-(Real.sin k) : ℂ) • (2 * invSqrtTwo) • φ
    rw [map_zero, zero_sub, neg_smul]
  · change blockT (constHopping ((m - Real.cos k : ℝ) : ℂ)) (constHopping (-1))
        ((2 * invSqrtTwo) • φ)
      - (Real.sin k : ℂ) • -(0 : Seq) = (-(Real.sin k) : ℂ) • (0 : Seq)
    rw [map_smul, hφ, blockT_powerSeq h, smul_zero, neg_zero, smul_zero, sub_zero, smul_zero]

/-- `‖T† b‖ ≥ |1 - |M|| ‖b‖`: the right shift is an isometry. -/
private theorem le_norm_adjoint_blockT (M : ℝ) (b : Seq) :
    |(|M| - 1)| * ‖b‖
      ≤ ‖ContinuousLinearMap.adjoint (blockT (constHopping (M : ℂ)) (constHopping (-1))) b‖ := by
  have hS : ‖shiftRight b‖ = ‖b‖ := by
    have h : ⟪shiftRight b, shiftRight b⟫_ℂ = ⟪b, b⟫_ℂ := by
      refine (ContinuousLinearMap.adjoint_inner_left shiftLeft (shiftRight b) b).trans ?_
      congr 1
      refine lp.ext (funext fun n => ?_)
      rw [shiftLeft_apply, shiftRight_eq]
      rfl
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  have e : ContinuousLinearMap.adjoint (blockT (constHopping (M : ℂ)) (constHopping (-1))) b
      = (M : ℂ) • b - shiftRight b := by
    have h1 : mulSeq (constHopping (M : ℂ)) b = (M : ℂ) • b := lp.ext (funext fun n => rfl)
    have h2 : mulSeq (constHopping (-1)) b = -b :=
      lp.ext (funext fun n => by
        change -1 * b n = -(b n)
        rw [neg_one_mul])
    rw [adjoint_blockT]
    change mulSeq (constHopping (M : ℂ)) b + shiftRight (mulSeq (constHopping (-1)) b) = _
    rw [h1, h2, map_neg, sub_eq_add_neg]
  have h := abs_norm_sub_norm_le ((M : ℂ) • b) (shiftRight b)
  rw [norm_smul, norm_real, Real.norm_eq_abs, hS, ← sub_one_mul, abs_mul,
    abs_of_nonneg (norm_nonneg b)] at h
  rwa [e]

/-- **The edge state is the only state near zero energy**: an eigenvector of an energy `E` with
`E² < sin² k + (1 - |M|)²` exists only if `|M| < 1`, has `E = -sin k` and is a multiple of the
edge state. -/
theorem eq_smul_edgeState_of_energy_lt {m k E : ℝ}
    (hE : E ^ 2 < Real.sin k ^ 2 + (1 - |m - Real.cos k|) ^ 2) {x : ChainSpace} (hx : x ≠ 0)
    (h : edgeHamiltonian m k x = (E : ℂ) • x) :
    |m - Real.cos k| < 1 ∧ E = -Real.sin k ∧ ∃ z : ℂ, x = z • edgeState m k := by
  rw [edgeHamiltonian_eq_smul_iff] at h
  set M := m - Real.cos k with hM
  set s := Real.sin k with hs
  set y := toChiral x with hy
  set T := blockT (constHopping (M : ℂ)) (constHopping (-1)) with hT
  have h1 : ContinuousLinearMap.adjoint T y.snd = ((E : ℂ) + s) • y.fst := by
    have h1 : ContinuousLinearMap.adjoint T y.snd - (s : ℂ) • y.fst = (E : ℂ) • y.fst :=
      congrArg (fun z : ChainSpace => z.fst) h
    rw [add_smul, ← h1, sub_add_cancel]
  have h2 : T y.fst = ((E : ℂ) - s) • y.snd := by
    have h2 : T y.fst - (s : ℂ) • -y.snd = (E : ℂ) • y.snd :=
      congrArg (fun z : ChainSpace => z.snd) h
    rw [sub_smul, ← h2, smul_neg, sub_neg_eq_add, add_sub_cancel_right]
  -- the component on the second sublattice vanishes
  have hb : y.snd = 0 := by
    have hn : ‖ContinuousLinearMap.adjoint T y.snd‖ ^ 2 = (E ^ 2 - s ^ 2) * ‖y.snd‖ ^ 2 := by
      have e : ⟪ContinuousLinearMap.adjoint T y.snd, ContinuousLinearMap.adjoint T y.snd⟫_ℂ
          = ((E ^ 2 - s ^ 2 : ℝ) : ℂ) * ⟪y.snd, y.snd⟫_ℂ := by
        rw [ContinuousLinearMap.adjoint_inner_left, h1, map_smul, h2, smul_smul,
          inner_smul_right]
        push_cast
        ring
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), e]
      exact re_ofReal_mul _ _
    have hl := pow_le_pow_left₀ (by positivity) (le_norm_adjoint_blockT M y.snd) 2
    rw [← hT, hn, mul_pow, sq_abs] at hl
    have hlt : E ^ 2 - s ^ 2 < (|M| - 1) ^ 2 := by linear_combination hE
    by_contra h0
    exact absurd hl (not_le.2 (mul_lt_mul_of_pos_right hlt (by
      have := norm_pos_iff.2 h0
      positivity)))
  have hTa : T y.fst = 0 := by rw [h2, hb, smul_zero]
  have ha : y.fst ≠ 0 := by
    intro ha
    apply hx
    have : y = 0 := chainSpace_ext ha hb
    rw [← fromChiral_toChiral x, ← hy, this, map_zero]
  have hEs : E = -s := by
    have h : ((E : ℂ) + s) • y.fst = 0 := by rw [← h1, hb, map_zero]
    have h' : ((E + s : ℝ) : ℂ) = 0 := by
      rw [ofReal_add]
      exact (smul_eq_zero.1 h).resolve_right ha
    exact eq_neg_of_add_eq_zero_left (ofReal_eq_zero.1 h')
  have hw : ∀ n, constHopping (-1) n ≠ 0 := fun _ => neg_ne_zero.2 one_ne_zero
  have hsol : ∀ n, y.fst n = y.fst 0 * (M : ℂ) ^ n := by
    intro n
    rw [apply_of_blockT_eq_zero (w := constHopping (-1)) hw hTa n]
    have : zeroSolution (constHopping (M : ℂ)) (constHopping (-1)) n = (M : ℂ) ^ n := by
      have e : -(conj (M : ℂ) / conj (-1)) = M := by
        rw [conj_ofReal, map_neg, map_one, div_neg, div_one, neg_neg]
      change ∏ _k ∈ Finset.range n, -(conj (M : ℂ) / conj (-1)) = _
      rw [e, Finset.prod_const, Finset.card_range]
    rw [this]
  have hM1 : |M| < 1 := by
    by_contra! hge
    refine ha (eq_zero_of_norm_le_succ fun n => ?_)
    rw [hsol n, hsol (n + 1), pow_succ, ← mul_assoc, norm_mul _ (M : ℂ), norm_real,
      Real.norm_eq_abs]
    exact le_mul_of_one_le_right (norm_nonneg _) hge
  refine ⟨hM1, hEs, invSqrtTwo * y.fst 0, ?_⟩
  have hfst : y.fst = y.fst 0 • powerSeq M := lp.ext (funext fun n => by
    rw [FunLike.coe_smul, Pi.smul_apply, powerSeq_apply hM1, hsol n, smul_eq_mul])
  rw [← fromChiral_toChiral x, ← hy]
  refine chainSpace_ext ?_ ?_
  · change invSqrtTwo • (y.fst + y.snd) = (invSqrtTwo * y.fst 0) • powerSeq M
    rw [hb, add_zero, mul_smul, ← hfst]
  · change (invSqrtTwo * I) • (y.snd - y.fst) = (invSqrtTwo * y.fst 0) • (-I) • powerSeq M
    rw [hb, zero_sub, smul_smul, mul_right_comm, mul_smul _ (y.fst 0), ← hfst, mul_neg, neg_smul,
      smul_neg]

/-- **Edge states of zero energy** exist exactly if `sin k = 0` and `|m - cos k| < 1`. -/
theorem exists_zeroEnergy_iff (m k : ℝ) :
    (∃ x ≠ 0, edgeHamiltonian m k x = 0) ↔ Real.sin k = 0 ∧ |m - Real.cos k| < 1 := by
  constructor
  · rintro ⟨x, hx, h⟩
    have hs : Real.sin k = 0 := by
      by_contra hs
      have h' : chiralHamiltonian m k (toChiral x) = 0 := by
        have := (edgeHamiltonian_eq_smul_iff m k 0 x).1 (by rw [zero_smul, h])
        rwa [zero_smul] at this
      have := ker_add_stagger (constHopping ((m - Real.cos k : ℝ) : ℂ)) (constHopping (-1))
        (neg_ne_zero.2 hs) (toChiral x) (by
          rw [ofReal_neg, neg_smul, ← sub_eq_add_neg]
          exact h')
      exact hx (by rw [← fromChiral_toChiral x, this, map_zero])
    refine ⟨hs, (eq_smul_edgeState_of_energy_lt (E := 0) ?_ hx (by rw [h, ofReal_zero,
      zero_smul])).1⟩
    rcases eq_or_ne |m - Real.cos k| 1 with h1 | h1
    · -- the marginal case `|M| = 1`
      have h' : chiralHamiltonian m k (toChiral x) = 0 := by
        have := (edgeHamiltonian_eq_smul_iff m k 0 x).1 (by rw [zero_smul, h])
        rwa [zero_smul] at this
      replace h' : halfHamiltonian (constHopping ((m - Real.cos k : ℝ) : ℂ)) (constHopping (-1))
          (toChiral x) = 0 := by
        simpa [chiralHamiltonian, hs] using h'
      have hex := (exists_zeroMode_iff (v := ((m - Real.cos k : ℝ) : ℂ)) (w := -1)
        (neg_ne_zero.2 one_ne_zero)).1 ⟨toChiral x, fun h0 => hx (by
          rw [← fromChiral_toChiral x, h0, map_zero]), h'⟩
      rw [norm_real, Real.norm_eq_abs, norm_neg, norm_one, h1] at hex
      exact absurd hex (lt_irrefl _)
    · have : 0 < (1 - |m - Real.cos k|) ^ 2 := pow_two_pos_of_ne_zero (sub_ne_zero.2 h1.symm)
      rw [zero_pow two_ne_zero]
      positivity
  · rintro ⟨hs, hM⟩
    refine ⟨edgeState m k, edgeState_ne_zero hM, ?_⟩
    rw [edgeHamiltonian_edgeState hM, hs, ofReal_zero, neg_zero, zero_smul]

/-- **The crossings**: in one period of the momentum, zero energy is reached at `k = 0` if
`0 < m < 2`, at `k = π` if `-2 < m < 0`, and nowhere else. -/
theorem exists_zeroEnergy_iff_of_mem {m k : ℝ} (hk : k ∈ Ico 0 (2 * π)) :
    (∃ x ≠ 0, edgeHamiltonian m k x = 0)
      ↔ (k = 0 ∧ 0 < m ∧ m < 2) ∨ (k = π ∧ -2 < m ∧ m < 0) := by
  have hπ := Real.pi_pos
  have h0 : |m - Real.cos 0| < 1 ↔ 0 < m ∧ m < 2 := by
    rw [Real.cos_zero, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have h1 : |m - Real.cos π| < 1 ↔ -2 < m ∧ m < 0 := by
    rw [Real.cos_pi, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [exists_zeroEnergy_iff]
  constructor
  · rintro ⟨hs, hM⟩
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 hs
    have hj0 : (0 : ℝ) ≤ j := nonneg_of_mul_nonneg_left (hj ▸ hk.1) hπ
    have hj2 : (j : ℝ) < 2 := lt_of_mul_lt_mul_right (hj ▸ hk.2) hπ.le
    have hj0' : 0 ≤ j := by exact_mod_cast hj0
    have hj2' : j < 2 := by exact_mod_cast hj2
    obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
    · rw [Int.cast_zero, zero_mul] at hj
      subst hj
      exact Or.inl ⟨rfl, h0.1 hM⟩
    · rw [Int.cast_one, one_mul] at hj
      subst hj
      exact Or.inr ⟨rfl, h1.1 hM⟩
  · rintro (⟨rfl, hm⟩ | ⟨rfl, hm⟩)
    exacts [⟨Real.sin_zero, h0.2 hm⟩, ⟨Real.sin_pi, h1.2 hm⟩]

/-- **Bulk–edge correspondence** for this model: for `0 < |m| < 2` there is exactly one momentum
at which edge states cross zero energy, and the velocity `dE/dk` of the edge state of energy
`E = -sin k` there is minus the Chern number of the filled band of the bulk. -/
theorem bulk_edge_correspondence {m : ℝ} (h0 : m ≠ 0) (h : |m| < 2) :
    ∃ k₀ ∈ Ico 0 (2 * π),
      (∀ k ∈ Ico 0 (2 * π), (∃ x ≠ 0, edgeHamiltonian m k x = 0) ↔ k = k₀) ∧
      ((deriv (fun k => -Real.sin k) k₀ : ℝ) : ℂ) = -chernNumber (lowerBand (d m)) := by
  have hπ := Real.pi_pos
  obtain ⟨hl, hu⟩ := abs_lt.1 h
  have hd : ∀ k, deriv (fun k => -Real.sin k) k = -Real.cos k := fun k =>
    (Real.hasDerivAt_sin k).neg.deriv
  rcases lt_or_gt_of_ne h0 with hm | hm
  · refine ⟨π, ⟨hπ.le, by linarith⟩, fun k hk => ?_, ?_⟩
    · rw [exists_zeroEnergy_iff_of_mem hk]
      constructor
      · rintro (⟨-, h1, -⟩ | ⟨h1, -⟩)
        exacts [absurd h1 (not_lt.2 hm.le), h1]
      · exact fun h => Or.inr ⟨h, hl, hm⟩
    · rw [hd, Real.cos_pi, QiWuZhang.chernNumber_of_neg_two_lt_of_neg hl hm]
      simp
  · refine ⟨0, ⟨le_rfl, by linarith⟩, fun k hk => ?_, ?_⟩
    · rw [exists_zeroEnergy_iff_of_mem hk]
      constructor
      · rintro (⟨h1, -⟩ | ⟨-, -, h1⟩)
        exacts [h1, absurd h1 (not_lt.2 hm.le)]
      · exact fun h => Or.inl ⟨h, hm, hu⟩
    · rw [hd, Real.cos_zero, QiWuZhang.chernNumber_of_pos_of_lt_two hm hu]
      simp

/-- **No edge state crosses zero energy in the trivial phase** `|m| > 2`. -/
theorem not_exists_zeroEnergy_of_two_lt_abs {m : ℝ} (h : 2 < |m|) (k : ℝ) :
    ¬∃ x ≠ 0, edgeHamiltonian m k x = 0 := by
  rw [exists_zeroEnergy_iff]
  rintro ⟨-, hM⟩
  have h1 := abs_sub_abs_le_abs_sub m (Real.cos k)
  have h2 := Real.abs_cos_le_one k
  linarith

end PhysicsMath.CondensedMatter.QuantumSpinHall
