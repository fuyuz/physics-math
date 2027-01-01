module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicsMath.CondensedMatter.TopologicalChains.HalfChain
public import PhysicsMath.CondensedMatter.TopologicalChains.Winding

/-!
# Edge states of the half-infinite Su–Schrieffer–Heeger chain

A **zero mode** is a normalizable state `ψ` with `Hψ = 0`. All results concern the half-infinite
chain of `HalfChain`.

## Main results
- `halfHamiltonian_eq_zero_iff`: `Hψ = 0` ↔ `T ψ_A = 0` and `T† ψ_B = 0`
- `exists_zeroMode_iff_summable`: with cell-dependent hopping (`w n ≠ 0`) there is a zero mode ↔
  `∏_{k<n} v k / w k` is square summable
- `finrank_ker_of_bounds`: if `‖v n‖ ≤ a < b ≤ ‖w n‖`, there is exactly one zero mode
- `exists_zeroMode_iff`: for a uniform chain with `w ≠ 0`, there is a zero mode ↔ `‖v‖ < ‖w‖`
- `zeroMode_apply`: it lives on the sublattice `A` and is proportional to `(-conj v / conj w)^n`
- `finrank_ker_eq_windingNumber`: **bulk–edge correspondence**: in the gapped chain the number of
  independent zero modes is the winding number of the bulk
- `sq_norm_add_stagger`, `ker_add_stagger`: a staggered on-site energy `±m` breaks the chiral
  symmetry, and no zero mode remains
- `add_stagger_apply_zeroMode`: the edge state is moved to the energy `m`

## Not covered
Disorder that breaks the chiral symmetry other than a uniform staggered energy; interactions.

## References
- W. P. Su, J. R. Schrieffer, A. J. Heeger, *Solitons in polyacetylene*, Phys. Rev. Lett. **42**,
  1698 (1979)
- J. K. Asbóth, L. Oroszlány, A. Pályi, *A Short Course on Topological Insulators*, Ch. 1, 2
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TopologicalChains

open Filter
open scoped InnerProductSpace ComplexConjugate Topology

/-- `Hψ = 0` exactly if both sublattices solve their equations separately. -/
theorem halfHamiltonian_eq_zero_iff (v w : Hopping) (x : ChainSpace) :
    halfHamiltonian v w x = 0 ↔
      blockT v w x.fst = 0 ∧ ContinuousLinearMap.adjoint (blockT v w) x.snd = 0 := by
  constructor
  · intro h
    exact ⟨by rw [← halfHamiltonian_snd, h]; rfl, by rw [← halfHamiltonian_fst, h]; rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact chainSpace_ext h₂ h₁

/-- The product `∏_{k<n} v k / w k`, which governs the size of a zero mode in the cell `n`. -/
noncomputable def ratioProd (v w : ℕ → ℂ) (n : ℕ) : ℂ := ∏ k ∈ Finset.range n, v k / w k

/-- The solution of `T a = 0` with `a 0 = 1`: `a n = ∏_{k<n} (-conj (v k) / conj (w k))`. -/
noncomputable def zeroSolution (v w : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, -(conj (v k) / conj (w k))

theorem norm_zeroSolution (v w : ℕ → ℂ) (n : ℕ) :
    ‖zeroSolution v w n‖ = ‖ratioProd v w n‖ := by
  simp only [zeroSolution, ratioProd, norm_prod, norm_neg, norm_div, RCLike.norm_conj]

/-- **The equation `T a = 0` is solved by one recursion**: if `w n ≠ 0`, then `a n` is `a 0` times
`∏_{k<n} (-conj (v k) / conj (w k))`. -/
theorem apply_of_blockT_eq_zero {v w : Hopping} (hw : ∀ n, w n ≠ 0) {a : Seq}
    (ha : blockT v w a = 0) (n : ℕ) : a n = a 0 * zeroSolution v w n := by
  induction n with
  | zero => simp [zeroSolution]
  | succ n ih =>
    have h : conj (v n) * a n + conj (w n) * a (n + 1) = 0 := by
      rw [← blockT_apply, ha]; rfl
    have hw' : conj (w n) ≠ 0 := (map_ne_zero _).mpr (hw n)
    have : a (n + 1) = a n * -(conj (v n) / conj (w n)) := by
      field_simp
      linear_combination h
    rw [this, ih, zeroSolution, zeroSolution, Finset.prod_range_succ, mul_assoc]

/-- If the solution of the recursion is square summable, it is an element of `ℓ²` with
`T a = 0`. -/
theorem exists_blockT_eq_zero {v w : Hopping} (hw : ∀ n, w n ≠ 0)
    (h : Summable fun n => ‖ratioProd v w n‖ ^ 2) :
    ∃ a : Seq, (a : ℕ → ℂ) = zeroSolution v w ∧ blockT v w a = 0 := by
  have hm : Memℓp (zeroSolution v w) 2 :=
    memℓp_two_of_summable (by simpa only [norm_zeroSolution] using h)
  refine ⟨⟨_, hm⟩, rfl, ?_⟩
  refine lp.ext (funext fun n => ?_)
  change conj (v n) * zeroSolution v w n + conj (w n) * zeroSolution v w (n + 1) = 0
  have hw' : conj (w n) ≠ 0 := (map_ne_zero _).mpr (hw n)
  rw [zeroSolution, zeroSolution, Finset.prod_range_succ]
  field_simp
  ring

/-- A square summable sequence whose norm never decreases vanishes. -/
theorem eq_zero_of_norm_le_succ {a : Seq} (h : ∀ n, ‖a n‖ ≤ ‖a (n + 1)‖) : a = 0 := by
  have hmono : Monotone fun n => ‖a n‖ := monotone_nat_of_le_succ h
  have hlim : Tendsto (fun n => ‖a n‖) atTop (𝓝 0) := by
    have := (summable_norm_sq a).tendsto_atTop_zero.sqrt
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this
  refine lp.ext (funext fun n => ?_)
  exact norm_le_zero_iff.mp (hmono.ge_of_tendsto hlim n)

/-- If `‖w n‖ ≤ ‖v n‖` and `v n ≠ 0` in every cell, there is no zero mode on the sublattice
`A`. -/
theorem eq_zero_of_blockT_eq_zero {v w : Hopping} (hv : ∀ n, v n ≠ 0)
    (hle : ∀ n, ‖w n‖ ≤ ‖v n‖) {a : Seq} (ha : blockT v w a = 0) : a = 0 := by
  refine eq_zero_of_norm_le_succ fun n => ?_
  have h : conj (v n) * a n + conj (w n) * a (n + 1) = 0 := by
    rw [← blockT_apply, ha]; rfl
  have hn := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_mul, norm_neg, norm_mul, RCLike.norm_conj, RCLike.norm_conj] at hn
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr (hv n))
  rw [hn]
  exact mul_le_mul_of_nonneg_right (hle n) (norm_nonneg _)

/-- The equations of `T† b = 0`. -/
theorem adjoint_blockT_eq_zero_apply {v w : Hopping} {b : Seq}
    (hb : ContinuousLinearMap.adjoint (blockT v w) b = 0) :
    v 0 * b 0 = 0 ∧ ∀ n, v (n + 1) * b (n + 1) + w n * b n = 0 := by
  refine ⟨?_, fun n => ?_⟩
  · rw [← adjoint_blockT_apply_zero v w, hb]; rfl
  · rw [← adjoint_blockT_apply_succ, hb]; rfl

/-- If `v n ≠ 0` in every cell, there is no zero mode on the sublattice `B`. -/
theorem eq_zero_of_adjoint_blockT_eq_zero {v w : Hopping} (hv : ∀ n, v n ≠ 0) {b : Seq}
    (hb : ContinuousLinearMap.adjoint (blockT v w) b = 0) : b = 0 := by
  obtain ⟨h0, hs⟩ := adjoint_blockT_eq_zero_apply hb
  have : ∀ n, b n = 0 := by
    intro n
    induction n with
    | zero => exact (mul_eq_zero.mp h0).resolve_left (hv 0)
    | succ n ih =>
      have := hs n
      rw [ih, mul_zero, add_zero] at this
      exact (mul_eq_zero.mp this).resolve_left (hv _)
  exact lp.ext (funext this)

/-- If `‖v n‖ ≤ a < b ≤ ‖w n‖`, there is no zero mode on the sublattice `B`. -/
theorem eq_zero_of_adjoint_blockT_eq_zero_of_bounds {v w : Hopping} {a b : ℝ} (hab : a < b)
    (hv : ∀ n, ‖v n‖ ≤ a) (hw : ∀ n, b ≤ ‖w n‖) {x : Seq}
    (hx : ContinuousLinearMap.adjoint (blockT v w) x = 0) : x = 0 := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hv 0)
  have hb : 0 < b := ha.trans_lt hab
  refine eq_zero_of_norm_le_succ fun n => ?_
  have h := (adjoint_blockT_eq_zero_apply hx).2 n
  have hn := congrArg norm (eq_neg_of_add_eq_zero_right h)
  rw [norm_neg, norm_mul, norm_mul] at hn
  refine le_of_mul_le_mul_left ?_ hb
  calc b * ‖x n‖ ≤ ‖w n‖ * ‖x n‖ := mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)
    _ = ‖v (n + 1)‖ * ‖x (n + 1)‖ := hn
    _ ≤ b * ‖x (n + 1)‖ := mul_le_mul_of_nonneg_right ((hv _).trans hab.le) (norm_nonneg _)

/-- **Zero modes of a disordered chain**: for bounded hopping amplitudes with `w n ≠ 0`, the
half-infinite chain has a zero mode exactly if `∏_{k<n} v k / w k` is square summable. -/
theorem exists_zeroMode_iff_summable {v w : Hopping} (hw : ∀ n, w n ≠ 0) :
    (∃ x ≠ 0, halfHamiltonian v w x = 0) ↔ Summable fun n => ‖ratioProd v w n‖ ^ 2 := by
  constructor
  · rintro ⟨x, hx0, hx⟩
    obtain ⟨hA, hB⟩ := (halfHamiltonian_eq_zero_iff v w x).mp hx
    by_cases hv : ∀ n, v n ≠ 0
    · have hsnd := eq_zero_of_adjoint_blockT_eq_zero hv hB
      have h0 : x.fst 0 ≠ 0 := by
        intro h0
        apply hx0
        refine chainSpace_ext (lp.ext (funext fun n => ?_)) hsnd
        rw [apply_of_blockT_eq_zero hw hA, h0, zero_mul]
        rfl
      have hsum : Summable fun n => ‖x.fst 0‖ ^ 2 * ‖ratioProd v w n‖ ^ 2 := by
        refine (summable_norm_sq x.fst).congr fun n => ?_
        rw [apply_of_blockT_eq_zero hw hA n, norm_mul, mul_pow, norm_zeroSolution]
      exact (summable_mul_left_iff (pow_ne_zero 2 (norm_ne_zero_iff.mpr h0))).mp hsum
    · push Not at hv
      obtain ⟨m, hm⟩ := hv
      refine summable_of_ne_finset_zero (s := Finset.range (m + 1)) fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      have : ratioProd v w n = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by rw [hm, zero_div])
      rw [this, norm_zero, zero_pow two_ne_zero]
  · intro h
    obtain ⟨a, ha, hT⟩ := exists_blockT_eq_zero hw h
    refine ⟨WithLp.toLp 2 (a, 0), fun h0 => ?_, ?_⟩
    · have : a 0 = 0 := by
        have h1 : a = 0 := congrArg (fun y : ChainSpace => y.fst) h0
        rw [h1]; rfl
      rw [ha] at this
      simp [zeroSolution] at this
    · exact (halfHamiltonian_eq_zero_iff v w _).mpr ⟨hT, map_zero _⟩

/-- If `‖v n‖ ≤ a < b ≤ ‖w n‖` in every cell, the products `∏ v k / w k` are square summable. -/
theorem summable_ratioProd_of_bounds {v w : ℕ → ℂ} {a b : ℝ} (hab : a < b) (hv : ∀ n, ‖v n‖ ≤ a)
    (hw : ∀ n, b ≤ ‖w n‖) : Summable fun n => ‖ratioProd v w n‖ ^ 2 := by
  have ha : 0 ≤ a := (norm_nonneg _).trans (hv 0)
  have hb : 0 < b := ha.trans_lt hab
  have hr : (a / b) ^ 2 < 1 := pow_lt_one₀ (by positivity) ((div_lt_one hb).mpr hab) two_ne_zero
  refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
    (summable_geometric_of_lt_one (sq_nonneg (a / b)) hr)
  have : ‖ratioProd v w n‖ ≤ (a / b) ^ n := by
    rw [ratioProd, norm_prod]
    refine (Finset.prod_le_prod₀ (g := fun _ => a / b) (fun _ _ => norm_nonneg _)
      fun k _ => ?_).trans_eq (by rw [Finset.prod_const, Finset.card_range])
    rw [norm_div]
    exact div_le_div₀ ha (hv k) hb (hw k)
  refine (pow_le_pow_left₀ (norm_nonneg _) this 2).trans_eq ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- **A disordered chain in the topological phase has exactly one zero mode**: if
`‖v n‖ ≤ a < b ≤ ‖w n‖` in every cell, the space of zero modes is one-dimensional. -/
theorem finrank_ker_of_bounds {v w : Hopping} {a b : ℝ} (hab : a < b) (hv : ∀ n, ‖v n‖ ≤ a)
    (hw : ∀ n, b ≤ ‖w n‖) :
    Module.finrank ℂ (LinearMap.ker (halfHamiltonian v w : ChainSpace →ₗ[ℂ] ChainSpace)) = 1 := by
  have hb : 0 < b := ((norm_nonneg _).trans (hv 0)).trans_lt hab
  have hw0 : ∀ n, w n ≠ 0 := fun n => norm_pos_iff.mp (hb.trans_le (hw n))
  obtain ⟨g, hg, hT⟩ := exists_blockT_eq_zero hw0 (summable_ratioProd_of_bounds hab hv hw)
  have hmem : WithLp.toLp 2 (g, (0 : Seq))
      ∈ LinearMap.ker (halfHamiltonian v w : ChainSpace →ₗ[ℂ] ChainSpace) :=
    (halfHamiltonian_eq_zero_iff v w _).mpr ⟨hT, map_zero _⟩
  refine finrank_eq_one ⟨_, hmem⟩ (fun h0 => ?_) fun ⟨x, hx⟩ => ?_
  · have h1 : g = 0 := congrArg (fun y : ChainSpace => y.fst) (congrArg Subtype.val h0)
    have h2 : g 0 = 0 := by rw [h1]; rfl
    rw [hg] at h2
    simp [zeroSolution] at h2
  · obtain ⟨hA, hB⟩ := (halfHamiltonian_eq_zero_iff v w x).mp hx
    refine ⟨x.fst 0, Subtype.ext ?_⟩
    refine chainSpace_ext (lp.ext (funext fun n => ?_))
      (show x.fst 0 • (0 : Seq) = x.snd by
        rw [smul_zero, eq_zero_of_adjoint_blockT_eq_zero_of_bounds hab hv hw hB])
    change x.fst 0 * g n = x.fst n
    rw [hg, apply_of_blockT_eq_zero hw0 hA n]

/-- **The edge state of the uniform chain**: for `w ≠ 0` a zero mode on the sublattice `A` is
`a n = a 0 (-conj v / conj w)^n`; for real amplitudes this is `(-v / w)^n`. -/
theorem zeroMode_apply {v w : ℂ} (hw : w ≠ 0) {x : ChainSpace}
    (hx : halfHamiltonian (constHopping v) (constHopping w) x = 0) (n : ℕ) :
    x.fst n = x.fst 0 * (-(conj v / conj w)) ^ n := by
  have hA := ((halfHamiltonian_eq_zero_iff _ _ x).mp hx).1
  rw [apply_of_blockT_eq_zero (w := constHopping w) (fun _ => hw) hA]
  simp [zeroSolution]

/-- **The edge state has no weight on the sublattice `B`** in the phase `‖v‖ < ‖w‖`. -/
theorem zeroMode_snd {v w : ℂ} (h : ‖v‖ < ‖w‖) {x : ChainSpace}
    (hx : halfHamiltonian (constHopping v) (constHopping w) x = 0) : x.snd = 0 :=
  eq_zero_of_adjoint_blockT_eq_zero_of_bounds (v := constHopping v) (w := constHopping w) h
    (fun _ => le_rfl) (fun _ => le_rfl) ((halfHamiltonian_eq_zero_iff _ _ x).mp hx).2

/-- In the phase `‖w‖ < ‖v‖` the only solution of `Hψ = 0` is `ψ = 0`. -/
theorem ker_eq_bot_of_norm_gt {v w : ℂ} (h : ‖w‖ < ‖v‖) :
    LinearMap.ker (halfHamiltonian (constHopping v) (constHopping w) :
      ChainSpace →ₗ[ℂ] ChainSpace) = ⊥ := by
  have hv : v ≠ 0 := norm_pos_iff.mp ((norm_nonneg w).trans_lt h)
  rw [LinearMap.ker_eq_bot']
  intro x hx
  obtain ⟨hA, hB⟩ := (halfHamiltonian_eq_zero_iff _ _ x).mp hx
  exact chainSpace_ext
    (eq_zero_of_blockT_eq_zero (v := constHopping v) (w := constHopping w) (fun _ => hv)
      (fun _ => h.le) hA)
    (eq_zero_of_adjoint_blockT_eq_zero (v := constHopping v) (w := constHopping w) (fun _ => hv) hB)

/-- **Bulk–edge correspondence** for the Su–Schrieffer–Heeger chain: if the bulk is gapped, the
number of independent zero modes of the half-infinite chain equals the winding number of the
Bloch Hamiltonian. -/
theorem finrank_ker_eq_windingNumber {v w : ℂ} (hgap : ∀ k : ℝ, bloch v w k ≠ 0) :
    (Module.finrank ℂ (LinearMap.ker (halfHamiltonian (constHopping v) (constHopping w) :
      ChainSpace →ₗ[ℂ] ChainSpace)) : ℂ) = windingNumber v w := by
  rcases lt_or_gt_of_ne ((gapped_iff v w).mp hgap) with h | h
  · rw [finrank_ker_of_bounds (v := constHopping v) (w := constHopping w) h (fun _ => le_rfl)
      (fun _ => le_rfl), windingNumber_of_norm_lt h, Nat.cast_one]
  · rw [ker_eq_bot_of_norm_gt h, finrank_bot, windingNumber_of_norm_gt h, Nat.cast_zero]

/-- **The uniform chain has an edge state exactly if `‖v‖ < ‖w‖`** (for `w ≠ 0`). -/
theorem exists_zeroMode_iff {v w : ℂ} (hw : w ≠ 0) :
    (∃ x ≠ 0, halfHamiltonian (constHopping v) (constHopping w) x = 0) ↔ ‖v‖ < ‖w‖ := by
  rw [exists_zeroMode_iff_summable (v := constHopping v) (w := constHopping w) fun _ => hw]
  constructor
  · intro hs
    by_contra! h
    have hge : ∀ n, 1 ≤ ‖ratioProd (constHopping v) (constHopping w) n‖ ^ 2 := by
      intro n
      have : ratioProd (constHopping v) (constHopping w) n = (v / w) ^ n := by
        simp [ratioProd, div_pow]
      rw [this, norm_pow, norm_div]
      exact one_le_pow₀ (one_le_pow₀ ((one_le_div (norm_pos_iff.mpr hw)).mpr h))
    have := ge_of_tendsto' hs.tendsto_atTop_zero hge
    exact absurd this (by norm_num)
  · exact fun h => summable_ratioProd_of_bounds h (fun _ => le_rfl) (fun _ => le_rfl)

/-- **The chiral symmetry protects the zero energy**: adding the on-site energy `m` on `A` and `-m`
on `B` gives `‖(H + mΓ)ψ‖² = ‖Hψ‖² + m² ‖ψ‖²`. -/
theorem sq_norm_add_stagger (v w : Hopping) (m : ℝ) (x : ChainSpace) :
    ‖halfHamiltonian v w x + (m : ℂ) • sublatticeSign x‖ ^ 2
      = ‖halfHamiltonian v w x‖ ^ 2 + m ^ 2 * ‖x‖ ^ 2 := by
  have hanti : (⟪halfHamiltonian v w x, sublatticeSign x⟫_ℂ).re = 0 := by
    have h : ⟪halfHamiltonian v w x, sublatticeSign x⟫_ℂ
        = ⟪ContinuousLinearMap.adjoint (blockT v w) x.snd, x.fst⟫_ℂ
          - ⟪blockT v w x.fst, x.snd⟫_ℂ := by
      rw [WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, halfHamiltonian_fst, halfHamiltonian_snd,
        sublatticeSign_fst, sublatticeSign_snd, inner_neg_right, sub_eq_add_neg]
    rw [h, ContinuousLinearMap.adjoint_inner_left, Complex.sub_re, sub_eq_zero]
    rw [← inner_conj_symm (𝕜 := ℂ) x.snd, Complex.conj_re]
  have hΓ : ‖sublatticeSign x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, sublatticeSign_fst,
      sublatticeSign_snd, norm_neg]
  rw [@norm_add_sq ℂ, inner_smul_right, norm_smul, mul_pow, hΓ, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, RCLike.re_to_complex, Complex.re_ofReal_mul, hanti, mul_zero,
    mul_zero, add_zero]

/-- With a nonzero staggered energy there is no zero mode. -/
theorem ker_add_stagger (v w : Hopping) {m : ℝ} (hm : m ≠ 0) (x : ChainSpace)
    (hx : halfHamiltonian v w x + (m : ℂ) • sublatticeSign x = 0) : x = 0 := by
  have h := sq_norm_add_stagger v w m x
  rw [hx, norm_zero, zero_pow two_ne_zero] at h
  have h2 : m ^ 2 * ‖x‖ ^ 2 = 0 :=
    le_antisymm (by linarith [sq_nonneg ‖halfHamiltonian v w x‖]) (by positivity)
  rcases mul_eq_zero.mp h2 with h3 | h3
  · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h3) hm
  · exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)

/-- **The staggered energy moves the edge state to the energy `m`**: a zero mode of `H` that lives
on the sublattice `A` is an eigenvector of `H + mΓ` with the eigenvalue `m`. -/
theorem add_stagger_apply_zeroMode {v w : Hopping} {m : ℝ} {x : ChainSpace}
    (hx : halfHamiltonian v w x = 0) (hB : x.snd = 0) :
    halfHamiltonian v w x + (m : ℂ) • sublatticeSign x = (m : ℂ) • x := by
  have : sublatticeSign x = x :=
    chainSpace_ext rfl (by rw [sublatticeSign_snd, hB, neg_zero])
  rw [hx, this, zero_add]

end PhysicsMath.CondensedMatter.TopologicalChains
