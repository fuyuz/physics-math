module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# The spectrum of a pair of ladder operators

Let `a`, `b` be linear maps of a complex vector space with `a b - b a = 1`. If the eigenvalues of
the number operator `b a` have nonnegative real parts, which holds if `b` is the adjoint of `a` for
some inner product, then they are natural numbers, and `bⁿ` is a bijection from the kernel of `a`
to the eigenspace of the eigenvalue `n`. No positivity is needed for the states `bⁿ f` built on a
`f` with `a f = 0`. Pure algebra; no physical assumption is used.

## Main results
- `ladder_number_pow`, `ladder_pow_ne_zero`: the states `bⁿ f` over a vacuum `f`
- `ladder_eigenvalue_eq_natCast`: the eigenvalues of `b a` are natural numbers
- `ladderEquiv`: `ker a ≃ eigenspace (b a) n`
- `ladder_nonneg_of_adjoint`: positivity from an inner product
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.Mathematics

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {a b : Module.End ℂ V}

/-- `a b^{n+1} = b^{n+1} a + (n+1) bⁿ`. -/
theorem ladder_apply_pow_succ (h : ∀ f, a (b f) - b (a f) = f) (n : ℕ) (f : V) :
    a ((b ^ (n + 1)) f) = (b ^ (n + 1)) (a f) + (n + 1 : ℂ) • (b ^ n) f := by
  have h' : ∀ g, a (b g) = b (a g) + g := fun g => by
    rw [← sub_eq_iff_eq_add']
    exact h g
  induction n with
  | zero => simp [h']
  | succ n ih =>
    have hs : ∀ (k : ℕ) (g : V), (b ^ (k + 1)) g = b ((b ^ k) g) := fun k g => by
      rw [pow_succ', mul_apply_eq_comp]
    rw [hs (n + 1), h', ih, map_add, map_smul, ← hs, ← hs, Nat.cast_succ]
    module

/-- Over a vacuum, `a b^{n+1} f = (n+1) bⁿ f`. -/
theorem ladder_apply_pow_vacuum (h : ∀ f, a (b f) - b (a f) = f) {f : V} (hf : a f = 0) (n : ℕ) :
    a ((b ^ (n + 1)) f) = (n + 1 : ℂ) • (b ^ n) f := by
  rw [ladder_apply_pow_succ h, hf, map_zero, zero_add]

/-- Over a vacuum, `bⁿ f` is an eigenvector of `b a` with the eigenvalue `n`. -/
theorem ladder_number_pow (h : ∀ f, a (b f) - b (a f) = f) {f : V} (hf : a f = 0) (n : ℕ) :
    b (a ((b ^ n) f)) = (n : ℂ) • (b ^ n) f := by
  cases n with
  | zero => simp [hf]
  | succ n =>
    rw [ladder_apply_pow_vacuum h hf, map_smul, ← mul_apply_eq_comp, ← pow_succ',
      Nat.cast_succ]

/-- Over a vacuum `f ≠ 0`, none of the states `bⁿ f` vanishes. -/
theorem ladder_pow_ne_zero (h : ∀ f, a (b f) - b (a f) = f) {f : V} (hf : a f = 0) (h0 : f ≠ 0)
    (n : ℕ) : (b ^ n) f ≠ 0 := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    intro hc
    have := ladder_apply_pow_vacuum h hf n
    rw [hc, map_zero] at this
    exact ih ((smul_eq_zero.1 this.symm).resolve_left (by exact_mod_cast n.succ_ne_zero))

/-- `a` lowers the eigenvalue of `b a` by one. -/
theorem ladder_number_lower (h : ∀ f, a (b f) - b (a f) = f) {f : V} {ν : ℂ}
    (hf : b (a f) = ν • f) : b (a (a f)) = (ν - 1) • a f := by
  have h' := h (a f)
  rw [hf, map_smul, sub_eq_iff_eq_add] at h'
  rw [sub_smul, one_smul, h', add_sub_cancel_left]

/-- The powers of `a` lower the eigenvalue of `b a`. -/
theorem ladder_number_lower_pow (h : ∀ f, a (b f) - b (a f) = f) {f : V} {ν : ℂ}
    (hf : b (a f) = ν • f) (k : ℕ) : b (a ((a ^ k) f)) = (ν - k) • (a ^ k) f := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ladder_number_lower h ih, Nat.cast_succ, sub_sub]

/-- **The eigenvalues of the number operator are natural numbers**, if they have nonnegative real
parts. -/
theorem ladder_eigenvalue_eq_natCast (h : ∀ f, a (b f) - b (a f) = f)
    (hpos : ∀ (ν : ℂ) (f : V), f ≠ 0 → b (a f) = ν • f → 0 ≤ ν.re) {f : V} {ν : ℂ} (h0 : f ≠ 0)
    (hf : b (a f) = ν • f) : ∃ n : ℕ, ν = n := by
  obtain ⟨k, hk⟩ := exists_nat_gt ν.re
  induction k generalizing f ν with
  | zero => exact absurd (hpos ν f h0 hf) (not_le.2 (by simpa using hk))
  | succ k ih =>
    by_cases ha : a f = 0
    · refine ⟨0, ?_⟩
      rw [ha, map_zero] at hf
      simpa using (smul_eq_zero.1 hf.symm).resolve_right h0
    · obtain ⟨n, hn⟩ := ih ha (ladder_number_lower h hf)
        (by rw [Complex.sub_re, Complex.one_re]; push_cast at hk; linarith)
      exact ⟨n + 1, by rw [Nat.cast_succ, ← hn, sub_add_cancel]⟩

/-- On the eigenspace of `n`, the power `a^{n+1}` vanishes. -/
theorem ladder_pow_succ_eq_zero (h : ∀ f, a (b f) - b (a f) = f)
    (hpos : ∀ (ν : ℂ) (f : V), f ≠ 0 → b (a f) = ν • f → 0 ≤ ν.re) {f : V} {n : ℕ}
    (hf : b (a f) = (n : ℂ) • f) : a ((a ^ n) f) = 0 := by
  by_contra hc
  have h1 := ladder_number_lower h (ladder_number_lower_pow h hf n)
  have h2 := hpos _ _ hc h1
  norm_num at h2

/-- On the eigenspace of `n`, `bⁿ aⁿ = n!`. -/
theorem ladder_pow_pow (h : ∀ f, a (b f) - b (a f) = f) {f : V} {n : ℕ}
    (hf : b (a f) = (n : ℂ) • f) : (b ^ n) ((a ^ n) f) = (n.factorial : ℂ) • f := by
  have key : ∀ k ≤ n, (b ^ k) ((a ^ k) f) = (n.descFactorial k : ℂ) • f := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [pow_succ b, pow_succ' a, mul_apply_eq_comp, mul_apply_eq_comp,
        ladder_number_lower_pow h hf, map_smul, ih (by omega), smul_smul,
        Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
  rw [key n le_rfl, Nat.descFactorial_self]

/-- On the kernel of `a`, `aⁿ bⁿ = n!`. -/
theorem ladder_pow_pow_vacuum (h : ∀ f, a (b f) - b (a f) = f) {f : V} (hf : a f = 0) (n : ℕ) :
    (a ^ n) ((b ^ n) f) = (n.factorial : ℂ) • f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ a, mul_apply_eq_comp, ladder_apply_pow_vacuum h hf, map_smul, ih, smul_smul,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

/-- **All levels are as large as the lowest one**: `bⁿ` is a linear equivalence from the kernel
of `a` to the eigenspace of the number operator with the eigenvalue `n`. -/
noncomputable def ladderEquiv (h : ∀ f, a (b f) - b (a f) = f)
    (hpos : ∀ (ν : ℂ) (f : V), f ≠ 0 → b (a f) = ν • f → 0 ≤ ν.re) (n : ℕ) :
    LinearMap.ker a ≃ₗ[ℂ] Module.End.eigenspace (b * a) (n : ℂ) :=
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  LinearEquiv.ofBijective
    (((b ^ n).comp (LinearMap.ker a).subtype).codRestrict _ fun f =>
      Module.End.mem_eigenspace_iff.2 (ladder_number_pow h f.2 n)) <| by
    constructor
    · intro f g hfg
      have := congrArg (fun x => (a ^ n) x.1) hfg
      simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        ladder_pow_pow_vacuum h f.2, ladder_pow_pow_vacuum h g.2] at this
      exact Subtype.ext (smul_right_injective V hn this)
    · rintro ⟨g, hg⟩
      rw [Module.End.mem_eigenspace_iff, mul_apply_eq_comp] at hg
      refine ⟨(n.factorial : ℂ)⁻¹ • ⟨(a ^ n) g,
        LinearMap.mem_ker.2 (ladder_pow_succ_eq_zero h hpos hg)⟩, Subtype.ext ?_⟩
      simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, Submodule.subtype_apply,
        SetLike.val_smul, map_smul, ladder_pow_pow h hg]
      exact inv_smul_smul₀ hn g

/-- If `b` is the adjoint of `a` for an inner product, the eigenvalues of `b a` are
nonnegative. -/
theorem ladder_nonneg_of_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ι : V →ₗ[ℂ] E) (hι : Function.Injective ι) (hab : ∀ f g, ⟪ι (a f), ι g⟫_ℂ = ⟪ι f, ι (b g)⟫_ℂ)
    (ν : ℂ) (f : V) (h0 : f ≠ 0) (hf : b (a f) = ν • f) : 0 ≤ ν.re := by
  have h := hab f (a f)
  rw [hf, map_smul, inner_smul_right] at h
  have hre := congrArg Complex.re h
  have hn : 0 < (⟪ι f, ι f⟫_ℂ).re := by
    refine lt_of_le_of_ne (inner_self_nonneg (𝕜 := ℂ)) fun hc => h0 (hι ?_)
    rw [map_zero]
    exact inner_self_eq_zero.1 (Complex.ext hc.symm (inner_self_im (𝕜 := ℂ) (ι f)))
  rw [Complex.mul_re] at hre
  have him : (⟪ι f, ι f⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) (ι f)
  rw [him, mul_zero, sub_zero] at hre
  exact nonneg_of_mul_nonneg_left (hre ▸ inner_self_nonneg (𝕜 := ℂ)) hn

end PhysicsMath.Mathematics
