module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import PhysicsMath.QuantumMechanics.AngularMomentum.Basic

/-!
# The spectrum of angular momentum

On a finite-dimensional state space the commutation relations alone fix the possible values:
every eigenvalue of `J²` is `ħ² j(j+1)` with `j = n/2`, `n` a natural number, and on the eigenspace
of this eigenvalue the eigenvalues of `J₃` are exactly `ħm` with `m = -j, -j+1, …, j`. Half-integer
`j` is allowed by the algebra; that orbital angular momentum only takes integer `j` is a further
property of that particular system.

The number `j` is written `n/2` with `n : ℕ` in Lean.

## Main definitions
- `casimir ħ n`: the value `ħ² j(j+1)` of `J²` for `j = n/2`

## Main results
- `Triple.exists_sq_eq_casimir`: every eigenvalue of `J²` is `ħ² j(j+1)` with `2j ∈ ℕ`
- `Triple.exists_multiplet`: an invariant subspace of the eigenspace contains a highest vector `v`,
  and the `2j+1` vectors `J₋^k v`, `k = 0, …, 2j`, are nonzero eigenvectors of `J₃`
- `Triple.third_eigenvalue_iff`: the eigenvalues of `J₃` on the eigenspace of `J²` are exactly
  `ħm`, `m = -j, …, j`

## Not covered
Infinite-dimensional state spaces.

## References
- J. J. Sakurai, *Modern Quantum Mechanics*, §3.5
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.AngularMomentum

open Foundations

/-- The eigenvalue `ħ² j(j+1)` of the squared angular momentum for the quantum number
`j = n/2`. -/
noncomputable def casimir (ħ : ℝ) (n : ℕ) : ℂ := ((ħ ^ 2 * (n / 2 * (n / 2 + 1)) : ℝ) : ℂ)

/-- Different quantum numbers `j ≥ 0` give different values of `x (x + 1)`. -/
theorem eq_of_mul_add_one_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x * (x + 1) = y * (y + 1)) :
    x = y := by
  have : (x - y) * (x + y + 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp this with h' | h' <;> linarith

/-- **The ladder argument**: if `T A = A T + a A` with `a ≠ 0`, then `A` raises the eigenvalue of
`T` by `a`, and on a finite-dimensional space repeated application of `A` to an eigenvector of `T`
ends with zero. -/
theorem exists_ladder_end {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T A : Module.End ℂ V) (a ν : ℂ) (ha : a ≠ 0) (hTA : ∀ w, T (A w) = A (T w) + a • A w)
    (v : V) (hv : v ≠ 0) (hTv : T v = ν • v) :
    ∃ n : ℕ, (A ^ n) v ≠ 0 ∧ (A ^ (n + 1)) v = 0 ∧
      ∀ k : ℕ, T ((A ^ k) v) = (ν + k * a) • (A ^ k) v := by
  have heig : ∀ k : ℕ, T ((A ^ k) v) = (ν + k * a) • (A ^ k) v := by
    intro k
    induction k with
    | zero => simpa using hTv
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, hTA, ih, map_smul, ← add_smul]
      push_cast
      ring_nf
  have hex : ∃ k, (A ^ k) v = 0 := by
    by_contra! hne
    have hinj : Function.Injective fun k : ℕ => ν + k * a := fun k l h => by
      simpa [ha] using h
    have hli := Module.End.eigenvectors_linearIndependent' T _ hinj (fun k => (A ^ k) v)
      (fun k => ⟨Module.End.mem_eigenspace_iff.mpr (heig k), hne k⟩)
    exact Infinite.not_finite hli.finite
  classical
  have h0 : Nat.find hex ≠ 0 := fun h => by
    have := Nat.find_spec hex
    rw [h, pow_zero, one_apply_eq_self] at this
    exact hv this
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨n, Nat.find_min hex (by omega), ?_, heig⟩
  have := Nat.find_spec hex
  rwa [hn] at this

namespace Triple

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ħ : ℝ} (A : Triple ħ H)

/-- A subspace that all three components of the angular momentum map into itself, on which `J²` has
the value `c`. Physically: a set of states of one total angular momentum that is closed under
rotations. -/
structure IsMultipletSpace (c : ℂ) (V : Submodule ℂ H) : Prop where
  /-- The subspace is invariant under the three components. -/
  mem : ∀ k, ∀ v ∈ V, A.J k v ∈ V
  /-- `J²` has the value `c` on the subspace. -/
  sq_apply : ∀ v ∈ V, A.sq v = c • v

omit [FiniteDimensional ℂ H] in
/-- The eigenspace of `J²` is invariant under the three components. -/
theorem isMultipletSpace_eigenspace (c : ℂ) :
    A.IsMultipletSpace c (Module.End.eigenspace (A.sq : H →ₗ[ℂ] H) c) where
  mem k v hv := by
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    simp only [ContinuousLinearMap.coe_coe] at hv ⊢
    have := DFunLike.congr_fun (A.commute_sq k).eq v
    rw [mul_apply_eq_comp, mul_apply_eq_comp] at this
    rw [this, hv, map_smul]
  sq_apply v hv := Module.End.mem_eigenspace_iff.mp hv

variable {A}
variable {c : ℂ} {V : Submodule ℂ H}

omit [FiniteDimensional ℂ H] in
/-- The ladder operators map an invariant subspace into itself. -/
theorem IsMultipletSpace.raise_mem (h : A.IsMultipletSpace c V) {v : H} (hv : v ∈ V) :
    A.raise v ∈ V :=
  V.add_mem (h.mem 0 v hv) (V.smul_mem _ (h.mem 1 v hv))

omit [FiniteDimensional ℂ H] in
/-- The ladder operators map an invariant subspace into itself. -/
theorem IsMultipletSpace.lower_mem (h : A.IsMultipletSpace c V) {v : H} (hv : v ∈ V) :
    A.lower v ∈ V :=
  V.sub_mem (h.mem 0 v hv) (V.smul_mem _ (h.mem 1 v hv))

omit [FiniteDimensional ℂ H] in
/-- `J₃ J₊ w = J₊ J₃ w + ħ J₊ w`. -/
theorem third_raise_apply (w : H) :
    A.J 2 (A.raise w) = A.raise (A.J 2 w) + (ħ : ℂ) • A.raise w := by
  have := DFunLike.congr_fun A.lie_third_raise w
  rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, smul_apply] at this
  rw [← this]
  abel

omit [FiniteDimensional ℂ H] in
/-- `J₃ J₋ w = J₋ J₃ w - ħ J₋ w`. -/
theorem third_lower_apply (w : H) :
    A.J 2 (A.lower w) = A.lower (A.J 2 w) + (-ħ : ℂ) • A.lower w := by
  have := DFunLike.congr_fun A.lie_third_lower w
  rw [Ring.lie_def, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, neg_apply, smul_apply,
    ← neg_smul] at this
  rw [← this]
  abel

/-- The ladder argument inside an invariant subspace, for an operator `B` that shifts `J₃`. -/
private theorem exists_shift_end (B : H →L[ℂ] H) (hB : ∀ v ∈ V, B v ∈ V) (a ν : ℂ) (ha : a ≠ 0)
    (hTB : ∀ w, A.J 2 (B w) = B (A.J 2 w) + a • B w)
    {v : H} (hvV : v ∈ V) (hv : v ≠ 0) (hTv : A.J 2 v = ν • v) :
    ∃ n : ℕ, (B ^ n) v ∈ V ∧ (B ^ n) v ≠ 0 ∧ B ((B ^ n) v) = 0 ∧
      (∀ k ≤ n, (B ^ k) v ≠ 0) ∧
      ∀ k : ℕ, A.J 2 ((B ^ k) v) = (ν + k * a) • (B ^ k) v := by
  have hpow : ∀ k : ℕ, (B ^ k) v ∈ V := by
    intro k
    induction k with
    | zero => simpa using hvV
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact hB _ ih
  have hcoe : ∀ (k : ℕ) (w : H), ((B : H →ₗ[ℂ] H) ^ k) w = (B ^ k) w := fun k w => by
    rw [← ContinuousLinearMap.toLinearMap_pow]
    rfl
  obtain ⟨n, h1, h2, h3⟩ := exists_ladder_end (A.J 2 : H →ₗ[ℂ] H) (B : H →ₗ[ℂ] H) a ν ha hTB v hv
    hTv
  simp only [hcoe, ContinuousLinearMap.coe_coe] at h1 h2 h3
  refine ⟨n, hpow n, h1, ?_, ?_, h3⟩
  · rwa [pow_succ', mul_apply_eq_comp] at h2
  · intro k hk h0
    apply h1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [Nat.add_comm, pow_add, mul_apply_eq_comp, h0, map_zero]

omit [FiniteDimensional ℂ H] in
/-- The eigenvalues of `J₃` are real multiples of `ħ`. -/
private theorem exists_real_third {ν : ℂ} {v : H} (hv : v ≠ 0) (h : A.J 2 v = ν • v) :
    ∃ μ : ℝ, ν = ((ħ * μ : ℝ) : ℂ) := by
  have hsymm : (A.J 2 : H →ₗ[ℂ] H).IsSymmetric := (A.obs 2).2.isSymmetric
  have hev : Module.End.HasEigenvalue (A.J 2 : H →ₗ[ℂ] H) ν :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr h, hv⟩
  have hre : (ν.re : ℂ) = ν := Complex.conj_eq_iff_re.mp (hsymm.conj_eigenvalue_eq_self hev)
  refine ⟨ν.re / ħ, ?_⟩
  rw [mul_div_cancel₀ _ A.hbar_pos.ne', hre]

/-- From an eigenvector of `J₃` in an invariant subspace, the raising operator leads to a highest
vector. -/
theorem IsMultipletSpace.exists_raise_end (h : A.IsMultipletSpace c V) {v : H} (hvV : v ∈ V)
    (hv : v ≠ 0) {ν : ℂ} (hTv : A.J 2 v = ν • v) :
    ∃ (k : ℕ) (w : H) (μ : ℝ), w ∈ V ∧ w ≠ 0 ∧ A.J 2 w = ((ħ * μ : ℝ) : ℂ) • w ∧ A.raise w = 0 ∧
      ν = ((ħ * (μ - k) : ℝ) : ℂ) := by
  obtain ⟨k, h1, h2, h3, -, h5⟩ := exists_shift_end A.raise (fun _ => h.raise_mem) (ħ : ℂ) ν
    A.hbar_ne_zero A.third_raise_apply hvV hv hTv
  obtain ⟨μ, hμ⟩ := exists_real_third h2 (h5 k)
  refine ⟨k, _, μ, h1, h2, (h5 k).trans (by rw [hμ]), h3, ?_⟩
  push_cast at hμ ⊢
  linear_combination hμ

/-- **A highest vector determines `j`**: if `J₊ w = 0` and `J₃ w = ħμ w`, then `μ = n/2` for a
natural number `n`, the value of `J²` is `ħ² j(j+1)` with `j = n/2`, and lowering `w` gives nonzero
eigenvectors of `J₃` exactly `n` times. -/
theorem IsMultipletSpace.highest (h : A.IsMultipletSpace c V) {w : H} (hwV : w ∈ V) (hw : w ≠ 0)
    {μ : ℝ} (h3 : A.J 2 w = ((ħ * μ : ℝ) : ℂ) • w) (hr : A.raise w = 0) :
    ∃ n : ℕ, μ = n / 2 ∧ c = casimir ħ n ∧
      ∀ k ≤ n, (A.lower ^ k) w ∈ V ∧ (A.lower ^ k) w ≠ 0 ∧
        A.J 2 ((A.lower ^ k) w) = ((ħ * (n / 2 - k) : ℝ) : ℂ) • (A.lower ^ k) w := by
  have hħ := A.hbar_ne_zero
  -- the value of `J²`, from `J₋ J₊ w = 0`
  have hc : c = (ħ : ℂ) ^ 2 * (μ * (μ + 1)) := by
    have := DFunLike.congr_fun A.lower_mul_raise w
    simp only [sub_apply, smul_apply, mul_apply_eq_comp, hr, map_zero, h.sq_apply w hwV, h3,
      map_smul, smul_smul, ← sub_smul] at this
    have h0 := (smul_eq_zero.mp this.symm).resolve_right hw
    push_cast at h0
    linear_combination h0
  obtain ⟨n, h1, h2, h4, h5, h6⟩ := exists_shift_end A.lower (fun _ => h.lower_mem) (-ħ : ℂ) _
    (neg_ne_zero.mpr hħ) A.third_lower_apply hwV hw h3
  -- the end of the ladder, from `J₊ J₋ = 0` on the last vector
  have hμ : μ = n / 2 := by
    have := DFunLike.congr_fun A.raise_mul_lower ((A.lower ^ n) w)
    simp only [add_apply, sub_apply, smul_apply, mul_apply_eq_comp, h4, map_zero,
      h.sq_apply _ h1, h6, map_smul, smul_smul, ← sub_smul, ← add_smul] at this
    have h0 := (smul_eq_zero.mp this.symm).resolve_right h2
    rw [hc] at h0
    push_cast at h0
    have h7 : (ħ : ℂ) ^ 2 * ((n + 1) * (2 * μ - n)) = 0 := by linear_combination h0
    have h8 := (mul_eq_zero.mp h7).resolve_left (pow_ne_zero _ hħ)
    have h9 := (mul_eq_zero.mp h8).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)
    have h10 : 2 * μ - n = 0 := by exact_mod_cast h9
    linarith
  refine ⟨n, hμ, ?_, fun k hk => ⟨?_, h5 k hk, ?_⟩⟩
  · rw [hc, casimir, hμ]
    push_cast
    ring
  · clear h1 h2 h4 h5 hμ hk
    induction k with
    | zero => simpa using hwV
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact h.lower_mem ih
  · rw [h6, hμ]
    congr 1
    push_cast
    ring

/-- An invariant subspace that is not zero contains an eigenvector of `J₃`. -/
theorem IsMultipletSpace.exists_third_eigenvector (h : A.IsMultipletSpace c V) (hV : V ≠ ⊥) :
    ∃ (ν : ℂ) (v : H), v ∈ V ∧ v ≠ 0 ∧ A.J 2 v = ν • v := by
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.mpr hV
  obtain ⟨ν, hν⟩ := Module.End.exists_eigenvalue ((A.J 2 : H →ₗ[ℂ] H).restrict (h.mem 2))
  obtain ⟨v, hv⟩ := hν.exists_hasEigenvector
  refine ⟨ν, v, v.2, fun h0 => hv.2 (Subtype.ext h0), ?_⟩
  exact congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hv.1)

/-- An invariant subspace that is not zero determines `j`. -/
theorem IsMultipletSpace.exists_eq_casimir (h : A.IsMultipletSpace c V) (hV : V ≠ ⊥) :
    ∃ n : ℕ, c = casimir ħ n := by
  obtain ⟨ν, v, hvV, hv, hTv⟩ := h.exists_third_eigenvector hV
  obtain ⟨-, w, μ, hwV, hw, h3, hr, -⟩ := h.exists_raise_end hvV hv hTv
  obtain ⟨n, -, hc, -⟩ := h.highest hwV hw h3 hr
  exact ⟨n, hc⟩

/-- A highest vector in an invariant subspace with `J² = ħ² j(j+1)` has `J₃ = ħj`. -/
theorem IsMultipletSpace.highest_eq {n : ℕ} (h : A.IsMultipletSpace (casimir ħ n) V) {w : H}
    (hwV : w ∈ V) (hw : w ≠ 0) {μ : ℝ} (h3 : A.J 2 w = ((ħ * μ : ℝ) : ℂ) • w)
    (hr : A.raise w = 0) : μ = n / 2 := by
  obtain ⟨m, hμ, hc, -⟩ := h.highest hwV hw h3 hr
  have h' : ħ ^ 2 * ((n : ℝ) / 2 * (n / 2 + 1)) = ħ ^ 2 * ((m : ℝ) / 2 * (m / 2 + 1)) :=
    Complex.ofReal_injective hc
  have := eq_of_mul_add_one_eq (by positivity) (by positivity)
    (mul_left_cancel₀ (pow_ne_zero 2 A.hbar_pos.ne') h')
  rw [hμ, this]

/-- **The multiplet**: an invariant subspace with `J² = ħ² j(j+1)` that is not zero contains a
highest vector `w` with `J₃ w = ħj w`, and `J₋^k w`, `k = 0, …, 2j`, are nonzero eigenvectors of
`J₃` with the eigenvalues `ħ(j - k)`. -/
theorem IsMultipletSpace.exists_multiplet {n : ℕ} (h : A.IsMultipletSpace (casimir ħ n) V)
    (hV : V ≠ ⊥) :
    ∃ w : H, A.raise w = 0 ∧
      ∀ k ≤ n, (A.lower ^ k) w ∈ V ∧ (A.lower ^ k) w ≠ 0 ∧
        A.J 2 ((A.lower ^ k) w) = ((ħ * (n / 2 - k) : ℝ) : ℂ) • (A.lower ^ k) w := by
  obtain ⟨ν, v, hvV, hv, hTv⟩ := h.exists_third_eigenvector hV
  obtain ⟨-, w, μ, hwV, hw, h3, hr, -⟩ := h.exists_raise_end hvV hv hTv
  obtain ⟨m, hμ, -, hm⟩ := h.highest hwV hw h3 hr
  have : (m : ℝ) / 2 = n / 2 := hμ.symm.trans (h.highest_eq hwV hw h3 hr)
  have hmn : m = n := by exact_mod_cast (by linarith : (m : ℝ) = n)
  subst hmn
  exact ⟨w, hr, hm⟩

omit [FiniteDimensional ℂ H] in
/-- The square of an eigenvalue of `J₃` is at most the value of `J²`. -/
theorem sq_le_of_third_eigenvalue {μ x : ℝ} {v : H} (hv : v ≠ 0)
    (hsq : A.sq v = ((ħ ^ 2 * x : ℝ) : ℂ) • v) (h3 : A.J 2 v = ((ħ * μ : ℝ) : ℂ) • v) :
    μ ^ 2 ≤ x := by
  have key : ∀ k, ⟪v, A.J k (A.J k v)⟫_ℂ = ((‖A.J k v‖ ^ 2 : ℝ) : ℂ) := fun k => by
    rw [← A.inner_J, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h := congrArg (fun u => ⟪v, u⟫_ℂ) hsq
  simp only [sq, add_apply, mul_apply_eq_comp, inner_add_right, key] at h
  have h2 : ‖A.J 2 v‖ = |ħ * μ| * ‖v‖ := by rw [h3, norm_smul, Complex.norm_real, Real.norm_eq_abs]
  rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖A.J 0 v‖ ^ 2 + ‖A.J 1 v‖ ^ 2 + (|ħ * μ| * ‖v‖) ^ 2 = ħ ^ 2 * x * ‖v‖ ^ 2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add, Complex.ofReal_mul (ħ ^ 2 * x), Complex.ofReal_pow (‖v‖)]
    exact h
  rw [mul_pow, sq_abs, mul_pow] at h'
  have hpos : 0 < ħ ^ 2 * ‖v‖ ^ 2 :=
    mul_pos (pow_pos A.hbar_pos 2) (pow_pos (norm_pos_iff.mpr hv) 2)
  refine le_of_mul_le_mul_left ?_ hpos
  nlinarith [sq_nonneg ‖A.J 0 v‖, sq_nonneg ‖A.J 1 v‖]

/-- In an invariant subspace with `J² = ħ² j(j+1)`, every eigenvalue of `J₃` is `ħ(j - k)` with a
natural number `k ≤ 2j`. -/
theorem IsMultipletSpace.third_eigenvalue {n : ℕ} (h : A.IsMultipletSpace (casimir ħ n) V) {v : H}
    (hvV : v ∈ V) (hv : v ≠ 0) {ν : ℂ} (hTv : A.J 2 v = ν • v) :
    ∃ k ≤ n, ν = ((ħ * (n / 2 - k) : ℝ) : ℂ) := by
  obtain ⟨k, w, μ, hwV, hw, h3, hr, hν⟩ := h.exists_raise_end hvV hv hTv
  rw [h.highest_eq hwV hw h3 hr] at hν
  refine ⟨k, ?_, hν⟩
  have hle := sq_le_of_third_eigenvalue (μ := n / 2 - k) (x := n / 2 * (n / 2 + 1)) hv
    (h.sq_apply v hvV) (hTv.trans (by rw [hν]))
  by_contra hk
  have : (n : ℝ) + 1 ≤ k := by exact_mod_cast Nat.lt_of_not_le hk
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

variable (A)

/-- **The spectrum of `J²`**: every eigenvalue is `ħ² j(j+1)` with `2j ∈ ℕ`. -/
theorem exists_sq_eq_casimir {c : ℂ} {v : H} (hv : v ≠ 0) (h : A.sq v = c • v) :
    ∃ n : ℕ, c = casimir ħ n := by
  refine (A.isMultipletSpace_eigenspace c).exists_eq_casimir ?_
  rw [Submodule.ne_bot_iff]
  exact ⟨v, Module.End.mem_eigenspace_iff.mpr h, hv⟩

/-- **The spectrum of `J₃`**: if `ħ² j(j+1)` is an eigenvalue of `J²`, then on its eigenspace the
eigenvalues of `J₃` are exactly `ħm` with `m = j, j-1, …, -j`, written `m = j - k`. -/
theorem third_eigenvalue_iff {n : ℕ} (hne : ∃ v : H, v ≠ 0 ∧ A.sq v = casimir ħ n • v) (ν : ℂ) :
    (∃ v : H, v ≠ 0 ∧ A.sq v = casimir ħ n • v ∧ A.J 2 v = ν • v)
      ↔ ∃ k ≤ n, ν = ((ħ * (n / 2 - k) : ℝ) : ℂ) := by
  have hV := A.isMultipletSpace_eigenspace (casimir ħ n)
  constructor
  · rintro ⟨v, hv, hsq, h3⟩
    exact hV.third_eigenvalue (Module.End.mem_eigenspace_iff.mpr hsq) hv h3
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨u, hu, hsq⟩ := hne
    obtain ⟨w, -, hw⟩ := hV.exists_multiplet ((Submodule.ne_bot_iff _).mpr
      ⟨u, Module.End.mem_eigenspace_iff.mpr hsq, hu⟩)
    obtain ⟨h1, h2, h3⟩ := hw k hk
    exact ⟨_, h2, hV.sq_apply _ h1, h3⟩

end Triple

end PhysicsMath.QuantumMechanics.AngularMomentum
