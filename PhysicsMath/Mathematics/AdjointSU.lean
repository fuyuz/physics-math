module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhysicsMath.Mathematics.TorusWeights

/-!
# The adjoint representation of `SU(n)` is irreducible

`SU(n)` acts on the traceless `n × n` matrices by `X ↦ g X g†`, and no subspace other than zero
and the whole space is invariant. Pure mathematics; no physical assumption is used.

## Main definitions
- `tracelessMatrices α`: the matrices of trace zero
- `IsConjInvariant W`: the space of matrices `W` is stable under `X ↦ g X g†`

## Main results
- `eq_tracelessMatrices_of_le`: a nonzero invariant subspace of the traceless matrices is all of
  them
- `finrank_tracelessMatrices`: the dimension is `n² - 1`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Complex
open scoped ComplexConjugate

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The matrices of trace zero. -/
def tracelessMatrices (α : Type*) [Fintype α] : Submodule ℂ (Matrix α α ℂ) :=
  LinearMap.ker (traceLinearMap α ℂ ℂ)

omit [DecidableEq α] in
theorem mem_tracelessMatrices {X : Matrix α α ℂ} : X ∈ tracelessMatrices α ↔ trace X = 0 :=
  Iff.rfl

/-- The space of matrices `W` is stable under conjugation with `SU(n)`. -/
def IsConjInvariant (W : Submodule ℂ (Matrix α α ℂ)) : Prop :=
  ∀ g ∈ specialUnitaryGroup α ℂ, ∀ X ∈ W, g * X * gᴴ ∈ W

theorem trace_conj_specialUnitary {g : Matrix α α ℂ} (hg : g ∈ specialUnitaryGroup α ℂ)
    (X : Matrix α α ℂ) : trace (g * X * gᴴ) = trace X := by
  rw [trace_mul_cycle, ← star_eq_conjTranspose,
    mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hg).1, Matrix.one_mul]

theorem isConjInvariant_tracelessMatrices : IsConjInvariant (tracelessMatrices α) :=
  fun g hg X hX => by rwa [mem_tracelessMatrices, trace_conj_specialUnitary hg]

theorem monomialMatrix_conj_apply (τ : Equiv.Perm α) (s : α → ℂ) (X : Matrix α α ℂ) (x y : α) :
    (monomialMatrix τ s * X * (monomialMatrix τ s)ᴴ) x y
      = s x * conj (s y) * X (τ x) (τ y) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (τ y)]
  · rw [monomialMatrix_mul_apply, conjTranspose_apply]
    simp only [monomialMatrix, Matrix.of_apply, ite_true, Complex.star_def]
    ring
  · intro b _ hb
    simp [monomialMatrix, hb]
  · simp

omit [DecidableEq α] in
/-- The dimension of the traceless matrices is `n² - 1`. -/
theorem finrank_tracelessMatrices :
    Module.finrank ℂ (tracelessMatrices α) = Fintype.card α ^ 2 - 1 := by
  classical
  cases isEmpty_or_nonempty α
  · simp [Module.finrank_zero_of_subsingleton]
  have hsurj : Function.Surjective (traceLinearMap α ℂ ℂ) := by
    obtain ⟨x⟩ := ‹Nonempty α›
    exact fun c => ⟨single x x c, trace_single_eq_same x c⟩
  have h := (traceLinearMap α ℂ ℂ).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
    Module.finrank_matrix, Module.finrank_self, mul_one, ← sq] at h
  rw [tracelessMatrices]
  omega

omit [Fintype α] in
private theorem single_eq_smul (x y : α) (c : ℂ) : single x y c = c • single x y (1 : ℂ) := by
  rw [smul_single, smul_eq_mul, mul_one]

open Classical in
/-- The projection of a matrix on the entries of the same torus weight as `p₀` stays in an
invariant space. -/
private theorem conj_weightComponent_mem {W : Submodule ℂ (Matrix α α ℂ)}
    (hinv : IsConjInvariant W) {X : Matrix α α ℂ} (hX : X ∈ W) (p₀ : α × α) :
    (Matrix.of fun a b => if ∀ t : {t : α → ℂ // IsTorus t},
      t.1 a * conj (t.1 b) = t.1 p₀.1 * conj (t.1 p₀.2) then X a b else 0) ∈ W := by
  set e : (α × α → ℂ) ≃ₗ[ℂ] Matrix α α ℂ := LinearEquiv.curry ℂ ℂ α α
  set χ : {t : α → ℂ // IsTorus t} → α × α → ℂ := fun t p => t.1 p.1 * conj (t.1 p.2)
  have hχ : ∀ t, ∀ v ∈ W.comap e.toLinearMap, χ t * v ∈ W.comap e.toLinearMap := by
    intro t v hv
    have h := hinv _ t.2.mem _ hv
    have heq : e (χ t * v) = monomialMatrix 1 t.1 * e v * (monomialMatrix 1 t.1)ᴴ := by
      ext a b
      rw [monomialMatrix_conj_apply]
      rfl
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, heq]
    exact h
  have h := weightComponent_mem (W.comap e.toLinearMap) χ hχ (v := e.symm X)
    (by rwa [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, e.apply_symm_apply]) p₀
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap] at h
  exact h

/-- The torus tells the entry `(x, y)`, `x ≠ y`, apart from every other entry. -/
private theorem eq_of_forall_isTorus {x y u v : α} (hxy : x ≠ y)
    (h : ∀ t : α → ℂ, IsTorus t → t u * conj (t v) = t x * conj (t y)) : u = x ∧ v = y := by
  by_contra hne
  set m : α → ℤ := Pi.single u 1 - Pi.single v 1 - (Pi.single x 1 - Pi.single y 1) with hm
  have hsum : ∑ z, m z = 0 := by
    simp [hm, Finset.sum_sub_distrib]
  obtain ⟨a, b, hab⟩ : ∃ a b, m a ≠ m b := by
    by_contra hc
    have hc' : ∀ a b, m a = m b := fun a b => by
      by_contra h'
      exact hc ⟨a, b, h'⟩
    have h1 : (Fintype.card α : ℤ) * m x = 0 := by
      rw [← hsum, Finset.sum_congr rfl fun z _ => hc' z x, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have : Nonempty α := ⟨x⟩
    have hx : m x = 0 :=
      (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    have hy := (hc' y x).trans hx
    simp only [hm, Pi.sub_apply, Pi.single_apply, ite_true, ite_eq_right hxy,
      ite_eq_right hxy.symm] at hx hy
    refine hne ⟨?_, ?_⟩
    · by_contra h3
      rw [ite_eq_right (Ne.symm h3)] at hx
      split_ifs at hx <;> omega
    · by_contra h3
      rw [ite_eq_right (Ne.symm h3)] at hy
      split_ifs at hy <;> omega
  obtain ⟨t, ht, hne1⟩ := exists_isTorus_prod_zpow_ne_one hab
  have hsingle : ∀ z : α, ∏ w, t w ^ (Pi.single z 1 : α → ℤ) w = t z := by
    intro z
    rw [Finset.prod_eq_single z]
    · simp
    · intro w _ hw
      simp [hw]
    · simp
  refine hne1 ?_
  have h4 := h t ht
  simp only [ht.conj_eq_inv] at h4
  simp only [hm, Pi.sub_apply, zpow_sub₀ (ht.ne_zero _), Finset.prod_div_distrib, hsingle]
  rw [div_eq_mul_inv (t u), h4, ← div_eq_mul_inv, div_self]
  exact div_ne_zero (ht.ne_zero _) (ht.ne_zero _)

/-- An invariant space contains the matrix unit of every off-diagonal entry that it sees. -/
private theorem single_mem_of_apply_ne_zero {W : Submodule ℂ (Matrix α α ℂ)}
    (hinv : IsConjInvariant W) {X : Matrix α α ℂ} (hX : X ∈ W) {x y : α} (hxy : x ≠ y)
    (h0 : X x y ≠ 0) : single x y (1 : ℂ) ∈ W := by
  classical
  have h := conj_weightComponent_mem hinv hX (x, y)
  have heq : (Matrix.of fun a b => if ∀ t : {t : α → ℂ // IsTorus t},
      t.1 a * conj (t.1 b) = t.1 x * conj (t.1 y) then X a b else 0)
      = X x y • single x y (1 : ℂ) := by
    rw [← single_eq_smul]
    ext a b
    rw [Matrix.of_apply, single_apply]
    split_ifs with h1 h2 h2
    · rw [h2.1, h2.2]
    · obtain ⟨ha, hb⟩ := eq_of_forall_isTorus hxy fun t ht => h1 ⟨t, ht⟩
      exact absurd ⟨ha.symm, hb.symm⟩ h2
    · exact absurd (fun t => by rw [h2.1, h2.2]) h1
    · rfl
  rw [heq] at h
  have h' := W.smul_mem (X x y)⁻¹ h
  rwa [inv_smul_smul₀ h0] at h'

/-- From one off-diagonal matrix unit, permutations give all of them. -/
private theorem single_mem_of_single_mem {W : Submodule ℂ (Matrix α α ℂ)}
    (hinv : IsConjInvariant W) {a b c d : α} (hab : a ≠ b) (hcd : c ≠ d)
    (h : single a b (1 : ℂ) ∈ W) : single c d (1 : ℂ) ∈ W := by
  set σ : Equiv.Perm α := (Equiv.swap c a).trans (Equiv.swap (Equiv.swap c a d) b) with hσ
  have hc : σ c = a := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne _ hab]
    intro h1
    exact hcd ((Equiv.swap c a).injective (by rw [Equiv.swap_apply_left, ← h1]))
  have hd : σ d = b := by
    rw [hσ, Equiv.trans_apply, Equiv.swap_apply_left]
  set s : α → ℂ := Function.update 1 a (Equiv.Perm.sign σ) with hs
  have hsign : ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have hunit : ∀ x, s x * conj (s x) = 1 := by
    intro x
    rcases eq_or_ne x a with rfl | hx
    · simp [hs, hsign]
    · simp [hs, hx]
  have hdet : (∏ x, s x) * (Equiv.Perm.sign σ : ℂ) = 1 := by
    rw [hs, Finset.prod_update_of_mem (Finset.mem_univ a)]
    simpa using hsign
  have hmem := hinv _ (monomialMatrix_mem_specialUnitaryGroup σ hunit hdet) _ h
  have heq : monomialMatrix σ s * single a b (1 : ℂ) * (monomialMatrix σ s)ᴴ
      = single c d (s c * conj (s d)) := by
    ext x y
    rw [monomialMatrix_conj_apply, single_apply, single_apply]
    have hiff : (a = σ x ∧ b = σ y) ↔ (c = x ∧ d = y) := by
      rw [← hc, ← hd, σ.injective.eq_iff, σ.injective.eq_iff]
    simp only [hiff]
    split_ifs with h1
    · rw [← h1.1, ← h1.2, mul_one]
    · rw [mul_zero]
  rw [heq, single_eq_smul] at hmem
  have h0 : s c * conj (s d) ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one (hunit c))
      (right_ne_zero_of_mul_eq_one (hunit d))
  have h' := W.smul_mem (s c * conj (s d))⁻¹ hmem
  rwa [inv_smul_smul₀ h0] at h'

private theorem rotation_entries {x y : α} (hxy : x ≠ y) :
    ∃ R ∈ specialUnitaryGroup α ℂ, ∃ c : ℂ, c ≠ 0 ∧ R x x = c ∧ R y y = c ∧ R x y = c
      ∧ R y x = -c ∧ ∀ z, z ≠ x → z ≠ y → R x z = 0 ∧ R y z = 0 ∧ R z x = 0 ∧ R z y = 0 := by
  have h1 : (1 : ℂ) * conj 1 = 1 := by simp
  refine ⟨_, planeRotation_mem_specialUnitaryGroup hxy h1 (Real.pi / 4),
    (Real.sqrt 2 / 2 : ℝ), ofReal_ne_zero.2 (div_ne_zero (Real.sqrt_ne_zero'.2 two_pos)
      two_ne_zero), ?_, ?_, ?_, ?_, fun z hzx hzy => ?_⟩
  all_goals simp [planeRotation, hxy.symm, Real.cos_pi_div_four,
    Real.sin_pi_div_four, -Complex.ofReal_cos, -Complex.ofReal_sin, *, Ne.symm]

private theorem conj_apply_of_diagonal (R : Matrix α α ℂ) (d : α → ℂ) (x y : α) :
    (R * diagonal d * Rᴴ) x y = ∑ z, R x z * d z * conj (R y z) := by
  rw [Matrix.mul_apply]
  simp [mul_diagonal]

/-- A nonzero invariant space of traceless matrices contains an off-diagonal matrix unit. -/
private theorem exists_single_mem {W : Submodule ℂ (Matrix α α ℂ)}
    (hW : W ≤ tracelessMatrices α) (hinv : IsConjInvariant W) (h0 : W ≠ ⊥) :
    ∃ a b : α, a ≠ b ∧ single a b (1 : ℂ) ∈ W := by
  obtain ⟨X, hX, hX0⟩ := W.ne_bot_iff.1 h0
  by_cases hoff : ∃ x y, x ≠ y ∧ X x y ≠ 0
  · obtain ⟨x, y, hxy, h⟩ := hoff
    exact ⟨x, y, hxy, single_mem_of_apply_ne_zero hinv hX hxy h⟩
  have hdiag : X = diagonal fun z => X z z := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · rw [diagonal_apply_eq]
    · rw [diagonal_apply_ne _ hab]
      by_contra h
      exact hoff ⟨a, b, hab, h⟩
  have htr : ∑ z, X z z = 0 := mem_tracelessMatrices.1 (hW hX)
  obtain ⟨x, y, hxy⟩ : ∃ x y, X x x ≠ X y y := by
    by_contra hc
    have hc' : ∀ a b, X a a = X b b := fun a b => by
      by_contra h
      exact hc ⟨a, b, h⟩
    refine hX0 (hdiag.trans ?_)
    ext a b
    have : Nonempty α := ⟨a⟩
    have h1 : (Fintype.card α : ℂ) * X a a = 0 := by
      rw [← htr, Finset.sum_congr rfl fun z _ => hc' z a, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
    have h2 : X a a = 0 :=
      (mul_eq_zero.1 h1).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    rw [diagonal_apply, Matrix.zero_apply]
    split_ifs
    exacts [h2, rfl]
  have hne : x ≠ y := fun h => hxy (h ▸ rfl)
  obtain ⟨R, hR, c, hc0, hxx, hyy, hxy', hyx, hz⟩ := rotation_entries hne
  have hmem := hinv R hR X hX
  refine ⟨x, y, hne, single_mem_of_apply_ne_zero hinv hmem hne ?_⟩
  rw [hdiag, conj_apply_of_diagonal, Fintype.sum_eq_add x y hne]
  · rw [hxx, hyx, hxy', hyy, map_neg]
    have h : c * X x x * -conj c + c * X y y * conj c = c * conj c * (X y y - X x x) := by ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero hc0 ((map_ne_zero _).2 hc0)) (sub_ne_zero.2 (Ne.symm hxy))
  · intro z hz'
    rw [(hz z hz'.1 hz'.2).1, zero_mul, zero_mul]

/-- With `E_ab` an invariant space contains `E_aa - E_bb`. -/
private theorem single_sub_single_mem {W : Submodule ℂ (Matrix α α ℂ)}
    (hinv : IsConjInvariant W) {a b : α} (hab : a ≠ b) (h : single a b (1 : ℂ) ∈ W) :
    single a a (1 : ℂ) - single b b (1 : ℂ) ∈ W := by
  classical
  obtain ⟨R, hR, c, hc0, haa, hbb, hab', hba, hz⟩ := rotation_entries hab
  have hmem := conj_weightComponent_mem hinv (hinv R hR _ h) (a, a)
  have hentry : ∀ u v, (R * single a b (1 : ℂ) * Rᴴ) u v = R u a * conj (R v b) := by
    intro u v
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · rw [mul_single_apply_same, mul_one, conjTranspose_apply, Complex.star_def]
    · intro w _ hw
      rw [mul_single_apply_of_ne (hbj := hw), zero_mul]
    · simp
  have hclass : ∀ u v : α, (∀ t : {t : α → ℂ // IsTorus t},
      t.1 u * conj (t.1 v) = t.1 a * conj (t.1 a)) ↔ u = v := by
    intro u v
    refine ⟨fun h' => ?_, fun e t => by rw [e, t.2.unit, t.2.unit]⟩
    by_contra huv
    obtain ⟨h1, h2⟩ := eq_of_forall_isTorus huv (x := u) (y := v) (u := a) (v := a)
      fun t ht => (h' ⟨t, ht⟩).symm
    exact huv (h1.symm.trans h2)
  have heq : (Matrix.of fun u v => if ∀ t : {t : α → ℂ // IsTorus t},
      t.1 u * conj (t.1 v) = t.1 a * conj (t.1 a) then (R * single a b (1 : ℂ) * Rᴴ) u v
        else 0) = (c * conj c) • (single a a (1 : ℂ) - single b b 1) := by
    ext u v
    rw [Matrix.of_apply, hentry]
    simp only [hclass, Matrix.smul_apply, Matrix.sub_apply, single_apply, smul_eq_mul]
    rcases eq_or_ne u v with rfl | huv
    · rcases eq_or_ne u a with rfl | hua
      · simp [haa, hab', hab.symm]
      rcases eq_or_ne u b with rfl | hub
      · simp [hbb, hba, hab]
      · simp [(hz u hua hub).2.2.1, hua.symm, hub.symm]
    · have h1 : ¬ (a = u ∧ a = v) := fun e => huv (e.1.symm.trans e.2)
      have h2 : ¬ (b = u ∧ b = v) := fun e => huv (e.1.symm.trans e.2)
      simp [huv, h1, h2]
  rw [heq] at hmem
  have h0 : c * conj c ≠ 0 := mul_ne_zero hc0 ((map_ne_zero _).2 hc0)
  have h' := W.smul_mem (c * conj c)⁻¹ hmem
  rwa [inv_smul_smul₀ h0] at h'

/-- **The adjoint representation of `SU(n)` is irreducible**: a nonzero invariant subspace of the
traceless matrices is all of them. -/
theorem eq_tracelessMatrices_of_le {W : Submodule ℂ (Matrix α α ℂ)}
    (hW : W ≤ tracelessMatrices α) (hinv : IsConjInvariant W) (h0 : W ≠ ⊥) :
    W = tracelessMatrices α := by
  obtain ⟨a, b, hab, hE⟩ := exists_single_mem hW hinv h0
  have hoff : ∀ x y : α, x ≠ y → single x y (1 : ℂ) ∈ W := fun x y hxy =>
    single_mem_of_single_mem hinv hab hxy hE
  have hdiag : ∀ x : α, single x x (1 : ℂ) - single a a 1 ∈ W := by
    intro x
    rcases eq_or_ne x a with rfl | hx
    · rw [sub_self]
      exact W.zero_mem
    · exact single_sub_single_mem hinv hx (hoff x a hx)
  refine le_antisymm hW fun X hX => ?_
  have htr : ∑ z, X z z = 0 := mem_tracelessMatrices.1 hX
  have hsum : X = ∑ x, ∑ y, X x y
      • (single x y (1 : ℂ) - if x = y then single a a 1 else 0) := by
    have h1 : ∑ x, ∑ y, X x y • (if x = y then single a a (1 : ℂ) else 0) = 0 := by
      simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.sum_smul, htr, zero_smul]
    simp only [smul_sub, Finset.sum_sub_distrib, h1, sub_zero, ← single_eq_smul]
    exact matrix_eq_sum_single X
  rw [hsum]
  refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun y _ => W.smul_mem _ ?_
  split_ifs with h
  · exact h ▸ hdiag x
  · rw [sub_zero]
    exact hoff x y h

end PhysicsMath.Mathematics
