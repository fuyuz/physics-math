module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import PhysicsMath.QuantumMechanics.Computation.Register

/-!
# Grover's search

`N` items, the basis states of a register, of which the set `S` of `M ≥ 1` items is marked. One
round of the search is the oracle, which changes the sign of the marked items, followed by the
reflection at the uniform superposition. With `sin² θ = M/N` the state after `k` rounds is known
exactly, and a measurement gives a marked item with the probability `sin² ((2k + 1) θ)`.

## Physical assumptions
None beyond the postulates of quantum mechanics. That the set of marked items can be called as the
unitary operator `markOracle S` is an input that describes the system.

## Main definitions
- `markOracle S`, `diffusion α`, `groverStep S`, `groverState S k`
- `groverAngle S`: the angle `θ = arcsin √(M/N)`

## Main results
- `groverState_apply`: the state after `k` rounds
- `born_groverState`: **the probability of a marked item is `sin² ((2k + 1) θ)`**
- `born_groverState_optimal`: with `k = ⌊π/(4θ)⌋` rounds it is at least `1 - M/N`
- `groverRounds_le`: this number of rounds is at most `(π/4) √(N/M)`

## Not covered
The number of elementary gates of the two reflections; an unknown number of marked items.

## References
- L. K. Grover, *Quantum Mechanics Helps in Searching for a Needle in a Haystack*, Phys. Rev. Lett.
  79, 325 (1997), doi 10.1103/PhysRevLett.79.325
-/

@[expose] public section

open scoped InnerProductSpace
open Real

namespace PhysicsMath.QuantumMechanics.Computation

open Foundations Mathematics

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The oracle of the marked set `S`: it changes the sign of the marked basis states. -/
noncomputable def markOracle (S : Finset α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  diagonalUnitary (fun x => if x ∈ S then -1 else 1) fun x => by split <;> simp

/-- The oracle changes the sign of the components of the marked items. -/
theorem markOracle_apply (S : Finset α) (ψ : EuclideanSpace ℂ α) (x : α) :
    markOracle S ψ x = if x ∈ S then -ψ x else ψ x := by
  rw [markOracle, diagonalUnitary_apply]
  split <;> simp

variable (α) in
/-- The uniform superposition of all items. -/
noncomputable def uniformVec : EuclideanSpace ℂ α :=
  WithLp.toLp 2 fun _ => ((√(Fintype.card α))⁻¹ : ℝ)

omit [DecidableEq α] in
/-- The uniform superposition is a unit vector. -/
theorem norm_uniformVec [Nonempty α] : ‖uniformVec α‖ = 1 := by
  have h : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hsq : ‖uniformVec α‖ ^ 2 = 1 := by
    simp only [uniformVec, EuclideanSpace.norm_sq_eq, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, inv_pow, Real.sq_sqrt h.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq

variable (α) in
/-- The reflection at the uniform superposition, `2 |u⟩⟨u| - 1`. -/
noncomputable def diffusion : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  (ℂ ∙ uniformVec α).reflection

omit [DecidableEq α] in
/-- The reflection at the uniform superposition maps each component to twice the mean minus
itself. -/
theorem diffusion_apply (ψ : EuclideanSpace ℂ α) (x : α) :
    diffusion α ψ x = 2 * ((∑ y, ψ y) / Fintype.card α) - ψ x := by
  have : Nonempty α := ⟨x⟩
  have h : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hs : ((√(Fintype.card α) : ℝ) : ℂ)⁻¹ * ((√(Fintype.card α) : ℝ) : ℂ)⁻¹
      = (Fintype.card α : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h.le, Complex.ofReal_natCast]
  have hin : ⟪uniformVec α, ψ⟫_ℂ = ((√(Fintype.card α) : ℝ) : ℂ)⁻¹ * ∑ y, ψ y := by
    simp only [uniformVec, PiLp.inner_apply, RCLike.inner_apply, Finset.mul_sum,
      Complex.ofReal_inv]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_inv₀, Complex.conj_ofReal, mul_comm]
  rw [diffusion, Submodule.reflection_apply,
    Submodule.starProjection_unit_singleton ℂ norm_uniformVec, hin]
  simp only [uniformVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, Complex.ofReal_inv]
  rw [div_eq_mul_inv, ← hs]
  ring

/-- One round of Grover's search: the oracle, then the reflection at the uniform state. -/
noncomputable def groverStep (S : Finset α) :
    EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α :=
  (markOracle S).trans (diffusion α)

/-- The state after `k` rounds, starting from the uniform superposition. -/
noncomputable def groverState (S : Finset α) (k : ℕ) : EuclideanSpace ℂ α :=
  (groverStep S)^[k] (uniformVec α)

/-- The state after `k` rounds is a unit vector. -/
theorem norm_groverState {S : Finset α} (hS : S.Nonempty) (k : ℕ) : ‖groverState S k‖ = 1 := by
  have : Nonempty α := ⟨hS.choose⟩
  induction k with
  | zero => exact norm_uniformVec
  | succ k ih =>
    rw [groverState, Function.iterate_succ_apply', ← groverState, LinearIsometryEquiv.norm_map, ih]

/-- The angle `θ` with `sin² θ = M/N`. -/
noncomputable def groverAngle (S : Finset α) : ℝ := arcsin √((S.card : ℝ) / Fintype.card α)

omit [DecidableEq α] in
/-- `sin θ = √(M/N)`. -/
theorem sin_groverAngle (S : Finset α) : sin (groverAngle S) = √((S.card : ℝ) / Fintype.card α) :=
  sin_arcsin (by linarith [sqrt_nonneg ((S.card : ℝ) / Fintype.card α)])
    (sqrt_le_one.mpr (div_le_one_of_le₀ (by exact_mod_cast S.card_le_univ) (Nat.cast_nonneg _)))

omit [DecidableEq α] in
/-- `cos² θ = 1 - M/N`. -/
theorem cos_sq_groverAngle (S : Finset α) :
    cos (groverAngle S) ^ 2 = 1 - (S.card : ℝ) / Fintype.card α := by
  rw [cos_sq', sin_groverAngle, sq_sqrt (by positivity)]

omit [DecidableEq α] in
/-- `sin θ = √M/√N`, and `cos θ = √(N - M)/√N`. -/
theorem sin_cos_groverAngle [Nonempty α] (S : Finset α) :
    sin (groverAngle S) = √(S.card : ℝ) / √(Fintype.card α) ∧
      cos (groverAngle S) = √((Fintype.card α : ℝ) - S.card) / √(Fintype.card α) := by
  refine ⟨by rw [sin_groverAngle, sqrt_div (Nat.cast_nonneg _)], ?_⟩
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hMN : (S.card : ℝ) ≤ Fintype.card α := by exact_mod_cast S.card_le_univ
  rw [← sqrt_div (sub_nonneg.mpr hMN), sub_div, div_self hN.ne', ← cos_sq_groverAngle,
    sqrt_sq]
  exact cos_nonneg_of_mem_Icc ⟨le_trans (by linarith [pi_pos])
    (arcsin_nonneg.mpr (sqrt_nonneg _)), arcsin_le_pi_div_two _⟩

/-- One round turns the pair of amplitudes `(a, b)` of marked and unmarked items into
`(2m + a, 2m - b)`, where `m` is the mean after the oracle. -/
theorem groverStep_toLp (S : Finset α) (a b : ℂ) :
    groverStep S (WithLp.toLp 2 fun x => if x ∈ S then a else b)
      = WithLp.toLp 2 fun x =>
          if x ∈ S then
            2 * ((((Fintype.card α : ℂ) - S.card) * b - S.card * a) / Fintype.card α) + a
          else 2 * ((((Fintype.card α : ℂ) - S.card) * b - S.card * a) / Fintype.card α) - b := by
  have horacle : markOracle S (WithLp.toLp 2 fun x => if x ∈ S then a else b)
      = WithLp.toLp 2 fun x => if x ∈ S then -a else b := by
    ext x
    rw [markOracle_apply]
    split <;> simp [*]
  have hsum : (∑ x, if x ∈ S then -a else b)
      = ((Fintype.card α : ℂ) - S.card) * b - S.card * a := by
    rw [Finset.sum_ite, Finset.filter_univ_mem, Finset.filter_notMem_eq_sdiff,
      Finset.sum_const, Finset.sum_const, Finset.card_univ_sdiff,
      nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub S.card_le_univ]
    ring
  ext x
  rw [groverStep, LinearIsometryEquiv.trans_apply, horacle, diffusion_apply]
  simp only [hsum]
  split <;> simp [*]

/-- The rotation by `2θ` of the amplitude of the marked items. -/
private theorem marked_rotation {N M sM sN sU s c t cθ : ℝ} (hN : N = sN ^ 2) (hM : M = sM ^ 2)
    (hU : N - M = sU ^ 2) (hsM : sM ≠ 0) (hsN : sN ≠ 0) (hsU : sU ≠ 0) (ht : t = sM / sN)
    (hc : cθ = sU / sN) :
    2 * (((N - M) * (c / sU) - M * (s / sM)) / N) + s / sM
      = (s * (1 - 2 * t ^ 2) + c * (2 * t * cθ)) / sM ∧
    2 * (((N - M) * (c / sU) - M * (s / sM)) / N) - c / sU
      = (c * (1 - 2 * t ^ 2) - s * (2 * t * cθ)) / sU := by
  have hNM : sN ^ 2 = sM ^ 2 + sU ^ 2 := by linear_combination -hN + hM + hU
  rw [hU, hM, hN, ht, hc]
  constructor
  · field_simp
    ring
  · field_simp
    linear_combination (-2 * c) * hNM

/-- **The state after `k` rounds**: the marked items have the amplitude `sin ((2k+1) θ)/√M` and
the others `cos ((2k+1) θ)/√(N - M)`. -/
theorem groverState_apply {S : Finset α} (hS : S.Nonempty) (k : ℕ) :
    groverState S k = WithLp.toLp 2 fun x =>
      if x ∈ S then ((sin ((2 * k + 1) * groverAngle S) / √(S.card : ℝ) : ℝ) : ℂ)
      else ((cos ((2 * k + 1) * groverAngle S) / √((Fintype.card α : ℝ) - S.card) : ℝ) : ℂ) := by
  have : Nonempty α := ⟨hS.choose⟩
  obtain ⟨hsin, hcos⟩ := sin_cos_groverAngle S
  have hN : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hM : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hsM : √(S.card : ℝ) ≠ 0 := (sqrt_pos.mpr hM).ne'
  have hsN : √(Fintype.card α : ℝ) ≠ 0 := (sqrt_pos.mpr hN).ne'
  have hU : ∀ x, x ∉ S → √((Fintype.card α : ℝ) - S.card) ≠ 0 := fun x hx => by
    have : S.card < Fintype.card α := Finset.card_lt_univ_of_notMem hx
    exact (sqrt_pos.mpr (sub_pos.mpr (by exact_mod_cast this))).ne'
  induction k with
  | zero =>
    ext x
    change uniformVec α x = _
    simp only [uniformVec, Nat.cast_zero, mul_zero, zero_add, one_mul]
    split_ifs with hx
    · rw [hsin, div_right_comm, div_self hsM, one_div]
    · rw [hcos, div_right_comm, div_self (hU x hx), one_div]
  | succ k ih =>
    rw [groverState, Function.iterate_succ_apply', ← groverState, ih, groverStep_toLp]
    ext x
    have hang : (2 * ((k + 1 : ℕ) : ℝ) + 1) * groverAngle S
        = (2 * k + 1) * groverAngle S + 2 * groverAngle S := by
      push_cast
      ring
    have hc2 : cos (2 * groverAngle S) = 1 - 2 * sin (groverAngle S) ^ 2 := by
      rw [cos_two_mul, cos_sq']
      ring
    simp only [hang, sin_add, cos_add, hc2, sin_two_mul]
    set φ := (2 * (k : ℝ) + 1) * groverAngle S
    split_ifs with hx
    · by_cases hUz : √((Fintype.card α : ℝ) - S.card) = 0
      · have hMN : (S.card : ℝ) = Fintype.card α := by
          have h := sqrt_eq_zero'.mp hUz
          have h' : (S.card : ℝ) ≤ Fintype.card α := by exact_mod_cast S.card_le_univ
          linarith
        have h1 : sin (groverAngle S) = 1 := by
          rw [hsin, hMN, div_self hsN]
        have h0 : cos (groverAngle S) = 0 := by rw [hcos, hUz, zero_div]
        have hMN' : (S.card : ℂ) = Fintype.card α := by exact_mod_cast hMN
        have hNc : (Fintype.card α : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        rw [h1, h0, hMN']
        push_cast
        field_simp
        ring
      · have h := (marked_rotation (sq_sqrt hN.le).symm (sq_sqrt hM.le).symm
          (sq_sqrt (sub_nonneg.mpr (show (S.card : ℝ) ≤ Fintype.card α by
            exact_mod_cast S.card_le_univ))).symm hsM hsN hUz hsin hcos
        (s := sin φ) (c := cos φ)).1
        exact_mod_cast h
    · have h := (marked_rotation (sq_sqrt hN.le).symm (sq_sqrt hM.le).symm
        (sq_sqrt (sub_nonneg.mpr (show (S.card : ℝ) ≤ Fintype.card α by
          exact_mod_cast S.card_le_univ))).symm hsM hsN (hU x hx) hsin hcos
        (s := sin φ) (c := cos φ)).2
      exact_mod_cast h

/-- **Grover's search**: after `k` rounds the probability of a marked item is
`sin² ((2k + 1) θ)`, exactly. -/
theorem born_groverState {S : Finset α} (hS : S.Nonempty) (k : ℕ) {p : α → ℝ}
    (hp : IsBornDistribution (readRegister id) ⟨groverState S k, norm_groverState hS k⟩ p) :
    ∑ x ∈ S, p x = sin ((2 * k + 1) * groverAngle S) ^ 2 := by
  have hM : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have h : ∀ x ∈ S, p x = sin ((2 * k + 1) * groverAngle S) ^ 2 / S.card := fun x hx => by
    rw [hp.computational_apply]
    change ‖groverState S k x‖ ^ 2 = _
    rw [groverState_apply hS]
    simp only [ite_eq_left hx, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, sq_sqrt hM.le]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The number of rounds `⌊π/(4θ)⌋`. -/
noncomputable def groverRounds (S : Finset α) : ℕ := ⌊π / (4 * groverAngle S)⌋₊

omit [DecidableEq α] in
/-- The angle is positive when there is a marked item. -/
theorem groverAngle_pos {S : Finset α} (hS : S.Nonempty) : 0 < groverAngle S := by
  have : Nonempty α := ⟨hS.choose⟩
  exact arcsin_pos.mpr (sqrt_pos.mpr (div_pos (by exact_mod_cast hS.card_pos)
    (by exact_mod_cast Fintype.card_pos)))

/-- After `⌊π/(4θ)⌋` rounds a marked item is found with probability at least `1 - M/N`. -/
theorem born_groverState_optimal {S : Finset α} (hS : S.Nonempty) {p : α → ℝ}
    (hp : IsBornDistribution (readRegister id)
      ⟨groverState S (groverRounds S), norm_groverState hS _⟩ p) :
    1 - (S.card : ℝ) / Fintype.card α ≤ ∑ x ∈ S, p x := by
  rw [born_groverState hS _ hp, ← cos_sq_groverAngle]
  have hθ := groverAngle_pos hS
  have hθ2 : groverAngle S ≤ π / 2 := arcsin_le_pi_div_two _
  have h4 : (0 : ℝ) < 4 * groverAngle S := by positivity
  have hlo := (le_div_iff₀ h4).mp (Nat.floor_le (div_nonneg pi_pos.le h4.le))
  have hhi := (div_lt_iff₀ h4).mp (Nat.lt_floor_add_one (π / (4 * groverAngle S)))
  rw [← groverRounds] at hlo hhi
  set d := (2 * (groverRounds S : ℝ) + 1) * groverAngle S - π / 2 with hd
  have hd1 : |d| ≤ groverAngle S := abs_le.mpr ⟨by rw [hd]; linarith, by rw [hd]; linarith⟩
  have hsin : sin ((2 * (groverRounds S : ℝ) + 1) * groverAngle S) = cos |d| := by
    rw [cos_abs, hd, cos_sub_pi_div_two]
  rw [hsin]
  refine pow_le_pow_left₀ (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hθ2⟩) ?_ 2
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hd1

omit [DecidableEq α] in
/-- **The number of rounds is at most `(π/4) √(N/M)`.** -/
theorem groverRounds_le {S : Finset α} (hS : S.Nonempty) :
    (groverRounds S : ℝ) ≤ π / 4 * √((Fintype.card α : ℝ) / S.card) := by
  have : Nonempty α := ⟨hS.choose⟩
  have hθ := groverAngle_pos hS
  have hs : 0 < √((S.card : ℝ) / Fintype.card α) := by
    have h1 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
    have h2 : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    positivity
  refine (Nat.floor_le (by positivity)).trans ?_
  have hle : √((S.card : ℝ) / Fintype.card α) ≤ groverAngle S := by
    rw [← sin_groverAngle]
    exact sin_le hθ.le
  rw [← inv_div (S.card : ℝ), sqrt_inv, ← div_eq_mul_inv, div_div]
  exact div_le_div_of_nonneg_left pi_pos.le (by positivity) (by linarith)

end PhysicsMath.QuantumMechanics.Computation
