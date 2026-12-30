module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.Mathematics.MatrixOperatorDerivative
public import PhysicsMath.Mathematics.OperatorExponential
public import PhysicsMath.QuantumMechanics.DrivenSystems.SlowHeating
public import PhysicsMath.QuantumMechanics.Entropy.Gibbs
public import PhysicsMath.QuantumMechanics.ManyBody.Evolution

/-!
# No time crystal in the ground state

A finite lattice system with the Hamiltonian `H = ∑ Z, Φ Z`, whose terms act on at most `r` sites
and satisfy `∑_{Z ∋ x} ‖Φ Z‖ ≤ J` at every site, in a ground state `ψ`. Let
`M = ∑ₓ Mₓ` be a sum of one-site observables with `‖Mₓ‖ ≤ 1`, for instance the magnetization.
Then

`|⟨M(t) M⟩ - ⟨M²⟩| ≤ (|t|/2) ⟨[M, [H, M]]⟩ ≤ 2 r J |t| |Λ|`,

so the correlation of the density `M/|Λ|` with itself changes by at most `2 r J |t| / |Λ|`: in a
large system it does not depend on the time. A ground state cannot oscillate macroscopically
(Watanabe, Oshikawa). Units are such that `ħ = 1`, as in `ManyBody/Evolution.lean`.

## Physical assumptions
The Heisenberg evolution of `ManyBody`, which is derived from the Schrödinger equation. The
interaction describes the system. The ground state may be degenerate and no gap is assumed.

## Main results
- `norm_timeCorrelation_sub_le_commutator`: the bound by the double commutator
- `re_inner_double_commutator_le`: the double commutator is at most `4 r J |Λ|`
- `norm_timeCorrelation_sub_le`, `norm_densityCorrelation_sub_le`

## Not covered
Thermal states (Watanabe and Oshikawa also treat them), long-range interactions, excited states,
driven systems (see `KickedSpins.lean`).

## References
- H. Watanabe, M. Oshikawa, *Absence of Quantum Time Crystals*, Phys. Rev. Lett. **114**, 251603
  (2015)
-/

@[expose] public section

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.DrivenSystems

open PhysicsMath.QuantumMechanics.ManyBody PhysicsMath.QuantumMechanics.Entropy
open PhysicsMath.Mathematics

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

/-- The time correlation `⟨ψ, M(t) M ψ⟩` with `M(t) = e^{itH} M e^{-itH}`. -/
noncomputable def timeCorrelation (H : selfAdjoint (Op Q)) (M : Op Q)
    (ψ : EuclideanSpace ℂ (Config Q)) (t : ℝ) : ℂ :=
  ⟪ψ, toEuclideanCLM (𝕜 := ℂ) (heisenberg H t M * M) ψ⟫_ℂ

/-- **The correlation in a ground state is bounded by the double commutator**:
`|⟨M(t) M⟩ - ⟨M²⟩| ≤ (|t|/2) ⟨[M, [H, M]]⟩`. -/
theorem norm_timeCorrelation_sub_le_commutator {H : selfAdjoint (Op Q)} {M : Op Q}
    (hM : IsSelfAdjoint M) {ψ : EuclideanSpace ℂ (Config Q)} {E₀ : ℝ}
    (hψ : toEuclideanCLM (𝕜 := ℂ) (H : Op Q) ψ = (E₀ : ℂ) • ψ)
    (hmin : ∀ v : EuclideanSpace ℂ (Config Q),
      E₀ * ‖v‖ ^ 2 ≤ (⟪v, toEuclideanCLM (𝕜 := ℂ) (H : Op Q) v⟫_ℂ).re) (t : ℝ) :
    ‖timeCorrelation H M ψ t - timeCorrelation H M ψ 0‖
      ≤ |t| / 2 * (⟪ψ, toEuclideanCLM (𝕜 := ℂ)
          (M * commutatorMap (H : Op Q) M - commutatorMap (H : Op Q) M * M) ψ⟫_ℂ).re := by
  set T := toEuclideanCLM (𝕜 := ℂ) (n := Config Q) with hT
  set Hop := toObservable H with hHop
  set b := energyBasis Hop with hb
  set E := energies Hop with hE
  set φ := T M ψ with hφ
  have hHb : ∀ n, T (H : Op Q) (b n) = (E n : ℂ) • b n := fun n => apply_energyBasis Hop n
  have hsa : ∀ {B : Op Q}, IsSelfAdjoint B → ∀ x y : EuclideanSpace ℂ (Config Q),
      ⟪T B x, y⟫_ℂ = ⟪x, T B y⟫_ℂ := fun {B} hB x y => by
    have h : IsSelfAdjoint (T B) := by rw [IsSelfAdjoint, ← map_star, hB.star_eq]
    exact h.isSymmetric x y
  have hexp : ∀ (s : ℝ) (v : EuclideanSpace ℂ (Config Q)) (ε : ℝ),
      T (H : Op Q) v = (ε : ℂ) • v →
      T (propagator H s : Op Q) v = Complex.exp (Complex.I * (s * ε : ℝ)) • v := by
    intro s v ε hv
    have hcont : Continuous T := continuous_toEuclideanCLM continuous_id
    let +nondep : NormedAlgebra ℚ (Op Q) := .restrictScalars ℚ ℂ (Op Q)
    rw [coe_propagator, map_exp T hcont]
    refine exp_apply_of_apply_eq_smul ?_
    rw [← Complex.coe_smul, smul_smul, map_smul, _root_.smul_apply, hv, smul_smul]
    push_cast
    ring_nf
  -- the correlation as a sum over energy eigenstates
  have hsum : ∀ s : ℝ, timeCorrelation H M ψ s
      = ∑ n, (‖⟪b n, φ⟫_ℂ‖ ^ 2 : ℝ) * Complex.exp (Complex.I * (-s * (E n - E₀) : ℝ)) := by
    intro s
    have hU : IsSelfAdjoint M := hM
    have hadj : ∀ x y : EuclideanSpace ℂ (Config Q),
        ⟪x, T (propagator H s : Op Q) y⟫_ℂ = ⟪T (propagator H (-s) : Op Q) x, y⟫_ℂ := by
      intro x y
      rw [← star_propagator, map_star, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
    have h1 : timeCorrelation H M ψ s
        = Complex.exp (Complex.I * (s * E₀ : ℝ)) * ⟪φ, T (propagator H (-s) : Op Q) φ⟫_ℂ := by
      rw [timeCorrelation, heisenberg_apply, star_propagator, map_mul, map_mul, map_mul,
        mul_apply_eq_comp, mul_apply_eq_comp, mul_apply_eq_comp, ← hφ, hadj, hexp (-s) ψ E₀ hψ,
        inner_smul_left, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← hsa hM, ← hφ]
      congr 2
      push_cast
      ring
    rw [h1]
    have hφsum : T (propagator H (-s) : Op Q) φ
        = ∑ n, ⟪b n, φ⟫_ℂ • T (propagator H (-s) : Op Q) (b n) := by
      conv_lhs => rw [← b.sum_repr' φ]
      simp only [map_sum, map_smul]
    rw [hφsum, inner_sum, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    have h2 : ⟪φ, b n⟫_ℂ * ⟪b n, φ⟫_ℂ = ((‖⟪b n, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm φ, Complex.conj_mul', Complex.ofReal_pow]
    have h3 : Complex.exp (Complex.I * (s * E₀ : ℝ)) * Complex.exp (Complex.I * (-s * E n : ℝ))
        = Complex.exp (Complex.I * (-s * (E n - E₀) : ℝ)) := by
      rw [← Complex.exp_add]
      push_cast
      ring_nf
    rw [hexp (-s) (b n) (E n) (hHb n), inner_smul_right, inner_smul_right, ← h2, ← h3]
    ring
  have hE0 : ∀ n, 0 ≤ E n - E₀ := fun n => by
    have h := hmin (b n)
    rw [hHb, inner_smul_right, inner_self_eq_norm_sq_to_K, b.norm_eq_one] at h
    simpa using h
  -- the mean energy of `M ψ`
  have henergy : ∑ n, ‖⟪b n, φ⟫_ℂ‖ ^ 2 * (E n - E₀)
      = (⟪φ, T (H : Op Q) φ⟫_ℂ).re - E₀ * ‖φ‖ ^ 2 := by
    have h1 : (⟪φ, T (H : Op Q) φ⟫_ℂ).re = ∑ n, ‖⟪b n, φ⟫_ℂ‖ ^ 2 * E n := by
      rw [← b.sum_inner_mul_inner φ (T (H : Op Q) φ), Complex.re_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [← hsa H.2 (b n), hHb, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm φ,
        mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re, mul_comm]
    rw [h1, ← b.sum_sq_norm_inner_right φ, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun n _ => by ring
  have hcomm : (⟪ψ, T (M * commutatorMap (H : Op Q) M - commutatorMap (H : Op Q) M * M) ψ⟫_ℂ).re
      = 2 * ((⟪φ, T (H : Op Q) φ⟫_ℂ).re - E₀ * ‖φ‖ ^ 2) := by
    have h1 : ⟪ψ, T (M * ((H : Op Q) * M)) ψ⟫_ℂ = ⟪φ, T (H : Op Q) φ⟫_ℂ := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← hsa hM]
    have h2 : ⟪ψ, T (M * (M * (H : Op Q))) ψ⟫_ℂ = ((E₀ * ‖φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← hsa hM, hψ, map_smul,
        inner_smul_right, ← hφ, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have h3 : ⟪ψ, T ((H : Op Q) * M * M) ψ⟫_ℂ = ((E₀ * ‖φ‖ ^ 2 : ℝ) : ℂ) := by
      rw [map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp, ← hsa H.2, hψ, inner_smul_left,
        Complex.conj_ofReal, ← hsa hM, ← hφ, inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
    have e : M * commutatorMap (H : Op Q) M - commutatorMap (H : Op Q) M * M
        = M * ((H : Op Q) * M) - M * (M * (H : Op Q))
          - ((H : Op Q) * M * M - M * ((H : Op Q) * M)) := by
      rw [commutatorMap_apply, mul_sub, sub_mul, mul_assoc M (H : Op Q) M]
    rw [e, map_sub, map_sub, map_sub, _root_.sub_apply, _root_.sub_apply, _root_.sub_apply,
      inner_sub_right, inner_sub_right, inner_sub_right, h1, h2, h3, Complex.sub_re,
      Complex.sub_re, Complex.sub_re, Complex.ofReal_re]
    ring
  rw [hcomm, ← mul_assoc, div_mul_cancel₀ _ (two_ne_zero' ℝ), ← henergy, mul_sum, hsum, hsum,
    ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [neg_zero, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hE0 n)]

/-! ### The double commutator of a sum of one-site observables -/

variable {Φ : Interaction Q} {J : ℝ} {r : ℕ} {M : Λ → Op Q}

/-- **The double commutator grows only like the number of sites**:
`‖[M, [H, M]]‖ ≤ 4 r J |Λ|` for `M = ∑ₓ Mₓ`. -/
theorem norm_double_commutator_le (hr : ∀ Z, r < Z.card → Φ.term Z = 0)
    (hJ : ∀ x, ∑ Z with x ∈ Z, ‖Φ.term Z‖ ≤ J) (hM : ∀ x, IsSupportedOn {x} (M x))
    (hMn : ∀ x, ‖M x‖ ≤ 1) :
    ‖(∑ x, M x) * commutatorMap (Φ.hamiltonian : Op Q) (∑ x, M x)
        - commutatorMap (Φ.hamiltonian : Op Q) (∑ x, M x) * ∑ x, M x‖
      ≤ 4 * r * J * Fintype.card Λ := by
  set S := ∑ x, M x with hS
  set D : Op Q → Op Q := fun B => S * commutatorMap B S - commutatorMap B S * S with hD
  have hsplit : D (Φ.hamiltonian : Op Q) = ∑ Z, D (Φ.term Z) := by
    simp only [hD, commutatorMap_apply]
    change S * ((∑ Z, Φ.term Z) * S - S * ∑ Z, Φ.term Z)
      - ((∑ Z, Φ.term Z) * S - S * ∑ Z, Φ.term Z) * S = _
    simp only [sum_mul, mul_sum, ← sum_sub_distrib]
  -- only the sites of `Z` contribute
  have hterm : ∀ Z, ‖D (Φ.term Z)‖ ≤ 4 * r * (Z.card * ‖Φ.term Z‖) := by
    intro Z
    rcases lt_or_ge r Z.card with hZ | hZ
    · have h0 : D (Φ.term Z) = 0 := by
        simp only [hD, commutatorMap_apply, hr Z hZ, zero_mul, mul_zero, sub_self]
      rw [h0, norm_zero, hr Z hZ, norm_zero, mul_zero, mul_zero]
    set SZ := ∑ x ∈ Z, M x with hSZ
    set Sc := ∑ x ∈ Zᶜ, M x with hSc
    have hSsplit : S = SZ + Sc := (sum_add_sum_compl Z M).symm
    have hcomm : ∀ B : Op Q, IsSupportedOn Z B → Commute B Sc := fun B hB =>
      Commute.sum_right _ _ _ fun x hx =>
        hB.commute (hM x) (disjoint_singleton_right.2 (mem_compl.1 hx))
    have hSZs : IsSupportedOn Z SZ := .sum fun x hx => (hM x).mono (singleton_subset_iff.2 hx)
    set C := commutatorMap (Φ.term Z) SZ with hC
    have hCs : IsSupportedOn Z C := by
      rw [hC, commutatorMap_apply, sub_eq_add_neg, ← neg_one_smul ℂ (SZ * Φ.term Z)]
      exact ((Φ.supported Z).mul hSZs).add ((hSZs.mul (Φ.supported Z)).smul _)
    have h1 : commutatorMap (Φ.term Z) S = C := by
      rw [hC, commutatorMap_apply, commutatorMap_apply, hSsplit, mul_add, add_mul,
        (hcomm _ (Φ.supported Z)).eq]
      abel
    have h2 : D (Φ.term Z) = commutatorMap SZ C := by
      simp only [hD, h1]
      rw [commutatorMap_apply, hSsplit, add_mul, mul_add, (hcomm _ hCs).eq]
      abel
    have hSZn : ‖SZ‖ ≤ Z.card := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun x _ => hMn x).trans_eq ?_)
      rw [sum_const, nsmul_one]
    have hCn : ‖C‖ ≤ 2 * ‖Φ.term Z‖ * Z.card :=
      (norm_commutatorMap_le _ _).trans (mul_le_mul_of_nonneg_left hSZn (by positivity))
    rw [h2]
    refine (norm_commutatorMap_le _ _).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hSZn two_pos.le) hCn (norm_nonneg _)
      (by positivity)).trans ?_
    have h3 : (Z.card : ℝ) ≤ r := Nat.cast_le.2 hZ
    have h4 := mul_le_mul_of_nonneg_right h3
      (show 0 ≤ 4 * ((Z.card : ℝ) * ‖Φ.term Z‖) by positivity)
    linarith
  -- count every set once for each of its sites
  have hcount : ∑ Z, (Z.card : ℝ) * ‖Φ.term Z‖ ≤ Fintype.card Λ * J := by
    have h : ∑ Z, (Z.card : ℝ) * ‖Φ.term Z‖ = ∑ x, ∑ Z with x ∈ Z, ‖Φ.term Z‖ := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun Z _ => ?_
      rw [← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul]
    rw [h, ← nsmul_eq_mul]
    exact sum_le_card_nsmul univ _ J fun x _ => hJ x
  change ‖D (Φ.hamiltonian : Op Q)‖ ≤ _
  rw [hsplit]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun Z _ => hterm Z).trans ?_)
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hcount (by positivity)).trans_eq (by ring)

/-- **No time crystal in the ground state** (Watanabe, Oshikawa):
`|⟨M(t) M⟩ - ⟨M²⟩| ≤ 2 r J |t| |Λ|`. -/
theorem norm_timeCorrelation_sub_le (hr : ∀ Z, r < Z.card → Φ.term Z = 0)
    (hJ : ∀ x, ∑ Z with x ∈ Z, ‖Φ.term Z‖ ≤ J) (hM : ∀ x, IsSupportedOn {x} (M x))
    (hMs : ∀ x, IsSelfAdjoint (M x)) (hMn : ∀ x, ‖M x‖ ≤ 1)
    {ψ : EuclideanSpace ℂ (Config Q)} (hψn : ‖ψ‖ = 1) {E₀ : ℝ}
    (hψ : toEuclideanCLM (𝕜 := ℂ) (Φ.hamiltonian : Op Q) ψ = (E₀ : ℂ) • ψ)
    (hmin : ∀ v : EuclideanSpace ℂ (Config Q), E₀ * ‖v‖ ^ 2
      ≤ (⟪v, toEuclideanCLM (𝕜 := ℂ) (Φ.hamiltonian : Op Q) v⟫_ℂ).re) (t : ℝ) :
    ‖timeCorrelation Φ.hamiltonian (∑ x, M x) ψ t
        - timeCorrelation Φ.hamiltonian (∑ x, M x) ψ 0‖
      ≤ 2 * r * J * |t| * Fintype.card Λ := by
  refine (norm_timeCorrelation_sub_le_commutator
    (isSelfAdjoint_sum _ fun x _ => hMs x) hψ hmin t).trans ?_
  set D := (∑ x, M x) * commutatorMap (Φ.hamiltonian : Op Q) (∑ x, M x)
    - commutatorMap (Φ.hamiltonian : Op Q) (∑ x, M x) * ∑ x, M x with hD
  have h : (⟪ψ, toEuclideanCLM (𝕜 := ℂ) D ψ⟫_ℂ).re ≤ 4 * r * J * Fintype.card Λ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hψn, one_mul]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hψn, mul_one, ← cstar_norm_def]
    exact norm_double_commutator_le hr hJ hM hMn
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

/-- **The correlation of a density does not depend on time in a large system**: for
`m = M/|Λ|`, `|⟨m(t) m⟩ - ⟨m²⟩| ≤ 2 r J |t| / |Λ|`. -/
theorem norm_densityCorrelation_sub_le (hr : ∀ Z, r < Z.card → Φ.term Z = 0)
    (hJ : ∀ x, ∑ Z with x ∈ Z, ‖Φ.term Z‖ ≤ J) (hM : ∀ x, IsSupportedOn {x} (M x))
    (hMs : ∀ x, IsSelfAdjoint (M x)) (hMn : ∀ x, ‖M x‖ ≤ 1)
    {ψ : EuclideanSpace ℂ (Config Q)} (hψn : ‖ψ‖ = 1) {E₀ : ℝ}
    (hψ : toEuclideanCLM (𝕜 := ℂ) (Φ.hamiltonian : Op Q) ψ = (E₀ : ℂ) • ψ)
    (hmin : ∀ v : EuclideanSpace ℂ (Config Q), E₀ * ‖v‖ ^ 2
      ≤ (⟪v, toEuclideanCLM (𝕜 := ℂ) (Φ.hamiltonian : Op Q) v⟫_ℂ).re) (t : ℝ) :
    ‖timeCorrelation Φ.hamiltonian (∑ x, M x) ψ t / (Fintype.card Λ : ℂ) ^ 2
        - timeCorrelation Φ.hamiltonian (∑ x, M x) ψ 0 / (Fintype.card Λ : ℂ) ^ 2‖
      ≤ 2 * r * J * |t| / Fintype.card Λ := by
  rw [← sub_div, norm_div, norm_pow, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right
    (norm_timeCorrelation_sub_le hr hJ hM hMs hMn hψn hψ hmin t) (sq_nonneg _)).trans_eq ?_
  rcases eq_or_ne (Fintype.card Λ : ℝ) 0 with h | h
  · rw [h]
    simp
  · field_simp

end PhysicsMath.QuantumMechanics.DrivenSystems
