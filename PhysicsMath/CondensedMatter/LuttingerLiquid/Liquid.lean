module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import PhysicsMath.CondensedMatter.LuttingerLiquid.Densities
public import PhysicsMath.CondensedMatter.Superfluidity.Bogoliubov

/-!
# The Luttinger liquid

Right and left movers with a filled sea each, and an interaction of their densities: with the
constant `g₄` between particles of the same direction and `g₂` between opposite directions (in units
of `2π`). For every momentum `q > 0` (in units of `2π/L`) the energy is, with `b = ρ_R(-q)/√q` and
`d` the corresponding operator of the left movers for the momentum `-q`,

`H_q = q [(v + g₄)(b'b + d'd) + g₂ (b'd' + bd)]`.

For `|g₂| < v + g₄` Bogoliubov's transformation gives `H_q = q [u(B'B + D'D) + u - (v + g₄)]` with
`u = √((v + g₄)² - g₂²)`: **all excitations are density waves with one velocity `u`**.

## Physical assumptions
- The canonical anticommutation relations and the filled seas of `FilledSea.lean`. Left movers are
  described like right movers, with the levels counted by the momentum in their own direction.
- The **linear dispersion** `±v · 2πl/L` (an approximation near the two Fermi points).
- The **interaction of densities** with constants `g₂`, `g₄` which do not depend on the momentum:
  an input. A real interaction is cut off at large momenta; here every momentum is treated by
  itself, and backscattering and umklapp processes are left out.
- For the zero modes: the added particles interact with the same constants `g₂`, `g₄` (an input).

## Main results
- `isTwoModes_chiralities`: the density waves of the two directions are independent oscillators
- `pairHamiltonian_eq_densities`: `H_q` in terms of densities
- `pairHamiltonian_eq_diagonal`: the diagonal form, `lie_pairHamiltonian_creation`: the quanta of
  `B'` have the energy `q u`
- `luttingerVelocity_div_K`, `luttingerVelocity_mul_K`: `u/K = v + g₄ + g₂`, `uK = v + g₄ - g₂`
- `zeroModeEnergy_eq`, `haldane_relations`: `v_N = u/K`, `v_J = uK`, so that compressibility and
  response to a flux determine `u` and `K`

## Not covered
The sum over all momenta, and the renormalization of the ground state energy that a cutoff makes
finite; the fermion field.

## References
- J. M. Luttinger, *An Exactly Soluble Model of a Many-Fermion System*, J. Math. Phys. **4**,
  1154 (1963)
- D. C. Mattis, E. H. Lieb, *Exact Solution of a Many-Fermion System and Its Associated Boson
  Field*, J. Math. Phys. **6**, 304 (1965)
- F. D. M. Haldane, *'Luttinger liquid theory' of one-dimensional quantum fluids. I*, J. Phys. C
  **14**, 2585 (1981)
-/

@[expose] public section

open Real PhysicsMath.CondensedMatter.Superfluidity
open scoped TensorProduct

namespace PhysicsMath.CondensedMatter.LuttingerLiquid

variable {v g₄ g₂ : ℝ}

/-! ### The oscillators of the two directions -/

section Chiralities

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {c₁ c₁' : ℤ → Module.End ℂ V} {c₂ c₂' : ℤ → Module.End ℂ W} {q : ℤ}

/-- **The density waves of right and left movers are independent oscillators**, on the tensor
product of the two Fock spaces. -/
theorem isTwoModes_chiralities (h₁ : IsSeaFermions c₁ c₁') (h₂ : IsSeaFermions c₂ c₂')
    (hq : 0 < q) :
    IsTwoModes ((bosonAnnihilation h₁ q).rTensor W) ((bosonCreation h₁ q).rTensor W)
      ((bosonAnnihilation h₂ q).lTensor V) ((bosonCreation h₂ q).lTensor V) := by
  have hcomm : ∀ (f : Module.End ℂ V) (g : Module.End ℂ W),
      Commute (f.rTensor W) (g.lTensor V) := fun f g => by
    simp only [Commute, SemiconjBy, Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]
  refine ⟨?_, ?_, hcomm _ _, hcomm _ _, hcomm _ _, hcomm _ _⟩
  · have h := boson_commutator h₁ hq hq
    rw [ite_eq_left rfl] at h
    rw [← LinearMap.rTensor_mul, ← LinearMap.rTensor_mul, ← LinearMap.rTensor_sub, h,
      Module.End.one_eq_id, LinearMap.rTensor_id, ← Module.End.one_eq_id]
  · have h := boson_commutator h₂ hq hq
    rw [ite_eq_left rfl] at h
    rw [← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_sub, h,
      Module.End.one_eq_id, LinearMap.lTensor_id, ← Module.End.one_eq_id]

end Chiralities

/-! ### The Hamiltonian of a pair of momenta -/

variable {A : Type*} [Ring A] [Algebra ℝ A] {a a' c c' : A} {q : ℝ}

/-- The energy `H_q = q [(v + g₄)(b'b + d'd) + g₂ (b'd' + bd)]` of the density waves of momenta
`q` and `-q`, where `a`, `c` are the annihilation operators `b`, `d`. -/
def pairHamiltonian (v g₄ g₂ q : ℝ) (a a' c c' : A) : A :=
  q • ((v + g₄) • (a' * a + c' * c) + g₂ • (a' * c' + a * c))

/-- The velocity `u = √((v + g₄)² - g₂²)` of the density waves. -/
noncomputable def luttingerVelocity (v g₄ g₂ : ℝ) : ℝ := √((v + g₄) ^ 2 - g₂ ^ 2)

/-- The **Luttinger parameter** `K = √((v + g₄ - g₂)/(v + g₄ + g₂))`. -/
noncomputable def luttingerK (v g₄ g₂ : ℝ) : ℝ := √((v + g₄ - g₂) / (v + g₄ + g₂))

/-- The coefficient `U` of the transformation `B = U b + V d'`. -/
noncomputable def mixingU (v g₄ g₂ : ℝ) : ℝ := coefficientU (v + g₄ - |g₂|) |g₂|

/-- The coefficient `V` of the transformation `B = U b + V d'`; it has the sign of `g₂`. -/
noncomputable def mixingV (v g₄ g₂ : ℝ) : ℝ :=
  (if 0 ≤ g₂ then 1 else -1) * coefficientV (v + g₄ - |g₂|) |g₂|

private theorem bounds (hg : |g₂| < v + g₄) : 0 < v + g₄ + g₂ ∧ 0 < v + g₄ - g₂ := by
  have h := abs_lt.1 hg
  constructor <;> linarith [h.1, h.2]

theorem luttingerVelocity_pos (hg : |g₂| < v + g₄) : 0 < luttingerVelocity v g₄ g₂ := by
  refine sqrt_pos.mpr ?_
  obtain ⟨h1, h2⟩ := bounds hg
  rw [sq_sub_sq]
  exact mul_pos h1 h2

theorem luttingerK_pos (hg : |g₂| < v + g₄) : 0 < luttingerK v g₄ g₂ :=
  sqrt_pos.mpr (div_pos (bounds hg).2 (bounds hg).1)

/-- `u K = v + g₄ - g₂`. -/
theorem luttingerVelocity_mul_K (hg : |g₂| < v + g₄) :
    luttingerVelocity v g₄ g₂ * luttingerK v g₄ g₂ = v + g₄ - g₂ := by
  obtain ⟨h1, h2⟩ := bounds hg
  have e : ((v + g₄) ^ 2 - g₂ ^ 2) * ((v + g₄ - g₂) / (v + g₄ + g₂)) = (v + g₄ - g₂) ^ 2 := by
    rw [sq_sub_sq]
    field_simp
  rw [luttingerVelocity, luttingerK, ← sqrt_mul' _ (div_pos h2 h1).le, e, sqrt_sq h2.le]

/-- `u / K = v + g₄ + g₂`. -/
theorem luttingerVelocity_div_K (hg : |g₂| < v + g₄) :
    luttingerVelocity v g₄ g₂ / luttingerK v g₄ g₂ = v + g₄ + g₂ := by
  obtain ⟨h1, h2⟩ := bounds hg
  have e : (v + g₄) ^ 2 - g₂ ^ 2 = (v + g₄ + g₂) ^ 2 * ((v + g₄ - g₂) / (v + g₄ + g₂)) := by
    rw [sq_sub_sq]
    field_simp
  rw [div_eq_iff (luttingerK_pos hg).ne', luttingerVelocity, e, sqrt_mul (sq_nonneg _),
    sqrt_sq h1.le, ← luttingerK]

/-- **Repulsion between the two directions gives `K < 1`.** -/
theorem luttingerK_lt_one_iff (hg : |g₂| < v + g₄) : luttingerK v g₄ g₂ < 1 ↔ 0 < g₂ := by
  have h1 := (bounds hg).1
  rw [luttingerK, sqrt_lt' one_pos, one_pow, div_lt_one h1]
  constructor <;> intro h <;> linarith

private theorem excitationEnergy_eq :
    excitationEnergy (v + g₄ - |g₂|) |g₂| = luttingerVelocity v g₄ g₂ := by
  rw [excitationEnergy, luttingerVelocity, ← sq_abs g₂]
  congr 1
  ring

private theorem sign_sq : (if 0 ≤ g₂ then (1 : ℝ) else -1) ^ 2 = 1 := by
  split_ifs <;> norm_num

private theorem sign_mul_abs : (if 0 ≤ g₂ then (1 : ℝ) else -1) * |g₂| = g₂ := by
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.1 h), neg_one_mul, neg_neg]

/-- `U² - V² = 1`. -/
theorem sq_mixingU_sub_sq_mixingV (hg : |g₂| < v + g₄) :
    mixingU v g₄ g₂ ^ 2 - mixingV v g₄ g₂ ^ 2 = 1 := by
  rw [mixingU, mixingV, mul_pow, sign_sq, one_mul,
    sq_coefficientU_sub_sq_coefficientV (sub_pos.2 hg) (abs_nonneg _)]

/-- `U² + V² = (v + g₄)/u`. -/
theorem sq_mixingU_add_sq_mixingV (hg : |g₂| < v + g₄) :
    mixingU v g₄ g₂ ^ 2 + mixingV v g₄ g₂ ^ 2 = (v + g₄) / luttingerVelocity v g₄ g₂ := by
  rw [mixingU, mixingV, mul_pow, sign_sq, one_mul,
    sq_coefficientU_add_sq_coefficientV (sub_pos.2 hg) (abs_nonneg _), excitationEnergy_eq,
    sub_add_cancel]

/-- `2 U V = g₂/u`. -/
theorem two_mul_mixingU_mul_mixingV (hg : |g₂| < v + g₄) :
    2 * (mixingU v g₄ g₂ * mixingV v g₄ g₂) = g₂ / luttingerVelocity v g₄ g₂ := by
  have h := two_mul_coefficientU_mul_coefficientV (sub_pos.2 hg) (abs_nonneg g₂)
  rw [excitationEnergy_eq] at h
  have e : g₂ / luttingerVelocity v g₄ g₂
      = (if 0 ≤ g₂ then 1 else -1) * (|g₂| / luttingerVelocity v g₄ g₂) := by
    rw [← mul_div_assoc, sign_mul_abs]
  rw [e, ← h, mixingU, mixingV]
  ring

/-- `(v + g₄)/u = (K + 1/K)/2`. -/
theorem div_luttingerVelocity_eq (hg : |g₂| < v + g₄) :
    (v + g₄) / luttingerVelocity v g₄ g₂
      = (luttingerK v g₄ g₂ + (luttingerK v g₄ g₂)⁻¹) / 2 := by
  have hu := (luttingerVelocity_pos hg).ne'
  have hK := (luttingerK_pos hg).ne'
  have h1 := luttingerVelocity_mul_K hg
  have h2 := (div_eq_iff hK).1 (luttingerVelocity_div_K hg)
  rw [div_eq_iff hu]
  field_simp
  linear_combination -h2 - luttingerK v g₄ g₂ * h1

/-- The two-mode relations for `B = U b + V d'`, `D = U d + V b'`. -/
theorem isTwoModes_mixed (h : IsTwoModes a a' c c') (hg : |g₂| < v + g₄) :
    let U := mixingU v g₄ g₂
    let V := mixingV v g₄ g₂
    IsTwoModes (U • a + V • c') (U • a' + V • c) (U • c + V • a') (U • c' + V • a) :=
  h.bogoliubov (sq_mixingU_sub_sq_mixingV hg)

/-- **The diagonal form**: `H_q = q u (B'B + D'D) + q (u - v - g₄)`. -/
theorem pairHamiltonian_eq_diagonal (h : IsTwoModes a a' c c') (hg : |g₂| < v + g₄) :
    let U := mixingU v g₄ g₂
    let V := mixingV v g₄ g₂
    pairHamiltonian v g₄ g₂ q a a' c c'
      = (q * luttingerVelocity v g₄ g₂) • ((U • a' + V • c) * (U • a + V • c')
          + (U • c' + V • a) * (U • c + V • a'))
        + algebraMap ℝ A (q * (luttingerVelocity v g₄ g₂ - (v + g₄))) := by
  intro U V
  set s : ℝ := if 0 ≤ g₂ then 1 else -1 with hs
  have hss : s * s = 1 := by rw [← sq, hs, sign_sq]
  have hsg : |g₂| * s = g₂ := by rw [mul_comm, hs, sign_mul_abs]
  have h' : IsTwoModes a a' (s • c) (s • c') :=
    ⟨h.comm_a, by rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, hss, h.comm_c,
      one_smul], h.a_c.smul_right _, h.a_c'.smul_right _, h.a'_c.smul_right _,
      h.a'_c'.smul_right _⟩
  have key := h'.hamiltonian_eq (ε := v + g₄ - |g₂|) (G := |g₂|) (sub_pos.2 hg) (abs_nonneg _)
  simp only [excitationEnergy_eq, sub_add_cancel] at key
  set W := coefficientV (v + g₄ - |g₂|) |g₂| with hW
  have hU : coefficientU (v + g₄ - |g₂|) |g₂| = U := rfl
  have hV : V = s * W := rfl
  rw [hU] at key
  have h1 : (s • c') * (s • c) = c' * c := by rw [smul_mul_smul_comm, hss, one_smul]
  have h2 : U • a + W • (s • c') = U • a + V • c' := by rw [smul_smul, mul_comm, ← hV]
  have h3 : U • a' + W • (s • c) = U • a' + V • c := by rw [smul_smul, mul_comm, ← hV]
  have h4 : (U • (s • c') + W • a) * (U • (s • c) + W • a')
      = (U • c' + V • a) * (U • c + V • a') := by
    have e : ∀ x y : A, U • (s • x) + W • y = s • (U • x + V • y) := fun x y => by
      rw [hV, smul_add, smul_smul, smul_smul, smul_smul, ← mul_assoc, hss, one_mul, mul_comm]
    rw [e, e, smul_mul_smul_comm, hss, one_smul]
  have h5 : |g₂| • (a * (s • c) + a' * (s • c')) = g₂ • (a' * c' + a * c) := by
    rw [mul_smul_comm, mul_smul_comm, ← smul_add, smul_smul, hsg, add_comm]
  rw [h1, h2, h3, h4, h5] at key
  rw [pairHamiltonian, key, smul_add, smul_smul, map_mul, ← Algebra.smul_def]
  congr 3
  rw [sub_sub, sub_add_cancel]

/-- A Hamiltonian `E (B'B + D'D) + const` of two modes raises the energy by `E` with `B'`. -/
theorem lie_number_creation (h : IsTwoModes a a' c c') (E κ : ℝ) :
    (E • (a' * a + c' * c) + algebraMap ℝ A κ) * a'
      - a' * (E • (a' * a + c' * c) + algebraMap ℝ A κ) = E • a' := by
  have e1 : a' * a * a' - a' * (a' * a) = a' := by
    rw [mul_assoc, ← mul_sub, h.comm_a, mul_one]
  have e2 : c' * c * a' - a' * (c' * c) = 0 :=
    sub_eq_zero.2 (h.a'_c'.symm.mul_left h.a'_c.symm).eq
  rw [add_mul, mul_add, Algebra.commutes κ a', add_sub_add_right_eq_sub, smul_mul_assoc,
    mul_smul_comm, ← smul_sub, add_mul, mul_add, add_sub_add_comm, e1, e2, add_zero]

/-- **The excitations are density waves of velocity `u`**: `[H_q, B'] = q u B'`. -/
theorem lie_pairHamiltonian_creation (h : IsTwoModes a a' c c') (hg : |g₂| < v + g₄) :
    let B' := mixingU v g₄ g₂ • a' + mixingV v g₄ g₂ • c
    pairHamiltonian v g₄ g₂ q a a' c c' * B' - B' * pairHamiltonian v g₄ g₂ q a a' c c'
      = (q * luttingerVelocity v g₄ g₂) • B' := by
  intro B'
  rw [pairHamiltonian_eq_diagonal h hg]
  exact lie_number_creation (isTwoModes_mixed h hg) _ _

/-! ### The Hamiltonian in terms of the densities -/

section Densities

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {c₁ c₁' : ℤ → Module.End ℂ V} {c₂ c₂' : ℤ → Module.End ℂ W} {n : ℤ}

/-- `H_q = (v + g₄)(ρ_R(q)ρ_R(-q) + ρ_L ρ_L) + g₂ (ρ_R(q)ρ_L + ρ_R(-q)ρ_L)`: the terms with `v`
are those of Kronig's identity for the free energy, the others the interaction of densities. -/
theorem pairHamiltonian_eq_densities (h₁ : IsSeaFermions c₁ c₁') (h₂ : IsSeaFermions c₂ c₂')
    (hn : 0 < n) :
    pairHamiltonian v g₄ g₂ n ((bosonAnnihilation h₁ n).rTensor W)
        ((bosonCreation h₁ n).rTensor W) ((bosonAnnihilation h₂ n).lTensor V)
        ((bosonCreation h₂ n).lTensor V)
      = (v + g₄) • ((density h₁ n * density h₁ (-n)).rTensor W
          + (density h₂ n * density h₂ (-n)).lTensor V)
        + g₂ • ((density h₁ n).rTensor W * (density h₂ n).lTensor V
          + (density h₁ (-n)).rTensor W * (density h₂ (-n)).lTensor V) := by
  have key : ((n : ℝ) : ℂ) * (((√n : ℝ) : ℂ)⁻¹ * ((√n : ℝ) : ℂ)⁻¹) = 1 := by
    have hn' : (0 : ℝ) ≤ n := by exact_mod_cast hn.le
    have hs : ((√n : ℝ) : ℂ) * ((√n : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hn'
    have h0 : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [← mul_inv, hs, mul_inv_cancel₀ h0]
  have hr : ∀ (r : ℝ) (x : Module.End ℂ (V ⊗[ℂ] W)), r • x = (r : ℂ) • x := fun r x =>
    (Complex.coe_smul r x).symm
  simp only [pairHamiltonian, bosonAnnihilation, bosonCreation, LinearMap.rTensor_smul,
    LinearMap.lTensor_smul, smul_mul_smul_comm, LinearMap.rTensor_mul, LinearMap.lTensor_mul]
  simp only [hr, smul_add, smul_smul]
  push_cast at key ⊢
  match_scalars
  · linear_combination ((v : ℂ) + g₄) * key
  · linear_combination ((v : ℂ) + g₄) * key
  · linear_combination (g₂ : ℂ) * key
  · linear_combination (g₂ : ℂ) * key

end Densities

/-! ### Haldane's relations -/

/-- The energy of `N_R` added right movers and `N_L` added left movers on a ring of length `L`:
`(2π/L) [(v + g₄)(N_R² + N_L²)/2 + g₂ N_R N_L]`. -/
noncomputable def zeroModeEnergy (v g₄ g₂ L N_R N_L : ℝ) : ℝ :=
  2 * π / L * ((v + g₄) * (N_R ^ 2 + N_L ^ 2) / 2 + g₂ * N_R * N_L)

/-- `E = (π/2L)(v_N N² + v_J J²)` for `N = N_R + N_L` and the current `J = N_R - N_L`, with
`v_N = u/K` and `v_J = uK`. -/
theorem zeroModeEnergy_eq (hg : |g₂| < v + g₄) (L N J : ℝ) :
    zeroModeEnergy v g₄ g₂ L ((N + J) / 2) ((N - J) / 2)
      = π / (2 * L) * (luttingerVelocity v g₄ g₂ / luttingerK v g₄ g₂ * N ^ 2
        + luttingerVelocity v g₄ g₂ * luttingerK v g₄ g₂ * J ^ 2) := by
  rw [luttingerVelocity_div_K hg, luttingerVelocity_mul_K hg, zeroModeEnergy]
  ring

private theorem deriv_deriv_sq (α β x : ℝ) :
    deriv (deriv fun y : ℝ => α * y ^ 2 + β) x = 2 * α := by
  have h : (deriv fun y : ℝ => α * y ^ 2 + β) = fun y => 2 * α * y := by
    funext y
    rw [deriv_add_const, deriv_const_mul_field, deriv_pow_field]
    push_cast
    ring
  rw [h, deriv_const_mul_field, deriv_id'', mul_one]

/-- **Haldane's relations**: the curvature of the energy in the number of particles (the inverse
compressibility) is `v_N = (L/π) ∂²E/∂N²` and that in the current is `v_J = (L/π) ∂²E/∂J²`; they
determine `u = √(v_N v_J)` and `K = √(v_J/v_N)`. -/
theorem haldane_relations (hg : |g₂| < v + g₄) {L : ℝ} (hL : L ≠ 0) (N J : ℝ) :
    let E := fun N J : ℝ => zeroModeEnergy v g₄ g₂ L ((N + J) / 2) ((N - J) / 2)
    let vN := L / π * deriv (deriv fun N => E N J) N
    let vJ := L / π * deriv (deriv fun J => E N J) J
    luttingerVelocity v g₄ g₂ = √(vN * vJ) ∧ luttingerK v g₄ g₂ = √(vJ / vN) := by
  intro E vN vJ
  have hu := luttingerVelocity_pos hg
  have hK := luttingerK_pos hg
  have hN : vN = luttingerVelocity v g₄ g₂ / luttingerK v g₄ g₂ := by
    have e : (fun N => E N J) = fun N => π / (2 * L)
        * (luttingerVelocity v g₄ g₂ / luttingerK v g₄ g₂) * N ^ 2
        + π / (2 * L) * (luttingerVelocity v g₄ g₂ * luttingerK v g₄ g₂ * J ^ 2) := by
      funext N
      simp only [E, zeroModeEnergy_eq hg]
      ring
    simp only [vN, e, deriv_deriv_sq]
    field_simp
  have hJ : vJ = luttingerVelocity v g₄ g₂ * luttingerK v g₄ g₂ := by
    have e : (fun J => E N J) = fun J => π / (2 * L)
        * (luttingerVelocity v g₄ g₂ * luttingerK v g₄ g₂) * J ^ 2
        + π / (2 * L) * (luttingerVelocity v g₄ g₂ / luttingerK v g₄ g₂ * N ^ 2) := by
      funext J
      simp only [E, zeroModeEnergy_eq hg]
      ring
    simp only [vJ, e, deriv_deriv_sq]
    field_simp
  have h1 : vN * vJ = luttingerVelocity v g₄ g₂ ^ 2 := by
    rw [hN, hJ]
    field_simp
  have h2 : vJ / vN = luttingerK v g₄ g₂ ^ 2 := by
    rw [hN, hJ]
    field_simp
  rw [h1, h2, sqrt_sq hu.le, sqrt_sq hK.le]
  exact ⟨rfl, rfl⟩

end PhysicsMath.CondensedMatter.LuttingerLiquid
