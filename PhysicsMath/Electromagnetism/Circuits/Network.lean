module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Logic.Relation
public import Mathlib.Basic.Real.Basic

/-!
# Networks of resistances

A finite connected network with the conductances `c u v` between its nodes. For given currents
`ι v` fed into the nodes with `∑ ι v = 0` Ohm's law and Kirchhoff's rules have exactly one
distribution of currents, with potentials that are unique up to a constant. The currents minimize
the dissipated power among all currents with the same balance at the nodes (Thomson), and the
potentials minimize `½ D(ψ) - ∑ ι ψ` with the dissipated power `D(ψ)` (Dirichlet). More
conductance never increases the effective resistance (Rayleigh).

## Physical assumptions
- **Ohm's law** for each branch and **Kirchhoff's rules**: the currents are given by potentials
  and are balanced at every node. These are inputs for concentrated elements; see
  `Kirchhoff.lean`.
- The currents fed into the nodes are given.

## Main definitions
- `ResistorNetwork V`
- `current`, `IsSolution`, `IsFlow`, `dissipation`, `effectiveResistance`

## Main results
- `exists_isSolution`, `IsSolution.sub_const`, `IsSolution.current_unique`
- `IsSolution.dissipation_le` (Thomson), `IsSolution.dirichlet_le` (Dirichlet)
- `effectiveResistance_antitone` (Rayleigh)

## References
- G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der
  linearen Vertheilung galvanischer Ströme geführt wird*, Ann. Phys. **148**, 497 (1847),
  doi 10.1002/andp.18471481202
-/

@[expose] public section

open Finset

namespace PhysicsMath.Electromagnetism.Circuits

variable {V : Type*} [Fintype V]

/-- A finite connected network: the conductance `c u v ≥ 0` of the resistor between two nodes,
`0` if there is none. -/
structure ResistorNetwork (V : Type*) where
  /-- The conductance `1/R` between two nodes. -/
  c : V → V → ℝ
  /-- A resistor conducts equally in both directions. -/
  symm : ∀ u v, c u v = c v u
  /-- Conductances are not negative; zero means no resistor. -/
  nonneg : ∀ u v, 0 ≤ c u v
  /-- Every two nodes are joined by a chain of resistors. -/
  connected : ∀ u v, Relation.ReflTransGen (fun a b => 0 < c a b) u v

/-- Two nodes joined by one resistor form a network. -/
noncomputable def singleResistor {R : ℝ} (hR : 0 < R) : ResistorNetwork Bool where
  c u v := if u = v then 0 else R⁻¹
  symm u v := by simp only [eq_comm]
  nonneg u v := by
    split_ifs
    exacts [le_rfl, inv_nonneg.2 hR.le]
  connected u v := by
    rcases eq_or_ne u v with h | h
    · rw [h]
    · refine Relation.ReflTransGen.single ?_
      rw [ite_eq_right h]
      exact inv_pos.2 hR

variable (N : ResistorNetwork V) {φ ψ ι : V → ℝ} {J : V → V → ℝ}

namespace ResistorNetwork

/-- **Ohm's law**: the current from `u` to `v` in the potential `φ`. -/
def current (φ : V → ℝ) (u v : V) : ℝ :=
  N.c u v * (φ u - φ v)

/-- **Kirchhoff's rule**: the currents that leave the node `v` add up to the current `ι v` fed into
it. -/
def IsSolution (ι φ : V → ℝ) : Prop :=
  ∀ v, ∑ w, N.current φ v w = ι v

/-- A distribution of currents with the balance `ι`, not necessarily given by a potential. -/
structure IsFlow (ι : V → ℝ) (J : V → V → ℝ) : Prop where
  /-- The current from `u` to `v` is minus the current from `v` to `u`. -/
  antisymm : ∀ u v, J u v = -J v u
  /-- No current flows where there is no resistor. -/
  support : ∀ u v, N.c u v = 0 → J u v = 0
  /-- The current out of a node is the current fed into it. -/
  balance : ∀ v, ∑ w, J v w = ι v

/-- The dissipated power `½ ∑ J²/c`; every resistor is counted twice. -/
noncomputable def dissipation (J : V → V → ℝ) : ℝ :=
  (∑ u, ∑ v, J u v ^ 2 / N.c u v) / 2

theorem isFlow_current (h : N.IsSolution ι φ) : N.IsFlow ι (N.current φ) where
  antisymm u v := by
    rw [current, current, N.symm u v]
    ring
  support u v h0 := by rw [current, h0, zero_mul]
  balance := h

/-- `∑_u ∑_v J_uv (ψ_u - ψ_v) = 2 ∑_u ψ_u ι_u` for an antisymmetric current with the balance
`ι`. -/
theorem IsFlow.sum_mul_sub (hJ : N.IsFlow ι J) (ψ : V → ℝ) :
    ∑ u, ∑ v, J u v * (ψ u - ψ v) = 2 * ∑ u, ψ u * ι u := by
  have h1 : ∑ u, ∑ v, J u v * ψ u = ∑ u, ψ u * ι u := by
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul, hJ.balance, mul_comm]
  have h2 : ∑ u, ∑ v, J u v * ψ v = -∑ u, ψ u * ι u := by
    rw [sum_comm, ← h1, ← sum_neg_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by rw [hJ.antisymm u v, neg_mul]
  simp only [mul_sub, sum_sub_distrib, h1, h2]
  ring

theorem sum_balance_eq_zero (hJ : N.IsFlow ι J) : ∑ v, ι v = 0 := by
  have h := hJ.sum_mul_sub N (fun _ => 1)
  simp only [sub_self, mul_zero, sum_const_zero, one_mul] at h
  linarith

omit [Fintype V] in
/-- A potential without currents is constant on a connected network. -/
theorem eq_of_current_eq_zero (h : ∀ u v, N.current φ u v = 0) (u v : V) : φ u = φ v := by
  induction N.connected u v with
  | refl => rfl
  | @tail b c _ hbc ih =>
    have := h b c
    rw [current, mul_eq_zero, or_iff_right hbc.ne', sub_eq_zero] at this
    exact ih.trans this

omit [Fintype V] in
theorem current_sq_div (φ : V → ℝ) (u v : V) :
    N.current φ u v ^ 2 / N.c u v = N.c u v * (φ u - φ v) ^ 2 := by
  rcases eq_or_ne (N.c u v) 0 with h | h
  · simp [current, h]
  · rw [current]
    field_simp

theorem eq_of_sum_current_eq_zero (h : N.IsSolution 0 φ) (u v : V) : φ u = φ v := by
  refine N.eq_of_current_eq_zero (fun a b => ?_) u v
  have h1 := (N.isFlow_current h).sum_mul_sub N φ
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at h1
  have hnn : ∀ a b, 0 ≤ N.current φ a b * (φ a - φ b) := fun a b => by
    rw [current, mul_assoc]
    exact mul_nonneg (N.nonneg _ _) (mul_self_nonneg _)
  have h2 := (sum_eq_zero_iff_of_nonneg fun a _ => sum_nonneg fun b _ => hnn a b).1 h1 a
    (mem_univ _)
  have h3 := (sum_eq_zero_iff_of_nonneg fun b _ => hnn a b).1 h2 b (mem_univ _)
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact h4
  · rw [current, h4, mul_zero]

/-- The map from potentials to the currents that leave the nodes. -/
def laplacianMap : (V → ℝ) →ₗ[ℝ] V → ℝ where
  toFun φ v := ∑ w, N.current φ v w
  map_add' φ ψ := by
    funext v
    simp only [current, Pi.add_apply, ← sum_add_distrib]
    exact sum_congr rfl fun w _ => by ring
  map_smul' a φ := by
    funext v
    simp only [current, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun w _ => by ring

/-- The potential difference of two solutions with the same currents is a constant. -/
theorem IsSolution.sub_const (h : N.IsSolution ι φ) (h' : N.IsSolution ι ψ) (u v : V) :
    φ u - ψ u = φ v - ψ v := by
  refine N.eq_of_sum_current_eq_zero (φ := φ - ψ) (fun w => ?_) u v
  have e : N.laplacianMap (φ - ψ) = 0 := by
    rw [map_sub, sub_eq_zero]
    funext w
    exact (h w).trans (h' w).symm
  exact congrFun e w

/-- **The currents are unique.** -/
theorem IsSolution.current_unique (h : N.IsSolution ι φ) (h' : N.IsSolution ι ψ) :
    N.current φ = N.current ψ := by
  funext u v
  rw [current, current]
  congr 1
  have := IsSolution.sub_const N h h' u v
  linarith

/-- **Existence**: for currents with `∑ ι = 0` there are potentials. -/
theorem exists_isSolution (hι : ∑ v, ι v = 0) : ∃ φ, N.IsSolution ι φ := by
  cases isEmpty_or_nonempty V with
  | inl _ => exact ⟨0, fun v => isEmptyElim v⟩
  | inr hne =>
    obtain ⟨v₀⟩ := hne
    set S : (V → ℝ) →ₗ[ℝ] ℝ := ∑ v, LinearMap.proj v with hS
    have hSa : ∀ f : V → ℝ, S f = ∑ v, f v := fun f => by
      simp [hS, LinearMap.sum_apply]
    have hrange : LinearMap.range N.laplacianMap ≤ LinearMap.ker S := by
      rintro _ ⟨φ, rfl⟩
      rw [LinearMap.mem_ker, hSa]
      exact N.sum_balance_eq_zero (N.isFlow_current (ι := N.laplacianMap φ) fun v => rfl)
    have hker : LinearMap.ker N.laplacianMap = Submodule.span ℝ {fun _ => (1 : ℝ)} := by
      refine le_antisymm (fun φ hφ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      · refine Submodule.mem_span_singleton.2 ⟨φ v₀, funext fun v => ?_⟩
        rw [Pi.smul_apply, smul_eq_mul, mul_one]
        refine N.eq_of_sum_current_eq_zero (fun w => ?_) v₀ v
        exact congrFun (LinearMap.mem_ker.1 hφ) w
      · rw [LinearMap.mem_ker]
        funext v
        exact sum_eq_zero fun w _ => by rw [current, sub_self, mul_zero]
    have hS0 : LinearMap.range S = ⊤ := by
      classical
      refine LinearMap.range_eq_top.2 fun a => ⟨Pi.single v₀ a, ?_⟩
      rw [hSa, Fintype.sum_pi_single']
    have h1 := LinearMap.finrank_range_add_finrank_ker N.laplacianMap
    have h2 := LinearMap.finrank_range_add_finrank_ker S
    have h3 : Module.finrank ℝ (Submodule.span ℝ {fun _ : V => (1 : ℝ)}) = 1 :=
      finrank_span_singleton fun h => one_ne_zero (congrFun h v₀)
    rw [hker, h3] at h1
    rw [hS0, finrank_top, Module.finrank_self] at h2
    have heq : LinearMap.range N.laplacianMap = LinearMap.ker S :=
      Submodule.eq_of_le_of_finrank_eq hrange (by omega)
    have hmem : ι ∈ LinearMap.ker S := by rw [LinearMap.mem_ker, hSa, hι]
    rw [← heq] at hmem
    obtain ⟨φ, hφ⟩ := hmem
    exact ⟨φ, fun v => congrFun hφ v⟩

theorem dissipation_nonneg (J : V → V → ℝ) : 0 ≤ N.dissipation J :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (N.nonneg _ _))
    zero_le_two

/-- **Thomson's principle**: among all currents with the same balance at the nodes, those given by
potentials dissipate the least power. -/
theorem IsSolution.dissipation_le (h : N.IsSolution ι φ) (hJ : N.IsFlow ι J) :
    N.dissipation (N.current φ) ≤ N.dissipation J := by
  have hc := N.isFlow_current h
  -- the difference of the two has no sources and is orthogonal to potential currents
  have hD : N.IsFlow 0 fun u v => J u v - N.current φ u v :=
    ⟨fun u v => by rw [hJ.antisymm u v, hc.antisymm u v]; ring,
      fun u v h0 => by rw [hJ.support u v h0, hc.support u v h0, sub_zero],
      fun v => by rw [sum_sub_distrib, hJ.balance, hc.balance, sub_self, Pi.zero_apply]⟩
  have horth := hD.sum_mul_sub N φ
  simp only [Pi.zero_apply, mul_zero, sum_const_zero] at horth
  have key : ∀ u v, J u v ^ 2 / N.c u v = N.current φ u v ^ 2 / N.c u v
      + (J u v - N.current φ u v) ^ 2 / N.c u v
      + 2 * ((J u v - N.current φ u v) * (φ u - φ v)) := by
    intro u v
    rcases eq_or_ne (N.c u v) 0 with h0 | h0
    · rw [hJ.support u v h0, hc.support u v h0, h0]
      simp
    · rw [current]
      field_simp
      ring
  have e : N.dissipation J = N.dissipation (N.current φ)
      + N.dissipation fun u v => J u v - N.current φ u v := by
    simp only [dissipation, key, sum_add_distrib, ← mul_sum, horth, mul_zero, add_zero]
    ring
  rw [e]
  exact le_add_of_nonneg_right (N.dissipation_nonneg _)

/-- **Dirichlet's principle**: the potentials minimize `½ D(ψ) - ∑ ι ψ`, where `D(ψ)` is the
power dissipated by the currents of `ψ`. -/
theorem IsSolution.dirichlet_le (h : N.IsSolution ι φ) (ψ : V → ℝ) :
    N.dissipation (N.current φ) / 2 - ∑ v, ι v * φ v
      ≤ N.dissipation (N.current ψ) / 2 - ∑ v, ι v * ψ v := by
  have horth := (N.isFlow_current h).sum_mul_sub N (ψ - φ)
  have key : ∀ u v, N.current ψ u v ^ 2 / N.c u v = N.current φ u v ^ 2 / N.c u v
      + N.current (ψ - φ) u v ^ 2 / N.c u v
      + 2 * (N.current φ u v * ((ψ - φ) u - (ψ - φ) v)) := by
    intro u v
    simp only [current_sq_div]
    simp only [current, Pi.sub_apply]
    ring
  have e : N.dissipation (N.current ψ) = N.dissipation (N.current φ)
      + N.dissipation (N.current (ψ - φ)) + 2 * ∑ v, ι v * (ψ v - φ v) := by
    have e2 : ∑ u, (ψ - φ) u * ι u = ∑ v, ι v * (ψ v - φ v) :=
      sum_congr rfl fun v _ => by rw [Pi.sub_apply, mul_comm]
    simp only [dissipation, key, sum_add_distrib, ← mul_sum, horth, e2]
    ring
  have hsum : ∑ v, ι v * (ψ v - φ v) = ∑ v, ι v * ψ v - ∑ v, ι v * φ v := by
    simp only [mul_sub, sum_sub_distrib]
  linarith [N.dissipation_nonneg (N.current (ψ - φ))]

/-! ### The effective resistance -/

variable [DecidableEq V]

/-- One unit of current fed in at `a` and taken out at `b`. -/
def unitSource (a b : V) : V → ℝ :=
  Pi.single a 1 - Pi.single b 1

theorem sum_unitSource (a b : V) : ∑ v, unitSource a b v = 0 := by
  simp [unitSource, sum_sub_distrib]

theorem sum_unitSource_mul (a b : V) (ψ : V → ℝ) :
    ∑ v, ψ v * unitSource a b v = ψ a - ψ b := by
  simp [unitSource, mul_sub, sum_sub_distrib, Pi.single_apply]

/-- The **effective resistance** between `a` and `b`: the potential difference for a unit
current. -/
noncomputable def effectiveResistance (a b : V) : ℝ :=
  (N.exists_isSolution (sum_unitSource a b)).choose a
    - (N.exists_isSolution (sum_unitSource a b)).choose b

theorem effectiveResistance_eq {a b : V} (h : N.IsSolution (unitSource a b) φ) :
    N.effectiveResistance a b = φ a - φ b := by
  have := IsSolution.sub_const N (N.exists_isSolution (sum_unitSource a b)).choose_spec h a b
  rw [effectiveResistance]
  linarith

/-- The effective resistance is the power dissipated by a unit current. -/
theorem effectiveResistance_eq_dissipation {a b : V} (h : N.IsSolution (unitSource a b) φ) :
    N.effectiveResistance a b = N.dissipation (N.current φ) := by
  have h1 := (N.isFlow_current h).sum_mul_sub N φ
  rw [sum_unitSource_mul] at h1
  rw [N.effectiveResistance_eq h, dissipation]
  simp only [current_sq_div]
  have e : ∑ u, ∑ v, N.c u v * (φ u - φ v) ^ 2 = ∑ u, ∑ v, N.current φ u v * (φ u - φ v) :=
    sum_congr rfl fun u _ => sum_congr rfl fun v _ => by
      rw [current]
      ring
  rw [e, h1]
  ring

/-- **Rayleigh's monotonicity law**: increasing conductances does not increase the effective
resistance. -/
theorem effectiveResistance_antitone {N N' : ResistorNetwork V} (h : ∀ u v, N.c u v ≤ N'.c u v)
    (a b : V) : N'.effectiveResistance a b ≤ N.effectiveResistance a b := by
  obtain ⟨φ, hφ⟩ := N.exists_isSolution (sum_unitSource a b)
  obtain ⟨φ', hφ'⟩ := N'.exists_isSolution (sum_unitSource a b)
  have hf := N.isFlow_current hφ
  have hf' : N'.IsFlow (unitSource a b) (N.current φ) :=
    ⟨hf.antisymm, fun u v h0 => hf.support u v (le_antisymm (h0 ▸ h u v) (N.nonneg u v)),
      hf.balance⟩
  rw [N.effectiveResistance_eq_dissipation hφ, N'.effectiveResistance_eq_dissipation hφ']
  refine (IsSolution.dissipation_le N' hφ' hf').trans
    (div_le_div_of_nonneg_right (sum_le_sum fun u _ => sum_le_sum fun v _ => ?_) zero_le_two)
  rcases (N.nonneg u v).eq_or_lt with h0 | h0
  · rw [hf.support u v h0.symm, zero_pow two_ne_zero, zero_div, zero_div]
  · exact div_le_div_of_nonneg_left (sq_nonneg _) h0 (h u v)

end ResistorNetwork

end PhysicsMath.Electromagnetism.Circuits
