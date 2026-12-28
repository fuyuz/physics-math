module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import PhysicsMath.StatisticalMechanics.ClosedQuantumSystems.Equilibration

/-!
# Eigenstate thermalization: when the equilibrium state is thermal

The equilibrium state `ω` still knows the populations of the initial state. If the expectation
values of `A` in the eigenvectors of the energy depend smoothly on the energy (Deutsch,
Srednicki), and the state has energies only in a narrow window, then `Tr (ω A)` is the
microcanonical expectation value whatever the populations are. With `Equilibration`: at almost all
times the expectation value of `A` is the microcanonical one.

The hypothesis on the eigenvectors, `HasEigenstateThermalization`, is a property of a given
Hamiltonian `H` and observable `A`. It is **not** a postulate, and it fails for many systems
(see the conserved quantities of `Mazur`). Whether a concrete model has it is **not covered**.

## Physical assumptions
The von Neumann equation with a time-independent Hamiltonian.

## Main definitions
- `windowEnergies Ham E₀ Δ`: the energies in `[E₀, E₀ + Δ]`
- `windowState Ham E₀ Δ h`: the microcanonical state `ρ_mc` of the window
- `HasEigenstateThermalization Ham A a δ W`: `|⟨v, A v⟩ - a E| ≤ δ` for all normalized
  eigenvectors `v` with an energy `E` in `W`

## Main results
- `norm_tr_equilibrium_sub_windowState_le`: `|Tr (ω A) - Tr (ρ_mc A)| ≤ 2δ + L Δ`
- `limsup_fraction_sub_windowState_le`: at almost all times `Tr (ρ t A)` is within `2δ + LΔ + ε`
  of `Tr (ρ_mc A)`

## Not covered
Eigenstate thermalization for a concrete model, many-body localization, systems of infinite size,
and how long equilibration takes.

## References
- J. M. Deutsch, *Quantum statistical mechanics in a closed system*, Phys. Rev. A **43**, 2046
  (1991)
- M. Srednicki, *Chaos and quantum thermalization*, Phys. Rev. E **50**, 888 (1994)
-/

@[expose] public section

open Filter MeasureTheory Set InnerProductSpace
open scoped InnerProductSpace ComplexOrder NNReal

namespace PhysicsMath.StatisticalMechanics.ClosedQuantumSystems

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.QuantumMechanics.MixedStates
open PhysicsMath.QuantumMechanics.MixedStates.DensityOperator
open PhysicsMath.QuantumMechanics.Entropy
open PhysicsMath.StatisticalMechanics.LinearResponse PhysicsMath.Mathematics
open PhysicsMath.QuantumMechanics.Entropy (energyBasis apply_energyBasis)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable (ħ : ℝ) (Ham : Observable H)

/-- The energies in the window `[E₀, E₀ + Δ]`. -/
noncomputable def windowEnergies (E₀ Δ : ℝ) : Finset ℝ :=
  {E ∈ energies Ham | E ∈ Icc E₀ (E₀ + Δ)}

theorem tr_eigenProj_pos {E : ℝ} (hE : E ∈ energies Ham) : 0 < (tr (eigenProj Ham E)).re := by
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hE
  have h : tr (eigenProj Ham (energy Ham n))
      = ((Finset.univ.filter fun m => energy Ham m = energy Ham n).card : ℂ) := by
    rw [eigenProj, tr_sum]
    have h1 : ∀ m, tr (rankOne ℂ (energyBasis Ham m) (energyBasis Ham m)) = 1 := fun m => by
      rw [tr_rankOne, inner_self_eq_norm_sq_to_K, (energyBasis Ham).norm_eq_one]
      simp
    rw [Finset.sum_congr rfl fun m _ => h1 m, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h, Complex.natCast_re]
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨n, by simp⟩)

/-- The **microcanonical state** of the energy window: the normalized projection onto the
eigenvectors with energies in `[E₀, E₀ + Δ]`. -/
noncomputable def windowState (E₀ Δ : ℝ) (h : (windowEnergies Ham E₀ Δ).Nonempty) :
    DensityOperator H where
  op := (((tr (∑ E ∈ windowEnergies Ham E₀ Δ, eigenProj Ham E)).re⁻¹ : ℝ) : ℂ)
    • ∑ E ∈ windowEnergies Ham E₀ Δ, eigenProj Ham E
  isPositive := by
    refine ContinuousLinearMap.IsPositive.smul_of_nonneg
      (ContinuousLinearMap.isPositive_sum _ fun E _ => ?_) (Complex.zero_le_real.mpr ?_)
    · have h := (ContinuousLinearMap.isPositive_one (E := H)).conj_adjoint (eigenProj Ham E)
      rwa [adjoint_eigenProj, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
        ← ContinuousLinearMap.mul_def, eigenProj_mul_self] at h
    · rw [inv_nonneg, tr_sum, Complex.re_sum]
      exact Finset.sum_nonneg fun E hE => (tr_eigenProj_pos Ham (Finset.mem_filter.mp hE).1).le
  tr_op := by
    set P := ∑ E ∈ windowEnergies Ham E₀ Δ, eigenProj Ham E with hP
    have hpos : 0 < (tr P).re := by
      rw [hP, tr_sum, Complex.re_sum]
      exact Finset.sum_pos (fun E hE => tr_eigenProj_pos Ham (Finset.mem_filter.mp hE).1) h
    have hreal : tr P = ((tr P).re : ℂ) := by
      refine (Complex.conj_eq_iff_re.mp ?_).symm
      have hPs : IsSelfAdjoint P := by
        rw [hP]
        exact isSelfAdjoint_sum _ fun E _ => isSelfAdjoint_eigenProj Ham E
      rw [← tr_star, hPs.star_eq]
    rw [tr_smul]
    conv_lhs => arg 2; rw [hreal]
    rw [← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

theorem commute_windowState (E₀ Δ : ℝ) (h : (windowEnergies Ham E₀ Δ).Nonempty) :
    Commute (windowState Ham E₀ Δ h).op (Ham : H →L[ℂ] H) := by
  refine (Commute.sum_left _ _ _ fun E _ => ?_).smul_left _
  have h1 := ham_mul_eigenProj Ham E
  have h2 : eigenProj Ham E * (Ham : H →L[ℂ] H) = (E : ℂ) • eigenProj Ham E := by
    have h := congrArg star h1
    rwa [star_mul, star_smul, selfAdjoint.star_val_eq, (isSelfAdjoint_eigenProj Ham E).star_eq,
      Complex.star_def, Complex.conj_ofReal] at h
  rw [commute_iff_eq, h1, h2]

/-- The populations of the microcanonical state outside the window vanish. -/
theorem population_windowState_of_notMem (E₀ Δ : ℝ) (h : (windowEnergies Ham E₀ Δ).Nonempty)
    {E : ℝ} (hE : E ∉ windowEnergies Ham E₀ Δ) :
    population Ham (windowState Ham E₀ Δ h) E = 0 := by
  have h0 : (windowState Ham E₀ Δ h).op * eigenProj Ham E = 0 := by
    have h1 : ∑ F ∈ windowEnergies Ham E₀ Δ, eigenProj Ham F * eigenProj Ham E = 0 :=
      Finset.sum_eq_zero fun F hF => by
        rw [eigenProj_mul_eigenProj, ite_eq_right]
        rintro rfl
        exact hE hF
    simp only [windowState, smul_mul_assoc, Finset.sum_mul, h1, smul_zero]
  rw [population, DensityOperator.expectation, h0]
  simp [tr]

/-- **The eigenstate thermalization property** of the observable `A`: in every normalized
eigenvector of an energy `E ∈ W` its expectation value is `a E` up to `δ`. -/
def HasEigenstateThermalization (A : H →L[ℂ] H) (a : ℝ → ℝ) (δ : ℝ) (W : Finset ℝ) : Prop :=
  ∀ E ∈ W, ∀ v : H, ‖v‖ = 1 → (Ham : H →L[ℂ] H) v = (E : ℂ) • v → ‖⟪v, A v⟫_ℂ - a E‖ ≤ δ

/-- The block `P_E ρ P_E` is a mixture of eigenvectors of energy `E`. -/
theorem norm_tr_block_sub_le (ρ : DensityOperator H) (A : H →L[ℂ] H) {a δ : ℝ} {E : ℝ}
    (h : population Ham ρ E ≠ 0 → ∀ v : H, ‖v‖ = 1 → (Ham : H →L[ℂ] H) v = (E : ℂ) • v →
      ‖⟪v, A v⟫_ℂ - a‖ ≤ δ) :
    ‖tr (eigenProj Ham E * ρ.op * eigenProj Ham E * A) - population Ham ρ E * a‖
      ≤ δ * population Ham ρ E := by
  set B := eigenProj Ham E * ρ.op * eigenProj Ham E with hB
  have hBpos : (B : H →ₗ[ℂ] H).IsPositive := by
    have h := ρ.isPositive.conj_adjoint (eigenProj Ham E)
    rw [adjoint_eigenProj] at h
    exact h.toLinearMap
  set b := hBpos.isSymmetric.eigenvectorBasis rfl with hb
  set l := hBpos.isSymmetric.eigenvalues rfl with hl
  have hBb : ∀ i, B (b i) = (l i : ℂ) • b i := fun i =>
    hBpos.isSymmetric.apply_eigenvectorBasis rfl i
  have hl0 : ∀ i, 0 ≤ l i := fun i => hBpos.nonneg_eigenvalues rfl i
  have hbb : ∀ i, ⟪b i, b i⟫_ℂ = 1 := fun i => by rw [b.inner_eq_ite, ite_eq_left rfl]
  have hBadj : B.adjoint = B := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact ((ContinuousLinearMap.isPositive_toLinearMap_iff B).mp hBpos).isSelfAdjoint.star_eq
  have htrA : ∀ T : H →L[ℂ] H, tr (B * T) = ∑ i, (l i : ℂ) * ⟪b i, T (b i)⟫_ℂ := by
    intro T
    rw [tr_eq_sum_inner b]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_apply_eq_comp]
    conv_lhs => rw [← hBadj]
    rw [ContinuousLinearMap.adjoint_inner_right, hBb, inner_smul_left, Complex.conj_ofReal]
  have hp : ∑ i, l i = population Ham ρ E := by
    refine Complex.ofReal_injective ?_
    have h1 : tr B = population Ham ρ E := by
      rw [hB, ← tr_mul_eigenProj, tr_mul_comm, ← mul_assoc, eigenProj_mul_self, tr_mul_comm]
    have h2 := htrA 1
    rw [mul_one] at h2
    rw [← h1, h2, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [one_apply_eq_self, hbb, mul_one]
  have hterm : ∀ i, l i * ‖⟪b i, A (b i)⟫_ℂ - a‖ ≤ δ * l i := by
    intro i
    by_cases hi : l i = 0
    · rw [hi, zero_mul, mul_zero]
    have hPb : eigenProj Ham E (b i) = b i := by
      have h1 : eigenProj Ham E * B = B := by
        rw [hB, ← mul_assoc, ← mul_assoc, eigenProj_mul_self]
      have h2 := congrArg (fun T : H →L[ℂ] H => T (b i)) h1
      simp only [mul_apply_eq_comp, hBb, map_smul] at h2
      exact smul_right_injective H (Complex.ofReal_ne_zero.mpr hi) h2
    have hpE : population Ham ρ E ≠ 0 := by
      rw [← hp]
      exact fun h0 => hi ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => hl0 j).mp h0 i
        (Finset.mem_univ i))
    have hv : (Ham : H →L[ℂ] H) (b i) = (E : ℂ) • b i := by
      rw [← hPb, ham_apply_eigenProj]
    rw [mul_comm δ]
    exact mul_le_mul_of_nonneg_left (h hpE _ (b.norm_eq_one i) hv) (hl0 i)
  have hdiff : tr (B * A) - population Ham ρ E * a
      = ∑ i, (l i : ℂ) * (⟪b i, A (b i)⟫_ℂ - a) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, htrA, ← Complex.ofReal_sum, hp]
  rw [hdiff, ← hp, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hl0 i)]
  exact hterm i

/-- `Tr (ω A)` is the average of `a` over the populations, up to `δ`, if the state has energies in
`W` only. -/
theorem norm_tr_equilibrium_sub_sum_le (ρ : DensityOperator H) (A : H →L[ℂ] H) {a : ℝ → ℝ}
    {δ : ℝ} {W : Finset ℝ} (hW : W ⊆ energies Ham)
    (hρ : ∀ E ∈ energies Ham, E ∉ W → population Ham ρ E = 0)
    (hA : HasEigenstateThermalization Ham A a δ W) :
    ‖tr ((equilibriumState Ham ρ).op * A) - ((∑ E ∈ W, population Ham ρ E * a E : ℝ) : ℂ)‖ ≤ δ := by
  have hsum : ∑ E ∈ W, population Ham ρ E = 1 := by
    rw [Finset.sum_subset hW hρ, sum_population]
  have hsum' : ∑ E ∈ W, population Ham ρ E * a E
      = ∑ E ∈ energies Ham, population Ham ρ E * a E :=
    Finset.sum_subset hW fun E hE hEW => by rw [hρ E hE hEW, zero_mul]
  have htot : ∑ E ∈ energies Ham, δ * population Ham ρ E = δ := by
    rw [← Finset.mul_sum, sum_population, mul_one]
  change ‖tr (dephase Ham ρ.op * A) - _‖ ≤ δ
  rw [hsum', dephase, Finset.sum_mul, tr_sum, Complex.ofReal_sum, ← Finset.sum_sub_distrib]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun E hE => ?_)).trans_eq htot
  rw [Complex.ofReal_mul]
  refine norm_tr_block_sub_le Ham ρ A fun hp => hA E ?_
  by_contra hEW
  exact hp (hρ E hE hEW)

/-- **Eigenstate thermalization implies thermal equilibrium**: if the energies of `ρ` lie in a
window of width `Δ` and `A` has the eigenstate thermalization property with an `L`-Lipschitz
function `a`, then `|Tr (ω A) - Tr (ρ_mc A)| ≤ 2δ + L Δ`, for all populations. -/
theorem norm_tr_equilibrium_sub_windowState_le {E₀ Δ : ℝ}
    (h : (windowEnergies Ham E₀ Δ).Nonempty) (ρ : DensityOperator H) (A : H →L[ℂ] H)
    {a : ℝ → ℝ} {δ : ℝ} {L : ℝ≥0}
    (hρ : ∀ E ∈ energies Ham, E ∉ windowEnergies Ham E₀ Δ → population Ham ρ E = 0)
    (hA : HasEigenstateThermalization Ham A a δ (windowEnergies Ham E₀ Δ))
    (ha : LipschitzOnWith L a (Icc E₀ (E₀ + Δ))) :
    ‖tr ((equilibriumState Ham ρ).op * A) - tr ((windowState Ham E₀ Δ h).op * A)‖
      ≤ 2 * δ + L * Δ := by
  set W := windowEnergies Ham E₀ Δ with hWdef
  have hW : W ⊆ energies Ham := Finset.filter_subset _ _
  set μ := windowState Ham E₀ Δ h with hμ
  have hμW : ∀ E ∈ energies Ham, E ∉ W → population Ham μ E = 0 := fun E _ hE =>
    population_windowState_of_notMem Ham E₀ Δ h hE
  have h1 := norm_tr_equilibrium_sub_sum_le Ham ρ A hW hρ hA
  have h2 := norm_tr_equilibrium_sub_sum_le Ham μ A hW hμW hA
  have hfix : (equilibriumState Ham μ).op = μ.op :=
    dephase_of_commute Ham (commute_windowState Ham E₀ Δ h)
  rw [hfix] at h2
  have hsum : ∀ τ : DensityOperator H, (∀ E ∈ energies Ham, E ∉ W → population Ham τ E = 0) →
      ∑ E ∈ W, population Ham τ E = 1 := fun τ hτ => by
    rw [Finset.sum_subset hW hτ, sum_population]
  have h3 : |∑ E ∈ W, population Ham ρ E * a E - ∑ F ∈ W, population Ham μ F * a F|
      ≤ L * Δ := by
    have heq : ∑ E ∈ W, population Ham ρ E * a E - ∑ F ∈ W, population Ham μ F * a F
        = ∑ E ∈ W, ∑ F ∈ W, population Ham ρ E * population Ham μ F * (a E - a F) := by
      have e : ∀ E F, population Ham ρ E * population Ham μ F * (a E - a F)
          = population Ham ρ E * a E * population Ham μ F
            - population Ham ρ E * (population Ham μ F * a F) := fun E F => by ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum ρ hρ,
        hsum μ hμW, mul_one, one_mul]
    have htot : ∑ E ∈ W, ∑ F ∈ W, population Ham ρ E * population Ham μ F * (L * Δ) = L * Δ := by
      simp only [← Finset.sum_mul, ← Finset.mul_sum, hsum μ hμW, mul_one, hsum ρ hρ, one_mul]
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum fun E hE => ?_)
      htot.le)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun F hF => ?_)
    have hEI := (Finset.mem_filter.mp hE).2
    have hFI := (Finset.mem_filter.mp hF).2
    have h0 := mul_nonneg (population_nonneg Ham ρ E) (population_nonneg Ham μ F)
    rw [abs_mul, abs_of_nonneg h0]
    refine mul_le_mul_of_nonneg_left ?_ h0
    have hlip := ha.dist_le_mul E hEI F hFI
    rw [Real.dist_eq, Real.dist_eq] at hlip
    refine hlip.trans (mul_le_mul_of_nonneg_left ?_ L.2)
    rw [abs_sub_le_iff]
    constructor <;> linarith [hEI.1, hEI.2, hFI.1, hFI.2]
  have h3' : ‖((∑ E ∈ W, population Ham ρ E * a E : ℝ) : ℂ)
      - ((∑ F ∈ W, population Ham μ F * a F : ℝ) : ℂ)‖ ≤ L * Δ := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact h3
  rw [norm_sub_rev] at h2
  have t1 := norm_sub_le_norm_sub_add_norm_sub (tr ((equilibriumState Ham ρ).op * A))
    ((∑ E ∈ W, population Ham ρ E * a E : ℝ) : ℂ) (tr (μ.op * A))
  have t2 := norm_sub_le_norm_sub_add_norm_sub ((∑ E ∈ W, population Ham ρ E * a E : ℝ) : ℂ)
    ((∑ F ∈ W, population Ham μ F * a F : ℝ) : ℂ) (tr (μ.op * A))
  linarith

/-- **At almost all times the expectation value is the microcanonical one**: the fraction of the
times with `|Tr (ρ t A) - Tr (ρ_mc A)| ≥ 2δ + LΔ + ε` has an upper limit of at most
`D ‖A‖² / (ε² d_eff)`. -/
theorem limsup_fraction_sub_windowState_le (hħ : ħ ≠ 0) {D : ℕ} (hD : GapMultiplicityLE Ham D)
    {E₀ Δ : ℝ} (h : (windowEnergies Ham E₀ Δ).Nonempty) (ρ : DensityOperator H)
    (A : H →L[ℂ] H) {a : ℝ → ℝ} {δ : ℝ} {L : ℝ≥0}
    (hρ : ∀ E ∈ energies Ham, E ∉ windowEnergies Ham E₀ Δ → population Ham ρ E = 0)
    (hA : HasEigenstateThermalization Ham A a δ (windowEnergies Ham E₀ Δ))
    (ha : LipschitzOnWith L a (Icc E₀ (E₀ + Δ))) {ε : ℝ} (hε : 0 < ε) :
    limsup (fun T => volume.real {t ∈ Icc 0 T | 2 * δ + L * Δ + ε
        ≤ ‖tr (evolve ħ (fun _ => Ham) ρ.op t * A) - tr ((windowState Ham E₀ Δ h).op * A)‖} / T)
      atTop ≤ D * ‖A‖ ^ 2 / effectiveDim Ham ρ / ε ^ 2 := by
  have htherm := norm_tr_equilibrium_sub_windowState_le Ham h ρ A hρ hA ha
  set x : ℝ → ℂ := fun t => tr (evolve ħ (fun _ => Ham) ρ.op t * A) with hx
  set w := tr ((equilibriumState Ham ρ).op * A)
  set m := tr ((windowState Ham E₀ Δ h).op * A)
  have hsub : ∀ T : ℝ, {t ∈ Icc 0 T | 2 * δ + L * Δ + ε ≤ ‖x t - m‖}
      ⊆ {t ∈ Icc 0 T | ε ≤ ‖x t - w‖} := fun T t ht => by
    refine ⟨ht.1, ?_⟩
    have h1 := norm_sub_le_norm_sub_add_norm_sub (x t) w m
    have h2 := ht.2
    linarith
  have hle : ∀ T, 0 ≤ T →
      volume.real {t ∈ Icc 0 T | 2 * δ + L * Δ + ε ≤ ‖x t - m‖} / T
        ≤ volume.real {t ∈ Icc 0 T | ε ≤ ‖x t - w‖} / T := fun T hT =>
    div_le_div_of_nonneg_right (measureReal_mono (hsub T)
      (measure_ne_top_of_subset (fun t ht => ht.1) measure_Icc_lt_top.ne)) hT
  have hco : IsCoboundedUnder (· ≤ ·) atTop
      fun T => volume.real {t ∈ Icc 0 T | 2 * δ + L * Δ + ε ≤ ‖x t - m‖} / T := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact div_nonneg measureReal_nonneg hT
  have hbdd : IsBoundedUnder (· ≤ ·) atTop
      fun T => volume.real {t ∈ Icc 0 T | ε ≤ ‖x t - w‖} / T := by
    refine isBoundedUnder_of_eventually_le (a := 1) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    rw [div_le_one hT]
    refine (measureReal_mono (s₁ := {t ∈ Icc 0 T | ε ≤ ‖x t - w‖}) (s₂ := Icc 0 T)
      (fun t ht => ht.1) measure_Icc_lt_top.ne).trans_eq ?_
    rw [Real.volume_real_Icc_of_le hT.le, sub_zero]
  refine (limsup_le_limsup ?_ hco hbdd).trans
    (limsup_fraction_deviation_le ħ Ham hħ hD ρ A hε)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
  exact hle T hT

end PhysicsMath.StatisticalMechanics.ClosedQuantumSystems
