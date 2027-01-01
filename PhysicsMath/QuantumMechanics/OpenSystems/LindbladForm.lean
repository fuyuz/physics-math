module

public import Mathlib.Analysis.Calculus.MeanValue
public import PhysicsMath.Mathematics.PositiveOperators
public import PhysicsMath.QuantumMechanics.OpenSystems.Generator

/-!
# The Lindblad form

For a self-adjoint `K` and operators `L k`, the map
`𝓛 X = -i [K, X] + ∑ k, (L k X (L k)† - ½ {(L k)† L k, X})`
generates an evolution without memory: `exp (t 𝓛)` is a channel for every `t ≥ 0`. That every
generator has this form is shown in `GKSL.lean`. The operators `L k` are called jump operators.
Here `ħ = 1`.

## Main definitions
- `lindbladian K L`: the generator above
- `lindbladEvolution K hK L`: the evolution `exp (t 𝓛)` of density operators

## Main results
- `isChannel_expMap_lindbladian`: `exp (t 𝓛)` is a channel
- `isMemorylessEvolution_lindbladEvolution`: **every Lindblad generator satisfies the
  postulate**
- `lindbladian_unitary_mix`, `lindbladian_shift`: different `K` and `L` give the same generator

## References
- G. Lindblad, *On the generators of quantum dynamical semigroups*, Commun. Math. Phys. 48, 119
  (1976)
- V. Gorini, A. Kossakowski, E. C. G. Sudarshan, *Completely positive dynamical semigroups of
  N-level systems*, J. Math. Phys. 17, 821 (1976)
- H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), §3.2
-/

@[expose] public section

open NormedSpace Filter Set ContinuousLinearMap
open scoped Topology NNReal ComplexConjugate TensorProduct

namespace PhysicsMath.QuantumMechanics.OpenSystems

open MixedStates MixedStates.DensityOperator Channels Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]
variable {ι : Type*} [Fintype ι]

/-! ### The generator -/

/-- The map `X ↦ A X B†`. -/
noncomputable def sandwich (A B : Op H) : SuperOp H H where
  toFun X := A * X * star B
  map_add' X Y := by rw [mul_add, add_mul]
  map_smul' c X := by rw [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

omit [FiniteDimensional ℂ H] in
@[simp]
theorem sandwich_apply (A B X : Op H) : sandwich A B X = A * X * star B := rfl

omit [FiniteDimensional ℂ H] in
/-- The Kraus form, written with products. -/
theorem krausMap_apply_mul (V : ι → Op H) (X : Op H) :
    krausMap V X = ∑ k, V k * X * star (V k) := rfl

/-- **The Lindblad generator** with the Hamiltonian `K` and the jump operators `L k`. -/
noncomputable def lindbladian (K : Op H) (L : ι → Op H) : SuperOp H H where
  toFun X := -Complex.I • (K * X - X * K)
    + ∑ k, (L k * X * star (L k)
      - (1 / 2 : ℂ) • (star (L k) * L k * X + X * (star (L k) * L k)))
  map_add' X Y := by
    simp only [mul_add, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, smul_add,
      smul_sub]
    abel
  map_smul' c X := by
    simp only [mul_smul_comm, smul_mul_assoc, RingHom.id_apply]
    rw [smul_add c, Finset.smul_sum]
    refine congr_arg₂ (· + ·) ?_ (Finset.sum_congr rfl fun k _ => ?_)
    · rw [← smul_sub, smul_comm]
    · rw [← smul_add, smul_sub c, smul_comm (1 / 2 : ℂ) c]

omit [FiniteDimensional ℂ H] in
theorem lindbladian_apply (K : Op H) (L : ι → Op H) (X : Op H) :
    lindbladian K L X = -Complex.I • (K * X - X * K)
      + ∑ k, (L k * X * star (L k)
        - (1 / 2 : ℂ) • (star (L k) * L k * X + X * (star (L k) * L k))) := rfl

/-- The operator `G = -iK - ½ ∑ (L k)† L k`, which acts on the state from both sides. -/
noncomputable def driftOperator (K : Op H) (L : ι → Op H) : Op H :=
  -Complex.I • K - (1 / 2 : ℂ) • ∑ k, star (L k) * L k

omit [FiniteDimensional ℂ H] in
/-- `𝓛 X = ∑ L X L† + G X + X G†`. -/
theorem lindbladian_eq {K : Op H} (hK : IsSelfAdjoint K) (L : ι → Op H) :
    lindbladian K L
      = krausMap L + sandwich (driftOperator K L) 1 + sandwich 1 (driftOperator K L) := by
  refine LinearMap.ext fun X => ?_
  have hW : star (∑ k, star (L k) * L k) = ∑ k, star (L k) * L k := by
    simp only [star_sum, star_mul, star_star]
  have hG : star (driftOperator K L)
      = Complex.I • K - (1 / 2 : ℂ) • ∑ k, star (L k) * L k := by
    rw [driftOperator, star_sub, star_smul, star_smul, hW, hK.star_eq]
    simp
  simp only [LinearMap.add_apply, sandwich_apply, star_one, mul_one, one_mul, hG,
    lindbladian_apply, krausMap_apply_mul]
  simp only [driftOperator, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    neg_smul, smul_sub, smul_add]
  simp only [neg_mul, smul_mul_assoc]
  abel

omit [FiniteDimensional ℂ H] in
/-- The generator does not change the trace. -/
theorem tr_lindbladian (K : Op H) (L : ι → Op H) (X : Op H) : tr (lindbladian K L X) = 0 := by
  have hadd : ∀ A B : Op H, tr (A + B) = tr A + tr B := fun A B => by simp [tr]
  have hsub : ∀ A B : Op H, tr (A - B) = tr A - tr B := fun A B => by simp [tr]
  have h : ∀ k, tr (L k * X * star (L k)
      - (1 / 2 : ℂ) • (star (L k) * L k * X + X * (star (L k) * L k))) = 0 := fun k => by
    rw [hsub, tr_smul, hadd, tr_mul_comm (L k * X), tr_mul_comm X (star (L k) * L k),
      ← mul_assoc]
    ring
  have h0 : tr (-Complex.I • (K * X - X * K)) = 0 := by
    rw [tr_smul, hsub, tr_mul_comm K X, sub_self, mul_zero]
  rw [lindbladian_apply, hadd, h0, tr_sum, Finset.sum_eq_zero fun k _ => h k, add_zero]

/-! ### The generated maps are channels -/

private theorem isCompletelyPositive_pow {Φ : SuperOp H H} (h : IsCompletelyPositive Φ)
    (n : ℕ) : IsCompletelyPositive (toCLM Φ ^ n).toLinearMap := by
  obtain ⟨m, V, hV⟩ := (isCompletelyPositive_iff_kraus _).mp h
  have hΦ : ∀ X, toCLM Φ X = krausMap V X := fun X => LinearMap.congr_fun hV X
  induction n with
  | zero =>
    have e : (toCLM Φ ^ 0).toLinearMap = krausMap fun _ : Unit => (1 : Op H) :=
      LinearMap.ext fun X => by simp [krausMap_apply_mul]
    rw [e]
    exact isCompletelyPositive_krausMap _
  | succ n ih =>
    obtain ⟨p, W, hW⟩ := (isCompletelyPositive_iff_kraus _).mp ih
    have hn : ∀ X, (toCLM Φ ^ n) X = krausMap W X := fun X => LinearMap.congr_fun hW X
    have e : (toCLM Φ ^ (n + 1)).toLinearMap
        = krausMap fun i : Fin m × Fin p => V i.1 * W i.2 := by
      refine LinearMap.ext fun X => ?_
      rw [ContinuousLinearMap.coe_coe, pow_succ', mul_apply_eq_comp, hΦ, hn]
      simp only [krausMap_apply_mul, Finset.mul_sum, Finset.sum_mul, star_mul, mul_assoc,
        Fintype.sum_prod_type]
    rw [e]
    exact isCompletelyPositive_krausMap _

/-- The Choi operator depends linearly on the map. -/
noncomputable def choiLinear : (Op H →L[ℂ] Op H) →ₗ[ℂ] Op (H ⊗[ℂ] Anc (Module.finrank ℂ H)) where
  toFun Φ := choiOperator Φ.toLinearMap
  map_add' Φ Ψ := by
    simp only [choiOperator, ampl, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe,
      _root_.add_apply, add_comp, comp_add, Finset.sum_add_distrib]
  map_smul' c Φ := by
    simp only [choiOperator, ampl, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.coe_coe,
      _root_.smul_apply, smul_comp, comp_smul, Finset.smul_sum, RingHom.id_apply]

/-- Completely positive maps form a closed set. -/
theorem isClosed_isCompletelyPositive :
    IsClosed {Φ : Op H →L[ℂ] Op H | IsCompletelyPositive Φ.toLinearMap} := by
  simp only [isCompletelyPositive_iff_choiOperator]
  exact isClosed_isPositive.preimage (choiLinear (H := H)).continuous_of_finiteDimensional

/-- **The Lindblad form generates channels**: `exp (t 𝓛)` is completely positive and preserves
the trace for every `t ≥ 0`. -/
theorem isChannel_expMap_lindbladian {K : Op H} (hK : IsSelfAdjoint K) (L : ι → Op H) {t : ℝ}
    (ht : 0 ≤ t) : IsChannel (expMap (lindbladian K L) t) := by
  refine ⟨?_, fun X => ?_⟩
  · set G := driftOperator K L with hG
    set F : ℝ → Op H →L[ℂ] Op H := fun h => toCLM (krausMap fun o : Option ι =>
      o.elim (1 + (h : ℂ) • G) fun k => (Real.sqrt h : ℂ) • L k) with hF
    have hstep : ∀ h : ℝ, 0 < h → h⁻¹ • (F h - 1)
        = toCLM (lindbladian K L) + h • toCLM (sandwich G G) := fun h hh => by
      refine ContinuousLinearMap.ext fun X => ?_
      have hs : (Real.sqrt h : ℂ) * (Real.sqrt h : ℂ) = h := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hh.le]
      have h1 : F h X = X + (h : ℂ) • lindbladian K L X
          + ((h : ℂ) * h) • sandwich G G X := by
        rw [lindbladian_eq hK]
        simp only [hF, LinearMap.coe_toContinuousLinearMap', krausMap_apply_mul,
          Fintype.sum_option, Option.elim_none, Option.elim_some, star_add, star_one, star_smul,
          Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul, hs,
          LinearMap.add_apply, sandwich_apply, ← hG, add_mul, mul_add, one_mul, mul_one,
          ← Finset.smul_sum, smul_add]
        abel
      simp only [smul_apply, sub_apply, add_apply, one_apply_eq_self, h1,
        LinearMap.coe_toContinuousLinearMap', ← Complex.coe_smul, Complex.ofReal_inv]
      have h0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
      rw [add_assoc, add_sub_cancel_left, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h0,
        one_smul, inv_mul_cancel_left₀ h0]
    rcases ht.eq_or_lt with rfl | ht'
    · have e : expMap (lindbladian K L) 0 = krausMap fun _ : Unit => (1 : Op H) :=
        LinearMap.ext fun X => by simp [krausMap_apply_mul]
      rw [e]
      exact isCompletelyPositive_krausMap _
    have hh : Tendsto (fun n : ℕ => t / n) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_div_atTop_nhds_zero_nat t, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_pos ht' (Nat.cast_pos.mpr hn)
    have hn : Tendsto (fun n : ℕ => (n : ℝ) * (t / n)) atTop (𝓝 t) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn.ne')]
    have hFd : Tendsto (fun n : ℕ => (t / n)⁻¹ • (F (t / n) - 1)) atTop
        (𝓝 (toCLM (lindbladian K L))) := by
      have h1 := (tendsto_nhds_of_tendsto_nhdsWithin hh).smul_const (toCLM (sandwich G G))
      have h2 := h1.const_add (toCLM (lindbladian K L))
      rw [zero_smul ℝ (toCLM (sandwich G G)), add_zero] at h2
      refine h2.congr' ?_
      filter_upwards [hh.eventually self_mem_nhdsWithin] with n hn
      exact (hstep _ hn).symm
    have hlim := tendsto_pow_exp hh hn hFd
    have e : expMap (lindbladian K L) t
        = (exp (t • toCLM (lindbladian K L)) : Op H →L[ℂ] Op H).toLinearMap := by
      rw [expMap, ofReal_smul_clm]
    rw [e]
    refine isClosed_isCompletelyPositive.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
    exact isCompletelyPositive_pow (isCompletelyPositive_krausMap
      fun o : Option ι => o.elim (1 + ((t / n : ℝ) : ℂ) • G)
        fun k => (Real.sqrt (t / n) : ℂ) • L k) n
  · have hd : ∀ s : ℝ, HasDerivAt
        (fun s => LinearMap.trace ℂ H (expMap (lindbladian K L) s X : H →ₗ[ℂ] H)) 0 s := fun s => by
      have h := (LinearMap.toContinuousLinearMap
        (LinearMap.trace ℂ H ∘ₗ coeLM ℂ)).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_expMap (lindbladian K L) X s)
      exact h.congr_deriv (tr_lindbladian K L _)
    have h := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rw [expMap_zero] at h
    exact h

/-- The evolution generated by the Lindblad form. -/
noncomputable def lindbladEvolution (K : Op H) (hK : IsSelfAdjoint K) (L : ι → Op H) (t : ℝ≥0) :
    DensityOperator H → DensityOperator H :=
  (isChannel_expMap_lindbladian hK L t.2).apply

/-- `𝓛` of the Lindblad form is the generator of `lindbladEvolution`. -/
theorem isGenerator_lindbladEvolution {K : Op H} (hK : IsSelfAdjoint K) (L : ι → Op H) :
    IsGenerator (lindbladEvolution K hK L) (lindbladian K L) := fun _ _ => rfl

/-- **Every Lindblad generator satisfies the postulate** of an evolution without memory. -/
theorem isMemorylessEvolution_lindbladEvolution {K : Op H} (hK : IsSelfAdjoint K)
    (L : ι → Op H) : IsMemorylessEvolution (lindbladEvolution K hK L) where
  physical t := (isChannel_expMap_lindbladian hK L t.2).isPhysicalOperation
  semigroup s t ρ := by
    refine DensityOperator.ext ?_
    rw [isGenerator_lindbladEvolution, isGenerator_lindbladEvolution,
      isGenerator_lindbladEvolution, NNReal.coe_add, expMap_add]
  continuous_zero ρ := by
    have h := (hasDerivAt_expMap (lindbladian K L) ρ.op 0).continuousAt.tendsto.comp
      (NNReal.continuous_coe.tendsto 0)
    rw [expMap_zero] at h
    exact h

/-! ### The freedom in the choice of `K` and `L` -/

omit [FiniteDimensional ℂ H] in
private theorem sum_unitary_mix [DecidableEq ι] {M : Type*} [AddCommGroup M] [Module ℂ M]
    {u : Matrix ι ι ℂ} (hu : u ∈ Matrix.unitaryGroup ι ℂ) (b : ι → ι → M) :
    ∑ k, ∑ l, ∑ m, (u k l * conj (u k m)) • b l m = ∑ l, b l l := by
  have h : ∀ l m, ∑ k, u k l * conj (u k m) = if m = l then 1 else 0 := fun l m => by
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp hu) m) l
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun k _ => by rw [Matrix.star_apply, mul_comm]; rfl
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_comm]
  simp [← Finset.sum_smul, h]

omit [FiniteDimensional ℂ H] in
/-- **The jump operators can be mixed unitarily**: `L k → ∑ l, u k l L l` with a unitary matrix
`u` gives the same generator. -/
theorem lindbladian_unitary_mix [DecidableEq ι] {u : Matrix ι ι ℂ}
    (hu : u ∈ Matrix.unitaryGroup ι ℂ) (K : Op H) (L : ι → Op H) :
    lindbladian K (fun k => ∑ l, u k l • L l) = lindbladian K L := by
  have h1 : ∀ X : Op H, ∑ k, (∑ l, u k l • L l) * X * star (∑ m, u k m • L m)
      = ∑ l, L l * X * star (L l) := fun X => by
    rw [← sum_unitary_mix hu fun l m => L l * X * star (L m)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [star_sum, star_smul, Complex.star_def, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => by rw [mul_comm]
  have h2 : ∑ k, star (∑ l, u k l • L l) * (∑ m, u k m • L m) = ∑ l, star (L l) * L l := by
    rw [← sum_unitary_mix hu fun m l => star (L l) * L m]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [star_sum, star_smul, Complex.star_def, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul]
  refine LinearMap.ext fun X => ?_
  simp only [lindbladian_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, h1, h2]

omit [FiniteDimensional ℂ H] in
/-- **The jump operators can be shifted**: `L k → L k + c k` with numbers `c k` gives the same
generator if `K` is changed by `(1/2i) ∑ (conj (c k) L k - c k (L k)†)`. -/
theorem lindbladian_shift (K : Op H) (L : ι → Op H) (c : ι → ℂ) :
    lindbladian (K + (2 * Complex.I)⁻¹ • ∑ k, (conj (c k) • L k - c k • star (L k)))
      (fun k => L k + c k • 1) = lindbladian K L := by
  refine LinearMap.ext fun X => ?_
  have hD : ∀ k, (L k + c k • 1) * X * star (L k + c k • 1)
      - (1 / 2 : ℂ) • (star (L k + c k • 1) * (L k + c k • 1) * X
        + X * (star (L k + c k • 1) * (L k + c k • 1)))
      = (L k * X * star (L k)
          - (1 / 2 : ℂ) • (star (L k) * L k * X + X * (star (L k) * L k)))
        + (1 / 2 : ℂ) • ((conj (c k) • L k - c k • star (L k)) * X
          - X * (conj (c k) • L k - c k • star (L k))) := fun k => by
    simp only [star_add, star_smul, star_one, Complex.star_def, add_mul, mul_add, sub_mul,
      mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_add, smul_sub, smul_smul]
    module
  have hI : -Complex.I * (2 * Complex.I)⁻¹ = -(1 / 2) := by
    field_simp
  simp only [lindbladian_apply, hD]
  rw [Finset.sum_add_distrib]
  set S := ∑ k, (conj (c k) • L k - c k • star (L k)) with hS
  have h1 : ∑ k, (1 / 2 : ℂ) • ((conj (c k) • L k - c k • star (L k)) * X
      - X * (conj (c k) • L k - c k • star (L k))) = (1 / 2 : ℂ) • (S * X - X * S) := by
    rw [hS, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
  have h2 : -Complex.I • ((K + (2 * Complex.I)⁻¹ • S) * X - X * (K + (2 * Complex.I)⁻¹ • S))
      = -Complex.I • (K * X - X * K) - (1 / 2 : ℂ) • (S * X - X * S) := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_sub_add_comm, ← smul_sub, smul_add,
      smul_smul, hI, neg_smul, sub_eq_add_neg _ ((1 / 2 : ℂ) • _),
      neg_smul (1 / 2 : ℂ)]
  rw [h1, h2]
  abel

end PhysicsMath.QuantumMechanics.OpenSystems
