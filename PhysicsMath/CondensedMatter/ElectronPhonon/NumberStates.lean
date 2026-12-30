module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import PhysicsMath.CondensedMatter.ElectronPhonon.Modes
public import PhysicsMath.Mathematics.PiSeriesNormed

/-!
# The states of finitely many modes, in the basis of the numbers of quanta

A realization of `BosonModes`, so that its statements are not empty. A state is a family of
amplitudes `ψ(n)` for the numbers `n : κ → ℕ` of quanta. The domain consists of the families in
`ℓ²` for which `∑ (1 + |n|)^m |ψ(n)|²` converges for every `m`, where `|n| = ∑ n_j`, and

`(a_j ψ)(n) = √(n_j + 1) ψ(n + e_j)`, `(a†_j ψ)(n) = √n_j ψ(n - e_j)`.

For every family of amplitudes `f` there is a coherent vector.

## Physical input
None beyond the canonical commutation relations of `Modes.lean`.

## Main definitions
- `rapidStates κ`: the domain
- `numberModes κ`: the operators `a_j`, `a†_j` on it
- `coherentVector f`: the normalized coherent vector with the amplitudes `f`

## Main results
- `isCoherent_coherentVector`, `norm_coherentVector`
- `inner_coherentVector`: `⟨f|g⟩ = e^{∑ f̄ g - ∑ |f|²/2 - ∑ |g|²/2}`
- `inner_coherentVector_real`: for real amplitudes, `e^{-∑ (f - g)²/2}`
- `isLeast_linearHamiltonian`: `-Δ` is the lowest energy

## Not covered
The number states as eigenvectors of the Hamiltonian, the completeness of the excited states.

## References
- R. J. Glauber, *Coherent and incoherent states of the radiation field*,
  Phys. Rev. 131, 2766 (1963)
-/

@[expose] public section

open PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate ENNReal

namespace PhysicsMath.CondensedMatter.ElectronPhonon

variable {κ : Type*} [Fintype κ]

/-- A family of amplitudes that decreases fast with the number of quanta. -/
def IsRapid (ψ : (κ → ℕ) → ℂ) : Prop :=
  ∀ m : ℕ, Summable fun n => (1 + ∑ j, (n j : ℝ)) ^ m * ‖ψ n‖ ^ 2

private theorem one_le_quanta (n : κ → ℕ) : (1 : ℝ) ≤ 1 + ∑ j, (n j : ℝ) :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)

/-- A fast decreasing family is square summable. -/
theorem IsRapid.memℓp {ψ : (κ → ℕ) → ℂ} (h : IsRapid ψ) : Memℓp ψ 2 :=
  memℓp_gen (by simpa [ENNReal.toReal_ofNat] using h 0)

variable (κ) in
/-- **The domain**: the families in `ℓ²(κ → ℕ)` that decrease fast with the number of quanta. -/
def rapidStates : Submodule ℂ (lp (fun _ : κ → ℕ => ℂ) 2) where
  carrier := {ψ | IsRapid ψ}
  zero_mem' m := by simp
  add_mem' {ψ φ} hψ hφ m := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (((hψ m).mul_left 2).add ((hφ m).mul_left 2))
    · exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_quanta n)) _) (sq_nonneg _)
    · have h : ‖ψ n + φ n‖ ^ 2 ≤ 2 * ‖ψ n‖ ^ 2 + 2 * ‖φ n‖ ^ 2 := by
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
        linarith [two_mul_le_add_sq ‖ψ n‖ ‖φ n‖, add_sq ‖ψ n‖ ‖φ n‖]
      have h0 : 0 ≤ (1 + ∑ j, (n j : ℝ)) ^ m := pow_nonneg (zero_le_one.trans (one_le_quanta n)) _
      refine (mul_le_mul_of_nonneg_left h h0).trans_eq ?_
      ring
  smul_mem' c ψ hψ m := by
    refine ((hψ m).mul_left (‖c‖ ^ 2)).congr fun n => ?_
    simp only [FunLike.coe_smul, Pi.smul_apply, norm_smul]
    ring

/-- A fast decreasing family as a state of the domain. -/
def rapidState (ψ : (κ → ℕ) → ℂ) (h : IsRapid ψ) : rapidStates κ := ⟨⟨ψ, IsRapid.memℓp h⟩, h⟩

@[simp]
theorem rapidState_apply (ψ : (κ → ℕ) → ℂ) (h : IsRapid ψ) (n : κ → ℕ) :
    (rapidState ψ h : lp (fun _ : κ → ℕ => ℂ) 2) n = ψ n := rfl

theorem rapidStates_isRapid (ψ : rapidStates κ) : IsRapid ((ψ : lp (fun _ : κ → ℕ => ℂ) 2)) := ψ.2

theorem rapidStates_ext {ψ φ : rapidStates κ}
    (h : ∀ n, (ψ : lp (fun _ : κ → ℕ => ℂ) 2) n = (φ : lp (fun _ : κ → ℕ => ℂ) 2) n) : ψ = φ :=
  Subtype.ext (lp.ext (funext h))

variable [DecidableEq κ]

private theorem sum_add_single (n : κ → ℕ) (j : κ) :
    ∑ l, (((n + Pi.single j 1 : κ → ℕ) l : ℕ) : ℝ) = ∑ l, (n l : ℝ) + 1 := by
  simp only [Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib, ← Nat.cast_sum,
    Finset.sum_pi_single', Finset.mem_univ, ite_true, Nat.cast_one]

omit [Fintype κ] in
private theorem add_sub_single (n : κ → ℕ) (j : κ) : n + Pi.single j 1 - Pi.single j 1 = n := by
  funext l
  simp

omit [Fintype κ] in
/-- Removing a quantum from an occupied mode and adding it again. -/
theorem sub_add_single {n : κ → ℕ} {j : κ} (h : n j ≠ 0) :
    n - Pi.single j 1 + Pi.single j 1 = n := by
  funext l
  by_cases hl : l = j
  · subst hl
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [hl]

omit [Fintype κ] in
private theorem range_add_single (j : κ) (n : κ → ℕ) (h : n j ≠ 0) :
    n ∈ Set.range fun k : κ → ℕ => k + Pi.single j 1 :=
  ⟨n - Pi.single j 1, sub_add_single h⟩

/-- Lowering keeps the amplitudes fast decreasing. -/
theorem isRapid_lower {ψ : (κ → ℕ) → ℂ} (h : IsRapid ψ) (j : κ) :
    IsRapid fun n => (Real.sqrt (n j + 1) : ℂ) * ψ (n + Pi.single j 1) := by
  intro m
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
    ((h (m + 1)).comp_injective (add_left_injective (Pi.single j 1)))
  · exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_quanta n)) _) (sq_nonneg _)
  · have hn : (n j : ℝ) ≤ ∑ l, (n l : ℝ) :=
      Finset.single_le_sum (fun l _ => (Nat.cast_nonneg (n l) : (0 : ℝ) ≤ n l))
        (Finset.mem_univ j)
    have h0 : (0 : ℝ) ≤ n j + 1 := by positivity
    have h1 := one_le_quanta n
    simp only [Function.comp_apply, sum_add_single, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt h0]
    rw [pow_succ (_ : ℝ) m, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right (mul_le_mul ?_ (by linarith) h0 ?_) (sq_nonneg _)
    · exact pow_le_pow_left₀ (by linarith) (by linarith) m
    · exact pow_nonneg (by linarith) m

/-- Raising keeps the amplitudes fast decreasing. -/
theorem isRapid_raise {ψ : (κ → ℕ) → ℂ} (h : IsRapid ψ) (j : κ) :
    IsRapid fun n => (Real.sqrt (n j) : ℂ) * ψ (n - Pi.single j 1) := by
  intro m
  refine ((add_left_injective (Pi.single j 1 : κ → ℕ)).summable_iff fun n hn => ?_).1 ?_
  · have h0 : n j = 0 := by
      by_contra h0
      exact hn (range_add_single j n h0)
    simp [h0]
  · refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) ((h (m + 1)).mul_left (2 ^ m))
    · exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_quanta _)) _) (sq_nonneg _)
    · have hn : (n j : ℝ) ≤ ∑ l, (n l : ℝ) :=
        Finset.single_le_sum (fun l _ => (Nat.cast_nonneg (n l) : (0 : ℝ) ≤ n l))
          (Finset.mem_univ j)
      have h0 : (0 : ℝ) ≤ n j + 1 := by positivity
      have h1 := one_le_quanta n
      simp only [Function.comp_apply]
      rw [sum_add_single]
      simp only [add_sub_single, Pi.add_apply,
        Pi.single_eq_same, Nat.cast_add, Nat.cast_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h2 : (n j : ℝ) + 1 ≤ 1 + ∑ l, (n l : ℝ) := by linarith
      have key : (1 + (∑ l, (n l : ℝ) + 1)) ^ m * (n j + 1)
          ≤ 2 ^ m * (1 + ∑ l, (n l : ℝ)) ^ (m + 1) := by
        rw [pow_succ (1 + ∑ l, (n l : ℝ)), ← mul_assoc, ← mul_pow]
        exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) m) h2 h0
          (pow_nonneg (by linarith) m)
      refine le_of_eq_of_le ?_ ((mul_le_mul_of_nonneg_right key (sq_nonneg ‖ψ n‖)).trans_eq
        (mul_assoc _ _ _))
      rw [mul_pow, Real.sq_sqrt h0, mul_assoc]

/-- The lowering operator `(a_j ψ)(n) = √(n_j + 1) ψ(n + e_j)`. -/
noncomputable def lowerState (j : κ) : rapidStates κ →ₗ[ℂ] rapidStates κ where
  toFun ψ := rapidState _ (isRapid_lower (rapidStates_isRapid ψ) j)
  map_add' ψ φ := rapidStates_ext fun n => by
    simp only [rapidState_apply, Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
    ring
  map_smul' c ψ := rapidStates_ext fun n => by
    simp only [rapidState_apply, SetLike.val_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- The raising operator `(a†_j ψ)(n) = √n_j ψ(n - e_j)`. -/
noncomputable def raiseState (j : κ) : rapidStates κ →ₗ[ℂ] rapidStates κ where
  toFun ψ := rapidState _ (isRapid_raise (rapidStates_isRapid ψ) j)
  map_add' ψ φ := rapidStates_ext fun n => by
    simp only [rapidState_apply, Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
    ring
  map_smul' c ψ := rapidStates_ext fun n => by
    simp only [rapidState_apply, SetLike.val_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    ring

theorem lowerState_apply (j : κ) (ψ : rapidStates κ) (n : κ → ℕ) :
    (lowerState j ψ : lp (fun _ : κ → ℕ => ℂ) 2) n = (Real.sqrt (n j + 1) : ℂ)
      * (ψ : lp (fun _ : κ → ℕ => ℂ) 2) (n + Pi.single j 1) := by
  simp only [lowerState, LinearMap.coe_mk, AddHom.coe_mk, rapidState_apply]

theorem raiseState_apply (j : κ) (ψ : rapidStates κ) (n : κ → ℕ) :
    (raiseState j ψ : lp (fun _ : κ → ℕ => ℂ) 2) n = (Real.sqrt (n j) : ℂ)
      * (ψ : lp (fun _ : κ → ℕ => ℂ) 2) (n - Pi.single j 1) := by
  simp only [raiseState, LinearMap.coe_mk, AddHom.coe_mk, rapidState_apply]

omit [DecidableEq κ] in
/-- The component of a state in the number state `n`, as a linear map. -/
noncomputable def rapidComponent (n : κ → ℕ) : rapidStates κ →ₗ[ℂ] ℂ where
  toFun ψ := (ψ : lp (fun _ : κ → ℕ => ℂ) 2) n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [DecidableEq κ] in
@[simp] theorem rapidComponent_apply (n : κ → ℕ) (ψ : rapidStates κ) :
    rapidComponent n ψ = (ψ : lp (fun _ : κ → ℕ => ℂ) 2) n := rfl

/-- `a†_j a_j` counts the quanta of the mode `j`. -/
theorem raiseState_lowerState_apply (j : κ) (ψ : rapidStates κ) (n : κ → ℕ) :
    (raiseState j (lowerState j ψ) : lp (fun _ : κ → ℕ => ℂ) 2) n
      = (n j : ℂ) * (ψ : lp (fun _ : κ → ℕ => ℂ) 2) n := by
  rw [raiseState_apply, lowerState_apply]
  rcases eq_or_ne (n j) 0 with h | h
  · simp [h]
  have e : (((n - Pi.single j 1 : κ → ℕ) j : ℕ) : ℝ) + 1 = (n j : ℝ) := by
    rw [Pi.sub_apply, Pi.single_eq_same, Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h),
      Nat.cast_one, sub_add_cancel]
  rw [e, sub_add_single h, ← mul_assoc, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

omit [DecidableEq κ] in
/-- The inner product of the domain is that of `ℓ²`. -/
theorem inner_rapidStates (ψ φ : rapidStates κ) :
    ⟪ψ, φ⟫_ℂ = ∑' n, (φ : lp (fun _ : κ → ℕ => ℂ) 2) n
      * conj ((ψ : lp (fun _ : κ → ℕ => ℂ) 2) n) := by
  rw [Submodule.coe_inner, lp.inner_eq_tsum]
  simp only [RCLike.inner_apply]

/-- `a†_j` is the adjoint of `a_j`. -/
theorem inner_raiseState (j : κ) (φ ψ : rapidStates κ) :
    ⟪raiseState j φ, ψ⟫_ℂ = ⟪φ, lowerState j ψ⟫_ℂ := by
  rw [inner_rapidStates, inner_rapidStates]
  rw [← (add_left_injective (Pi.single j 1 : κ → ℕ)).tsum_eq]
  · refine tsum_congr fun n => ?_
    simp only [raiseState_apply, lowerState_apply, add_sub_single, Pi.add_apply,
      Pi.single_eq_same, Nat.cast_add, Nat.cast_one, map_mul, Complex.conj_ofReal]
    ring
  · intro n hn
    refine range_add_single j n fun h0 => hn ?_
    simp [raiseState_apply, h0]

/-- The canonical commutation relation `[a_j, a†_l] = δ_jl`. -/
theorem lower_raise (j l : κ) (ψ : rapidStates κ) :
    lowerState j (raiseState l ψ) - raiseState l (lowerState j ψ)
      = (if j = l then (1 : ℂ) else 0) • ψ := by
  refine rapidStates_ext fun n => ?_
  simp only [Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply, SetLike.val_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul, lowerState_apply, raiseState_apply]
  split_ifs with hjl
  · subst hjl
    have e1 : ((n + Pi.single j 1 : κ → ℕ) j : ℝ) = n j + 1 := by simp
    rw [e1, add_sub_single, one_mul]
    by_cases h0 : n j = 0
    · simp [h0]
    have e2 : (((n j - (Pi.single j 1 : κ → ℕ) j : ℕ)) : ℝ) + 1 = n j := by
      rw [Pi.single_eq_same, Nat.cast_pred (Nat.pos_of_ne_zero h0), sub_add_cancel]
    rw [sub_add_single h0, e2, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity),
      Real.mul_self_sqrt (by positivity)]
    push_cast
    ring
  · have e1 : ((n + Pi.single j 1 : κ → ℕ) l : ℕ) = n l := by simp [Ne.symm hjl]
    rw [e1, zero_mul]
    by_cases h0 : n l = 0
    · simp [h0]
    have e2 : n j - (Pi.single l 1 : κ → ℕ) j = n j := by simp [hjl]
    have e3 : n + Pi.single j 1 - Pi.single l 1 = n - Pi.single l 1 + Pi.single j 1 := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply]
      by_cases hi : i = l
      · subst hi
        simp [Ne.symm hjl]
      · simp [hi]
    rw [e2, e3]
    ring

/-- The lowering operators commute. -/
theorem lower_lower (j l : κ) (ψ : rapidStates κ) :
    lowerState j (lowerState l ψ) = lowerState l (lowerState j ψ) := by
  by_cases hjl : j = l
  · rw [hjl]
  refine rapidStates_ext fun n => ?_
  have e1 : ((n + Pi.single j 1 : κ → ℕ) l : ℕ) = n l := by simp [Ne.symm hjl]
  have e2 : ((n + Pi.single l 1 : κ → ℕ) j : ℕ) = n j := by simp [hjl]
  simp only [lowerState_apply, e1, e2, add_right_comm n (Pi.single j 1)]
  ring

variable (κ) in
/-- **The modes on the states of the numbers of quanta.** -/
noncomputable def numberModes : BosonModes κ (rapidStates κ) where
  a := lowerState
  adag := raiseState
  inner_adag := inner_raiseState
  comm_adag := lower_raise
  comm := lower_lower

/-! ### Coherent vectors -/

/-- The amplitudes `∏ f_j^{n_j}/√(n_j!)` of the exponential vector of `f`. -/
noncomputable def expAmplitude (f : κ → ℂ) (n : κ → ℕ) : ℂ :=
  ∏ j, f j ^ n j / (Real.sqrt (n j).factorial : ℂ)

omit [DecidableEq κ] in
private theorem conj_expAmplitude_mul (f g : κ → ℂ) (n : κ → ℕ) :
    expAmplitude g n * conj (expAmplitude f n)
      = ∏ j, (conj (f j) * g j) ^ n j / ((n j).factorial : ℂ) := by
  rw [expAmplitude, expAmplitude, map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have h : ((n j).factorial : ℂ)
      = (Real.sqrt (n j).factorial : ℂ) * (Real.sqrt (n j).factorial : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [h, map_div₀, map_pow, Complex.conj_ofReal, mul_pow, div_mul_div_comm, mul_comm (g j ^ n j)]

omit [DecidableEq κ] in
private theorem norm_sq_expAmplitude (f : κ → ℂ) (n : κ → ℕ) :
    ‖expAmplitude f n‖ ^ 2 = ∏ j, (‖f j‖ ^ 2) ^ n j / (n j).factorial := by
  rw [expAmplitude, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, ← pow_mul, mul_comm]

omit [DecidableEq κ] in
/-- The amplitudes of an exponential vector decrease fast. -/
theorem isRapid_expAmplitude (f : κ → ℂ) : IsRapid (expAmplitude f) := by
  intro m
  have hs : Summable fun n : κ → ℕ =>
      ∏ j, (Real.exp m * ‖f j‖ ^ 2) ^ n j / (n j).factorial :=
    (hasSum_pi_prod (f := fun j (k : ℕ) => (Real.exp m * ‖f j‖ ^ 2) ^ k / k.factorial)
      (fun j => Real.summable_pow_div_factorial _) fun j k => by positivity).summable
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · exact mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_quanta n)) _) (sq_nonneg _)
  · have h : (1 + ∑ j, (n j : ℝ)) ^ m ≤ ∏ j, Real.exp m ^ n j := by
      have h1 : 1 + ∑ j, (n j : ℝ) ≤ Real.exp (∑ j, (n j : ℝ)) := by
        rw [add_comm]
        exact Real.add_one_le_exp _
      refine (pow_le_pow_left₀ (zero_le_one.trans (one_le_quanta n)) h1 m).trans_eq ?_
      rw [← Real.exp_natCast_mul, Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Real.exp_natCast_mul, mul_comm]
    rw [norm_sq_expAmplitude]
    refine (mul_le_mul_of_nonneg_right h (Finset.prod_nonneg fun j _ => by positivity)).trans_eq ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => by rw [mul_pow, mul_div_assoc]

/-- The exponential vector `∑ₙ ∏ f_j^{n_j}/√(n_j!) |n⟩`, a coherent vector that is not
normalized. -/
noncomputable def expState (f : κ → ℂ) : rapidStates κ :=
  rapidState (expAmplitude f) (isRapid_expAmplitude f)

theorem isCoherent_expState (f : κ → ℂ) : (numberModes κ).IsCoherent f (expState f) := by
  intro j
  refine rapidStates_ext fun n => ?_
  change (lowerState j (expState f) : lp (fun _ : κ → ℕ => ℂ) 2) n = _
  simp only [lowerState_apply, expState, rapidState_apply, SetLike.val_smul, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]
  have h : ∀ l, l ≠ j → ((n + Pi.single j 1 : κ → ℕ) l : ℕ) = n l := fun l hl => by simp [hl]
  rw [expAmplitude, expAmplitude, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    Finset.prod_congr rfl fun l hl => by rw [h l (Finset.ne_of_mem_erase hl)]]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  have e : ((n + Pi.single j 1 : κ → ℕ) j : ℕ) = n j + 1 := by simp
  have h1 : (Real.sqrt (n j + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  have h2 : (Real.sqrt (n j).factorial : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity))
  rw [e, Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Nat.cast_succ,
    Complex.ofReal_mul, pow_succ]
  field_simp

omit [DecidableEq κ] in
/-- The overlap of two exponential vectors. -/
theorem inner_expState (f g : κ → ℂ) :
    ⟪expState f, expState g⟫_ℂ = Complex.exp (∑ j, conj (f j) * g j) := by
  rw [inner_rapidStates]
  simp only [expState, rapidState_apply, conj_expAmplitude_mul]
  have h := hasSum_pi_prod_of_summable_norm
    (f := fun j (k : ℕ) => (conj (f j) * g j) ^ k / (k.factorial : ℂ))
    fun j => NormedSpace.norm_expSeries_div_summable (conj (f j) * g j)
  rw [h.tsum_eq, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp _).tsum_eq

/-- The **normalized coherent vector** with the amplitudes `f`. -/
noncomputable def coherentVector (f : κ → ℂ) : rapidStates κ :=
  (Real.exp (-(∑ j, ‖f j‖ ^ 2) / 2) : ℂ) • expState f

theorem isCoherent_coherentVector (f : κ → ℂ) :
    (numberModes κ).IsCoherent f (coherentVector f) := by
  intro j
  rw [coherentVector, map_smul, isCoherent_expState f j, smul_comm]

omit [DecidableEq κ] in
/-- The overlap of two coherent vectors. -/
theorem inner_coherentVector (f g : κ → ℂ) :
    ⟪coherentVector f, coherentVector g⟫_ℂ
      = Complex.exp (∑ j, conj (f j) * g j - (∑ j, (‖f j‖ : ℂ) ^ 2) / 2
          - (∑ j, (‖g j‖ : ℂ) ^ 2) / 2) := by
  rw [coherentVector, coherentVector]
  rw [Submodule.coe_inner, Submodule.coe_smul, Submodule.coe_smul, inner_smul_left,
    inner_smul_right, ← Submodule.coe_inner, inner_expState,
    Complex.conj_ofReal, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [DecidableEq κ] in
/-- **The overlap for real amplitudes** is `e^{-∑ (f - g)²/2}`. -/
theorem inner_coherentVector_real (f g : κ → ℝ) :
    ⟪coherentVector fun j => (f j : ℂ), coherentVector fun j => (g j : ℂ)⟫_ℂ
      = (Real.exp (-(∑ j, (f j - g j) ^ 2) / 2) : ℂ) := by
  rw [inner_coherentVector, Complex.ofReal_exp]
  congr 1
  simp only [Complex.conj_ofReal, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow,
    sq_abs, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  push_cast
  ring

omit [DecidableEq κ] in
@[simp]
theorem norm_coherentVector (f : κ → ℂ) : ‖coherentVector f‖ = 1 := by
  have h : ⟪coherentVector f, coherentVector f⟫_ℂ = 1 := by
    rw [inner_coherentVector]
    simp only [Complex.conj_mul']
    rw [show (∑ j, (‖f j‖ : ℂ) ^ 2) - (∑ j, (‖f j‖ : ℂ) ^ 2) / 2
      - (∑ j, (‖f j‖ : ℂ) ^ 2) / 2 = 0 by ring, Complex.exp_zero]
  have h2 : ‖coherentVector f‖ ^ 2 = 1 := by
    rw [@norm_sq_eq_re_inner ℂ, h, RCLike.one_re]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

/-- **The lowest energy of the modes with a linear coupling** is `-Δ`. -/
theorem isLeast_linearHamiltonian {ω : κ → ℝ} (hω : ∀ j, 0 < ω j) (g : κ → ℂ) :
    IsLeast ((fun ψ : rapidStates κ => (⟪ψ, (numberModes κ).linearHamiltonian ω g ψ⟫_ℂ).re) ''
      {ψ | ‖ψ‖ = 1}) (-relaxationEnergy ω g) := by
  constructor
  · refine ⟨coherentVector (-fun j => g j / ω j), norm_coherentVector _, ?_⟩
    have h := ((numberModes κ).energy_eq_iff (g := g) hω _).2 (isCoherent_coherentVector _)
    rwa [norm_coherentVector, one_pow, mul_one] at h
  · rintro _ ⟨ψ, hψ, rfl⟩
    have h := (numberModes κ).neg_relaxationEnergy_le (g := g) hω ψ
    rwa [show ‖ψ‖ = 1 from hψ, one_pow, mul_one] at h

end PhysicsMath.CondensedMatter.ElectronPhonon
