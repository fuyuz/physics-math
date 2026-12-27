module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.QuantumMechanics.ManyBody.LiebRobinson
public import PhysicsMath.QuantumMechanics.ManyBody.SpectralGap.CorrelationBound

/-!
# A spectral gap implies exponential decay of correlations

The theorem of Hastings and Koma and of Nachtergaele and Sims. Let the interaction of a quantum
lattice system be local, `IsLocal Φ μ s` with `μ > 0`, and let its Hamiltonian have a unique
ground state `ψ` with a spectral gap `γ > 0`. Then for operators `A` of the sites `X` and `B` of
the sites `Y` at a distance of at least `r`,

`|⟨A B⟩ - ⟨A⟩ ⟨B⟩| ≤ e |X| ‖A‖ ‖B‖ e^{-r/ξ}`,   `ξ = (1 + 4 s/γ)/μ`.

The **correlation length** `ξ` depends on `μ`, `s` and `γ` only: not on the number of sites, on the
dimensions of the site spaces or on the graph. In terms of the Lieb–Robinson speed `c = 2 s/μ` it
is `ξ = 1/μ + 2 c/γ`: twice the distance that a signal travels in the time `1/γ`, plus the range
`1/μ` of the interaction. It is an upper bound, not the value of the correlation length of a model.

The contrapositive: a family of systems of all sizes with the same `μ` and `s`, whose unique ground
states have correlations that do not decay with the distance, has no uniform gap. Long-range
correlations in a unique ground state require excitations of arbitrarily low energy.

## Not covered
- Degenerate ground states. Uniqueness is necessary: see `Examples/IsingDegenerate`.
- Infinite lattices: `Λ` is finite, only the constants are uniform.
- Thermal states, and correlations between different times or imaginary times.
- Fermions, unbounded interactions, interactions that decay like a power of the distance.

## Main definitions
- `correlationLength μ s γ`

## Main results
- `norm_correlation_le_exp`: **exponential clustering**
- `not_uniform_gap`: correlations that do not decay exclude a uniform gap

## References
- M. B. Hastings, T. Koma, Commun. Math. Phys. 265, 781 (2006)
- B. Nachtergaele, R. Sims, Commun. Math. Phys. 265, 119 (2006)
- M. B. Hastings, Phys. Rev. B 69, 104431 (2004)
-/

@[expose] public section

open Matrix Finset MeasureTheory Set Real
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace PhysicsMath.QuantumMechanics.ManyBody

open Mathematics Interaction

/-- The bound `ξ = (1 + 4 s/γ)/μ` on the correlation length of a gapped system with a local
interaction of decay rate `μ` and strength `s`, and with the gap `γ`. -/
noncomputable def correlationLength (μ s γ : ℝ) : ℝ := (1 + 4 * s / γ) / μ

/-- The correlation length bound is positive. -/
theorem correlationLength_pos {μ s γ : ℝ} (hμ : 0 < μ) (hs : 0 ≤ s) (hγ : 0 < γ) :
    0 < correlationLength μ s γ := by
  unfold correlationLength
  positivity

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
variable {Q : Λ → Type*} [∀ x, Fintype (Q x)] [∀ x, DecidableEq (Q x)]

/-- An operator supported on no site is a multiple of the identity. -/
theorem IsSupportedOn.exists_eq_smul_one {A : Op Q} (hA : IsSupportedOn ∅ A) :
    ∃ c : ℂ, A = c • 1 := by
  obtain ⟨a, rfl⟩ := hA
  have : IsEmpty {x : Λ // x ∈ (∅ : Finset Λ)} := ⟨fun x => notMem_empty _ x.2⟩
  let i : Inside Q ∅ := fun x => isEmptyElim x
  refine ⟨a i i, ?_⟩
  have ha : a = a i i • 1 := by
    ext j k
    rw [Subsingleton.elim j i, Subsingleton.elim k i, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one]
  conv_lhs => rw [ha]
  rw [map_smul, map_one]

variable [PseudoMetricSpace Λ]

/-- **Exponential decay of correlations in a gapped ground state** (Hastings–Koma,
Nachtergaele–Sims). Let the interaction be local with decay rate `μ > 0` and strength `s`, let `ψ`
be the unique ground state with gap `γ`, let `A` be supported on `X`, `B` on `Y`, and let `r` be a
lower bound for the distance between `X` and `Y`. Then
`|⟨A B⟩ - ⟨A⟩ ⟨B⟩| ≤ e |X| ‖A‖ ‖B‖ e^{-r/ξ}` with `ξ = (1 + 4 s/γ)/μ`. -/
theorem norm_correlation_le_exp (Φ : Interaction Q) {μ s E₀ γ : ℝ} (hΦ : Φ.IsLocal μ s)
    (hμ : 0 < μ) {ψ : StateSpace Q} (hg : IsGappedGroundState Φ.hamiltonian E₀ γ ψ)
    {X Y : Finset Λ} {A B : Op Q} (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B) {r : ℝ}
    (hr : ∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y) :
    ‖correlation ψ A B‖
      ≤ exp 1 * X.card * ‖A‖ * ‖B‖ * exp (-r / correlationLength μ s γ) := by
  have hγ := hg.gap_pos
  have hψ := hg.norm_eq_one
  rcases X.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · obtain ⟨c, rfl⟩ := hA.exists_eq_smul_one
    simp [correlation_smul_one_left hψ]
  have hs : 0 ≤ s := hΦ.nonneg x
  set ξ := correlationLength μ s γ with hξ
  have hξ0 : 0 < ξ := correlationLength_pos hμ hs hγ
  have hcard : (1 : ℝ) ≤ X.card := by exact_mod_cast card_pos.2 ⟨x, hx⟩
  have hM : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  rcases le_or_gt r ξ with hrξ | hrξ
  -- within one correlation length the bound is trivial
  · have h1 : (1 : ℝ) ≤ exp 1 * exp (-r / ξ) := by
      rw [← exp_add]
      refine one_le_exp ?_
      rw [neg_div, ← sub_eq_add_neg, sub_nonneg, div_le_one hξ0]
      exact hrξ
    refine (norm_correlation_le hψ A B).trans ?_
    have h2 : (1 : ℝ) ≤ exp 1 * X.card * exp (-r / ξ) := by
      calc (1 : ℝ) = 1 * 1 := (one_mul 1).symm
        _ ≤ (exp 1 * exp (-r / ξ)) * X.card := mul_le_mul h1 hcard zero_le_one (by positivity)
        _ = exp 1 * X.card * exp (-r / ξ) := by ring
    refine (le_mul_of_one_le_left hM h2).trans_eq ?_
    ring
  have hr0 : 0 < r := hξ0.trans hrξ
  have hXY : Disjoint X Y := disjoint_left.2 fun z hz hzY => by
    have h := hr z hz z hzY
    rw [dist_self] at h
    exact absurd h (not_le.2 hr0)
  have hAB : Commute A B := hA.commute hB hXY
  -- the choice of the cut-off time `T` and of the width `α` of the filter
  set T := μ * r / (2 * s + γ / 2) with hT
  have hden : 0 < 2 * s + γ / 2 := by positivity
  have hT0 : 0 < T := div_pos (mul_pos hμ hr0) hden
  set α := γ / (2 * T) with hα
  have hα0 : 0 < α := by positivity
  have hrate : γ * T / 2 = r / ξ := by
    rw [hT, hξ, correlationLength]
    have h1 : (γ + 4 * s) ≠ 0 := (by positivity : (0 : ℝ) < γ + 4 * s).ne'
    have h2 : (2 * s * 2 + γ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * s * 2 + γ).ne'
    field_simp
    ring
  have hαT : α * T ^ 2 = r / ξ := by
    rw [← hrate, hα]
    field_simp
  have hγα : -γ ^ 2 / (4 * α) = -(r / ξ) := by
    rw [← hrate, hα]
    field_simp
    ring
  have hlight : 2 * s * T - μ * r = -(r / ξ) := by
    have h : μ * r = (2 * s + γ / 2) * T := by
      rw [hT]
      field_simp
    rw [h, ← hrate]
    ring
  set E := exp (-(r / ξ)) with hE
  have hE0 : 0 < E := exp_pos _
  have h1ξ : 1 ≤ r / ξ := (one_le_div hξ0).2 hrξ.le
  set H := Φ.hamiltonian with hH
  set g : ℝ → ℝ := fun t => exp (-α * t ^ 2) / t
    * (commutatorNorm H A B t + commutatorNorm H A B (-t)) with hg'
  have hgi : IntegrableOn g (Ioi 0) := integrableOn_commutatorNorm H hAB hα0
  -- short times: the Lieb–Robinson bound
  set K := 4 * (‖A‖ * ‖B‖) * X.card * exp (-μ * r) with hK
  have hK0 : 0 ≤ K := by positivity
  have hshort : ∫ t in Ioc 0 T, g t ≤ K * exp (2 * s * T) := by
    have hbound : ∀ t ∈ Ioc 0 T, g t ≤ K * (2 * s * exp (2 * s * t)) := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have h1 := lieb_robinson Φ hΦ hμ.le hA hB hXY hr t
      have h2 := lieb_robinson Φ hΦ hμ.le hA hB hXY hr (-t)
      rw [abs_of_pos ht0] at h1
      rw [abs_neg, abs_of_pos ht0] at h2
      have hexp : exp (2 * s * t) - 1 ≤ 2 * s * t * exp (2 * s * t) := by
        have h := add_one_le_exp (-(2 * s * t))
        have h' := mul_le_mul_of_nonneg_right h (exp_pos (2 * s * t)).le
        rw [← exp_add, neg_add_cancel, exp_zero] at h'
        linarith
      have hle1 : exp (-α * t ^ 2) ≤ 1 := by
        refine exp_le_one_iff.2 ?_
        rw [neg_mul]
        exact neg_nonpos.2 (mul_nonneg hα0.le (sq_nonneg _))
      have hsum : commutatorNorm H A B t + commutatorNorm H A B (-t)
          ≤ K * (exp (2 * s * t) - 1) := by
        refine (add_le_add h1 h2).trans_eq ?_
        rw [hK]
        ring
      have hnn : 0 ≤ commutatorNorm H A B t + commutatorNorm H A B (-t) :=
        add_nonneg (norm_nonneg _) (norm_nonneg _)
      calc g t ≤ 1 / t * (K * (2 * s * t * exp (2 * s * t))) := by
            refine mul_le_mul (div_le_div_of_nonneg_right hle1 ht0.le)
              (hsum.trans (mul_le_mul_of_nonneg_left hexp hK0)) hnn (by positivity)
        _ = K * (2 * s * exp (2 * s * t)) := by field_simp
    have hc : Continuous fun t => K * (2 * s * exp (2 * s * t)) := by fun_prop
    refine (setIntegral_mono_on (hgi.mono_set Ioc_subset_Ioi_self)
      (hc.integrableOn_Ioc) measurableSet_Ioc hbound).trans ?_
    have hd : ∀ t : ℝ, HasDerivAt (fun t => K * exp (2 * s * t))
        (K * (2 * s * exp (2 * s * t))) t := by
      intro t
      refine (((hasDerivAt_id t).const_mul (2 * s)).exp.const_mul K).congr_deriv ?_
      rw [id_eq]
      ring
    rw [← intervalIntegral.integral_of_le hT0.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        (hc.intervalIntegrable _ _)]
    exact sub_le_self _ (mul_nonneg hK0 (exp_pos _).le)
  -- long times: the Gaussian
  have hlong : ∫ t in Ioi T, g t ≤ 4 * (‖A‖ * ‖B‖) * (exp (-α * T ^ 2) / (2 * α * T ^ 2)) := by
    obtain ⟨hi, hle⟩ := integral_Ioi_exp_neg_mul_sq_div_le hα0 hT0
    refine (setIntegral_mono_on (hgi.mono_set (Ioi_subset_Ioi hT0.le))
      (hi.const_mul (4 * (‖A‖ * ‖B‖)))
      measurableSet_Ioi fun t ht => ?_).trans ?_
    · have ht0 : 0 < t := hT0.trans ht
      have h1 := commutatorNorm_le H A B t
      have h2 := commutatorNorm_le H A B (-t)
      refine (mul_le_mul_of_nonneg_left (add_le_add h1 h2)
        (div_nonneg (exp_pos _).le ht0.le)).trans_eq ?_
      ring
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hle (by positivity)
  have hsplit : ∫ t in Ioi (0 : ℝ), g t = (∫ t in Ioc 0 T, g t) + ∫ t in Ioi T, g t := by
    rw [← Ioc_union_Ioi_eq_Ioi hT0.le,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hgi.mono_set Ioc_subset_Ioi_self) (hgi.mono_set (Ioi_subset_Ioi hT0.le))]
  have hshort' : K * exp (2 * s * T) = 4 * (‖A‖ * ‖B‖) * X.card * E := by
    have h : exp (-μ * r) * exp (2 * s * T) = E := by
      rw [← exp_add, hE, ← hlight]
      congr 1
      ring
    rw [hK, ← h]
    ring
  have hlong' : 4 * (‖A‖ * ‖B‖) * (exp (-α * T ^ 2) / (2 * α * T ^ 2))
      ≤ 2 * (‖A‖ * ‖B‖) * E := by
    have h : exp (-α * T ^ 2) / (2 * α * T ^ 2) ≤ E / 2 := by
      rw [neg_mul, mul_assoc, hαT]
      exact div_le_div_of_nonneg_left hE0.le two_pos (by linarith)
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    ring
  have hI : ∫ t in Ioi (0 : ℝ), g t ≤ (‖A‖ * ‖B‖) * E * (4 * X.card + 2) := by
    rw [hsplit]
    refine (add_le_add (hshort.trans_eq hshort') (hlong.trans hlong')).trans_eq ?_
    ring
  have h := norm_correlation_le_integral H hg hAB hα0
  rw [hγα, ← hE] at h
  refine h.trans ?_
  have hπ : (1 / (2 * π)) * (4 * X.card + 2) + 1 ≤ exp 1 * X.card := by
    have h3 := pi_gt_three
    have he := exp_one_gt_d9
    have h1 : (1 / (2 * π)) * (4 * X.card + 2) ≤ (1 / 6) * (4 * X.card + 2) := by
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h2 : (2.7 : ℝ) * X.card ≤ exp 1 * X.card :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hexp : exp (-r / ξ) = E := by rw [hE, neg_div]
  rw [hexp]
  calc (1 / (2 * π)) * (∫ t in Ioi (0 : ℝ), g t) + ‖A‖ * ‖B‖ * E
      ≤ (1 / (2 * π)) * ((‖A‖ * ‖B‖) * E * (4 * X.card + 2)) + ‖A‖ * ‖B‖ * E :=
        add_le_add (mul_le_mul_of_nonneg_left hI (by positivity)) le_rfl
    _ = ((1 / (2 * π)) * (4 * X.card + 2) + 1) * ((‖A‖ * ‖B‖) * E) := by ring
    _ ≤ (exp 1 * X.card) * ((‖A‖ * ‖B‖) * E) :=
        mul_le_mul_of_nonneg_right hπ (mul_nonneg hM hE0.le)
    _ = exp 1 * X.card * ‖A‖ * ‖B‖ * E := by ring

/-- **No uniform gap without decay.** Consider a family of lattice systems (for example of all
sizes) whose interactions are local with the same `μ > 0` and `s`, each with a chosen state `ψ i`.
Suppose that the correlations in these states do not decay: there are `ε > 0` and `k` such that at
every distance `r` some member has normalized observables, one on at most `k` sites, at least `r`
apart, with a correlation of at least `ε`. Then there is no `γ > 0` such that every `ψ i` is the
unique ground state of its system with gap `γ`. -/
theorem not_uniform_gap {ι : Type*} {Λ : ι → Type*} [∀ i, Fintype (Λ i)] [∀ i, DecidableEq (Λ i)]
    [∀ i, PseudoMetricSpace (Λ i)] {Q : ∀ i, Λ i → Type*} [∀ i x, Fintype (Q i x)]
    [∀ i x, DecidableEq (Q i x)] (Φ : ∀ i, Interaction (Q i)) {μ s : ℝ}
    (hΦ : ∀ i, (Φ i).IsLocal μ s) (hμ : 0 < μ) (ψ : ∀ i, StateSpace (Q i))
    {ε : ℝ} (hε : 0 < ε) (k : ℕ)
    (hcorr : ∀ r : ℝ, ∃ i, ∃ X Y : Finset (Λ i), ∃ A B : Op (Q i), IsSupportedOn X A ∧
      IsSupportedOn Y B ∧ X.card ≤ k ∧ ‖A‖ ≤ 1 ∧ ‖B‖ ≤ 1 ∧ (∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y) ∧
      ε ≤ ‖correlation (ψ i) A B‖) :
    ¬∃ γ > 0, ∀ i, ∃ E₀, IsGappedGroundState (Φ i).hamiltonian E₀ γ (ψ i) := by
  rintro ⟨γ, hγ, hgap⟩
  -- a nonzero correlation needs a site, so the strength `s` is not negative
  have hs : 0 ≤ s := by
    obtain ⟨i, X, _, A, B, hA, _, _, _, _, _, hc⟩ := hcorr 0
    obtain ⟨E₀, hg⟩ := hgap i
    rcases X.eq_empty_or_nonempty with rfl | ⟨x, _⟩
    · obtain ⟨c, rfl⟩ := hA.exists_eq_smul_one
      rw [correlation_smul_one_left hg.norm_eq_one, norm_zero] at hc
      exact absurd hc (not_le.2 hε)
    · exact (hΦ i).nonneg x
  have hξ0 := correlationLength_pos hμ hs hγ
  set ξ := correlationLength μ s γ with hξ
  set r := ξ * (exp 1 * k / ε) with hr
  obtain ⟨i, X, Y, A, B, hA, hB, hk, hAn, hBn, hdist, hc⟩ := hcorr r
  obtain ⟨E₀, hg⟩ := hgap i
  have h := norm_correlation_le_exp (Φ i) (hΦ i) hμ hg hA hB hdist
  rw [← hξ] at h
  have hrξ : -r / ξ = -(exp 1 * k / ε) := by
    rw [hr, neg_div, mul_div_cancel_left₀ _ hξ0.ne']
  rw [hrξ] at h
  set n := exp 1 * k / ε with hn
  have hn0 : 0 ≤ n := by positivity
  have h1 : ‖correlation (ψ i) A B‖ ≤ exp 1 * k * exp (-n) := by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
    calc exp 1 * X.card * ‖A‖ * ‖B‖ ≤ exp 1 * k * 1 * 1 := by
          gcongr
      _ = exp 1 * k := by ring
  have h2 : n * exp (-n) < 1 := by
    have h3 : n < exp n := lt_of_lt_of_le (lt_add_one n) (add_one_le_exp n)
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    exact h3
  have h4 : exp 1 * k * exp (-n) = ε * (n * exp (-n)) := by
    rw [hn]
    field_simp
  have h5 : ε * (n * exp (-n)) < ε := mul_lt_of_lt_one_right hε h2
  linarith

end PhysicsMath.QuantumMechanics.ManyBody
