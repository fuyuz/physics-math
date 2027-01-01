module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Compact
public import PhysicsMath.Mathematics.SectorMinimum

/-!
# The least energy of a negative Gram matrix, and the persistence of a simple top eigenvalue

The matrices `-c A†A` and `-c AA†` with `c ≥ 0` have the same least eigenvalue. If the largest
eigenvalue of a Hermitian matrix `M(x₀)` is simple with the eigenvector `u`, and `u` remains an
eigenvector of `M(x)`, then it remains an eigenvector of the largest eigenvalue for `x` near `x₀`.
No physical assumption is used.

## Main results
- `quadForm_conjTranspose_mul_self`
- `sqNorm_mulVec_le_of_conjTranspose`
- `isLeastEnergy_neg_gram`, `exists_eigenvector_gram_iff`
- `eventually_quadForm_le_of_eigenvector`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Matrix Finset Filter
open scoped Topology ComplexConjugate ComplexOrder

variable {m n : Type*} [Fintype m] [Fintype n]

/-- `⟨ψ, A†A ψ⟩ = |Aψ|²`. -/
theorem quadForm_conjTranspose_mul_self (A : Matrix m n ℂ) (ψ : n → ℂ) :
    quadForm (Aᴴ * A) ψ = sqNorm (A *ᵥ ψ) := by
  rw [quadForm, sqNorm, ← mulVec_mulVec, dotProduct_mulVec (star ψ), ← star_mulVec]

/-- A bound for the adjoint is a bound for the matrix. -/
theorem sqNorm_mulVec_le_of_conjTranspose {A : Matrix m n ℂ} {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ v, sqNorm (Aᴴ *ᵥ v) ≤ l * sqNorm v) (ψ : n → ℂ) :
    sqNorm (A *ᵥ ψ) ≤ l * sqNorm ψ := by
  have key : ∀ t : ℝ, t * sqNorm (A *ᵥ ψ) ≤ (t ^ 2 * sqNorm ψ + l * sqNorm (A *ᵥ ψ)) / 2 := by
    intro t
    have h1 := (le_abs_self _).trans
      (abs_re_star_dotProduct_le ((t : ℂ) • ψ) (Aᴴ *ᵥ (A *ᵥ ψ)))
    have e : (star ((t : ℂ) • ψ) ⬝ᵥ (Aᴴ *ᵥ (A *ᵥ ψ))).re = t * sqNorm (A *ᵥ ψ) := by
      rw [star_smul, smul_dotProduct, Complex.star_def, Complex.conj_ofReal, smul_eq_mul,
        Complex.re_ofReal_mul, ← quadForm_conjTranspose_mul_self, quadForm, mulVec_mulVec]
    rw [e, sqNorm_smul, Complex.normSq_ofReal, ← sq] at h1
    exact h1.trans (by linarith [h (A *ᵥ ψ)])
  have S0 := sqNorm_nonneg (A *ᵥ ψ)
  have N0 := sqNorm_nonneg ψ
  rcases hl.eq_or_lt with rfl | hl
  · have h1 := key (sqNorm (A *ᵥ ψ) / (sqNorm ψ + 1))
    rw [zero_mul, add_zero, div_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div,
      div_le_div_iff₀ (by positivity) (by positivity)] at h1
    have h2 : sqNorm (A *ᵥ ψ) ^ 2 * (sqNorm ψ + 1) * (sqNorm ψ + 2) ≤ 0 := by nlinarith
    have h3 : sqNorm (A *ᵥ ψ) ^ 2 ≤ 0 := by
      have : 0 < (sqNorm ψ + 1) * (sqNorm ψ + 2) := by positivity
      exact nonpos_of_mul_nonpos_left (by rwa [mul_assoc] at h2) this
    rw [zero_mul]
    exact (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))).le
  · have h1 := key l
    refine le_of_mul_le_mul_left ?_ hl
    nlinarith

/-- **`-c A†A` has the same least eigenvalue as `-c AA†`**, for `c ≥ 0`. -/
theorem isLeastEnergy_neg_gram [Nonempty n] {A : Matrix m n ℂ} {c E : ℝ} (hc : 0 ≤ c)
    (h : IsLeastEnergy (-(c : ℂ) • (A * Aᴴ)) (fun _ => True) E) :
    IsLeastEnergy (-(c : ℂ) • (Aᴴ * A)) (fun _ => True) E := by
  have formA : ∀ v : m → ℂ, quadForm (-(c : ℂ) • (A * Aᴴ)) v = -c * sqNorm (Aᴴ *ᵥ v) := by
    intro v
    have := quadForm_conjTranspose_mul_self Aᴴ v
    rw [conjTranspose_conjTranspose] at this
    rw [quadForm_neg_ofReal_smul, this]
  have formB : ∀ v : n → ℂ, quadForm (-(c : ℂ) • (Aᴴ * A)) v = -c * sqNorm (A *ᵥ v) := by
    intro v
    rw [quadForm_neg_ofReal_smul, quadForm_conjTranspose_mul_self]
  obtain ⟨v, hv, -, hvE⟩ := h.exists_eigenvector
  have hE : E ≤ 0 := by
    have e := quadForm_of_mulVec_eq hvE
    rw [formA] at e
    have : E * sqNorm v ≤ 0 * sqNorm v := by
      rw [zero_mul, ← e, neg_mul, neg_nonpos]
      exact mul_nonneg hc (sqNorm_nonneg _)
    exact le_of_mul_le_mul_right this (sqNorm_pos hv)
  have bound : ∀ ψ : n → ℂ, c * sqNorm (A *ᵥ ψ) ≤ -E * sqNorm ψ := by
    intro ψ
    rcases hc.eq_or_lt with rfl | hc
    · rw [zero_mul]
      exact mul_nonneg (neg_nonneg.2 hE) (sqNorm_nonneg _)
    have h' : ∀ w : m → ℂ, sqNorm (Aᴴ *ᵥ w) ≤ -E / c * sqNorm w := by
      intro w
      have := h.le_quadForm w fun _ hi => absurd trivial hi
      rw [formA] at this
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith
    have := mul_le_mul_of_nonneg_left
      (sqNorm_mulVec_le_of_conjTranspose (div_nonneg (neg_nonneg.2 hE) hc.le) h' ψ) hc.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hc.ne'] at this
  refine ⟨?_, fun ψ _ => by rw [formB]; linarith [bound ψ]⟩
  by_cases h0 : E = 0
  · classical
    obtain ⟨i⟩ := ‹Nonempty n›
    refine ⟨Pi.single i 1, Pi.single_ne_zero_iff.2 one_ne_zero, fun _ hi => absurd trivial hi, ?_⟩
    have b := bound (Pi.single i 1)
    rw [h0, neg_zero, zero_mul] at b
    have z : (c : ℂ) • (A *ᵥ Pi.single i 1) = 0 := by
      rcases hc.eq_or_lt with rfl | hc
      · rw [Complex.ofReal_zero, zero_smul]
      have : sqNorm (A *ᵥ Pi.single i 1) = 0 :=
        le_antisymm (nonpos_of_mul_nonpos_right b hc) (sqNorm_nonneg _)
      have : A *ᵥ Pi.single i 1 = 0 := by
        by_contra hne
        exact (sqNorm_pos hne).ne' this
      rw [this, smul_zero]
    rw [h0, Complex.ofReal_zero, zero_smul, smul_mulVec, ← mulVec_mulVec, neg_smul,
      ← mulVec_smul, z, mulVec_zero, neg_zero]
  · refine ⟨Aᴴ *ᵥ v, fun h1 => ?_, fun _ hi => absurd trivial hi, ?_⟩
    · rw [smul_mulVec, ← mulVec_mulVec, h1, mulVec_zero, smul_zero] at hvE
      exact smul_ne_zero (Complex.ofReal_ne_zero.2 h0) hv hvE.symm
    · have := congrArg (fun w => Aᴴ *ᵥ w) hvE
      simp only [mulVec_smul, smul_mulVec, ← mulVec_mulVec] at this
      rw [smul_mulVec, ← mulVec_mulVec]
      exact this

private theorem exists_eigenvector_mul_swap (B : Matrix m n ℂ) (C : Matrix n m ℂ) (c : ℂ)
    {E : ℂ} (hE : E ≠ 0) (h : ∃ ψ : n → ℂ, ψ ≠ 0 ∧ (c • (C * B)) *ᵥ ψ = E • ψ) :
    ∃ v : m → ℂ, v ≠ 0 ∧ (c • (B * C)) *ᵥ v = E • v := by
  obtain ⟨ψ, h0, h⟩ := h
  refine ⟨B *ᵥ ψ, fun h1 => ?_, ?_⟩
  · rw [smul_mulVec, ← mulVec_mulVec, h1, mulVec_zero, smul_zero] at h
    exact smul_ne_zero hE h0 h.symm
  · have := congrArg (fun w => B *ᵥ w) h
    simp only [mulVec_smul, smul_mulVec, ← mulVec_mulVec] at this
    rw [smul_mulVec, ← mulVec_mulVec]
    exact this

/-- **`c A†A` and `c AA†` have the same nonzero eigenvalues.** -/
theorem exists_eigenvector_gram_iff (A : Matrix m n ℂ) (c : ℂ) {E : ℂ} (hE : E ≠ 0) :
    (∃ ψ : n → ℂ, ψ ≠ 0 ∧ (c • (Aᴴ * A)) *ᵥ ψ = E • ψ)
      ↔ ∃ v : m → ℂ, v ≠ 0 ∧ (c • (A * Aᴴ)) *ᵥ v = E • v :=
  ⟨exists_eigenvector_mul_swap A Aᴴ c hE, exists_eigenvector_mul_swap Aᴴ A c hE⟩

private theorem abs_quadForm_le_sum (M : Matrix m m ℂ) (w : m → ℂ) :
    |quadForm M w| ≤ (∑ i, ∑ j, ‖M i j‖) * sqNorm w := by
  have le : ∀ i, ‖w i‖ ^ 2 ≤ sqNorm w := by
    intro i
    rw [sqNorm_eq_sum, ← Complex.normSq_eq_norm_sq]
    exact single_le_sum (f := fun i => Complex.normSq (w i))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)
  have two : ∀ i j, ‖w i‖ * ‖w j‖ ≤ sqNorm w := by
    intro i j
    nlinarith [le i, le j, sq_nonneg (‖w i‖ - ‖w j‖)]
  rw [quadForm, sum_mul]
  refine (Complex.abs_re_le_norm _).trans ?_
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [mulVec, dotProduct, mul_sum, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, Pi.star_apply, norm_star, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (two i j) (norm_nonneg _)

private theorem continuous_sqNorm : Continuous (sqNorm (m := m)) := by
  rw [show (sqNorm (m := m)) = fun w => ∑ i, Complex.normSq (w i) from funext sqNorm_eq_sum]
  exact continuous_finsetSum _ fun i _ => Complex.continuous_normSq.comp (continuous_apply i)

private theorem quadForm_smul (M : Matrix m m ℂ) (c : ℂ) (w : m → ℂ) :
    quadForm M (c • w) = Complex.normSq c * quadForm M w := by
  rw [quadForm, quadForm, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul,
    smul_eq_mul, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul]

/-- If the bound `⟨w, Mw⟩ < λ |w|²` holds for all `w ≠ 0` orthogonal to `u`, it holds with a
gap. -/
private theorem exists_gap {M : Matrix m m ℂ} {u : m → ℂ} {l : ℝ}
    (h : ∀ w, sqNorm w = 1 → star u ⬝ᵥ w = 0 → quadForm M w < l) :
    ∃ γ > 0, ∀ w, star u ⬝ᵥ w = 0 → quadForm M w ≤ (l - γ) * sqNorm w := by
  set S : Set (m → ℂ) := {w | sqNorm w = 1 ∧ star u ⬝ᵥ w = 0} with hS
  have hQ : Continuous (quadForm M) := by
    unfold quadForm
    exact Complex.continuous_re.comp
      (continuous_star.dotProduct (Continuous.matrix_mulVec continuous_const continuous_id))
  have hclosed : IsClosed S :=
    (isClosed_eq continuous_sqNorm continuous_const).inter
      (isClosed_eq (Continuous.dotProduct continuous_const continuous_id) continuous_const)
  have hbdd : Bornology.IsBounded S := by
    refine (Metric.isBounded_closedBall (x := (0 : m → ℂ)) (r := 1)).subset fun w hw => ?_
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have : Complex.normSq (w i) ≤ 1 := by
      rw [← hw.1, sqNorm_eq_sum]
      exact single_le_sum (f := fun i => Complex.normSq (w i))
        (fun _ _ => Complex.normSq_nonneg _) (mem_univ i)
    rw [Complex.normSq_eq_norm_sq] at this
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
  have hcompact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  have scale : ∀ γ, (∀ w ∈ S, quadForm M w ≤ l - γ) →
      ∀ w, star u ⬝ᵥ w = 0 → quadForm M w ≤ (l - γ) * sqNorm w := by
    intro γ hγ w hw
    rcases eq_or_ne w 0 with rfl | h0
    · simp [quadForm, sqNorm]
    have hs := sqNorm_pos h0
    set t : ℂ := (((√(sqNorm w))⁻¹ : ℝ) : ℂ) with ht
    have nt : Complex.normSq t = (sqNorm w)⁻¹ := by
      rw [ht, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt hs.le]
    have mem : t • w ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [sqNorm_smul, nt, inv_mul_cancel₀ hs.ne']
      · rw [dotProduct_smul, hw, smul_zero]
    have := hγ _ mem
    rwa [quadForm_smul, nt, inv_mul_le_iff₀ hs, mul_comm] at this
  rcases S.eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, scale 1 fun w hw => by simp [he] at hw⟩
  obtain ⟨w₀, hw₀, hmax⟩ := hcompact.exists_isMaxOn hne hQ.continuousOn
  refine ⟨l - quadForm M w₀, sub_pos.2 (h w₀ hw₀.1 hw₀.2), scale _ fun w hw => ?_⟩
  rw [sub_sub_cancel]
  exact hmax hw

/-- **Pythagoras for an eigenvector** `u` of a Hermitian matrix and a vector `w` orthogonal to
it: neither the form nor the norm have cross terms. -/
private theorem quadForm_smul_add_of_orthogonal {M : Matrix m m ℂ} (hM : M.IsHermitian)
    {u w : m → ℂ} {l : ℝ} (hx : M *ᵥ u = (l : ℂ) • u) (orth : star u ⬝ᵥ w = 0) (c : ℂ) :
    quadForm M (c • u + w) = Complex.normSq c * (l * sqNorm u) + quadForm M w
      ∧ sqNorm (c • u + w) = Complex.normSq c * sqNorm u + sqNorm w := by
  have orth' : star w ⬝ᵥ u = 0 := by rw [star_dotProduct, orth, star_zero]
  have cross : star u ⬝ᵥ (M *ᵥ w) = 0 := by
    rw [dotProduct_mulVec, ← hM.eq, ← star_mulVec, hx, star_smul, smul_dotProduct, orth,
      smul_zero]
  constructor
  · rw [← quadForm_of_mulVec_eq hx, ← quadForm_smul]
    simp only [quadForm, mulVec_add, star_add, add_dotProduct, dotProduct_add, Complex.add_re]
    have z1 : star (c • u) ⬝ᵥ (M *ᵥ w) = 0 := by
      rw [star_smul, smul_dotProduct, cross, smul_zero]
    have z2 : star w ⬝ᵥ (M *ᵥ (c • u)) = 0 := by
      rw [mulVec_smul, hx, dotProduct_smul, dotProduct_smul, orth', smul_zero, smul_zero]
    rw [z1, z2]
    simp
  · have z1 : star (c • u) ⬝ᵥ w = 0 := by rw [star_smul, smul_dotProduct, orth, smul_zero]
    have z2 : star w ⬝ᵥ (c • u) = 0 := by rw [dotProduct_smul, orth', smul_zero]
    rw [← sqNorm_smul]
    simp only [sqNorm, star_add, add_dotProduct, dotProduct_add, Complex.add_re, z1, z2]
    simp

/-- **A simple top eigenvalue persists**: if `u` is an eigenvector of `M x` for all `x` near `x₀`,
with the largest eigenvalue at `x₀`, which is reached only by the multiples of `u`, then `u` has
the largest eigenvalue of `M x` for all `x` near `x₀`. -/
theorem eventually_quadForm_le_of_eigenvector {X : Type*} [TopologicalSpace X]
    {M : X → Matrix m m ℂ} {x₀ : X} {u : m → ℂ} {l : X → ℝ} (hu : u ≠ 0)
    (hc : ∀ i j, ContinuousAt (fun x => M x i j) x₀) (hM : ∀ x, (M x).IsHermitian)
    (heig : ∀ᶠ x in 𝓝 x₀, M x *ᵥ u = (l x : ℂ) • u)
    (hle : ∀ v, quadForm (M x₀) v ≤ l x₀ * sqNorm v)
    (hsimple : ∀ v, quadForm (M x₀) v = l x₀ * sqNorm v → ∃ c : ℂ, v = c • u) :
    ∀ᶠ x in 𝓝 x₀, ∀ v, quadForm (M x) v ≤ l x * sqNorm v := by
  have su : star u ⬝ᵥ u = (sqNorm u : ℂ) :=
    Complex.ext rfl (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg u)).2.symm
  have su0 : (sqNorm u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (sqNorm_pos hu).ne'
  obtain ⟨γ, γ0, gap⟩ := exists_gap (M := M x₀) (u := u) (l := l x₀) fun w hw horth => by
    refine (hle w).trans_eq (by rw [hw, mul_one]) |>.lt_of_ne fun he => ?_
    obtain ⟨c, rfl⟩ := hsimple w (by rw [he, hw, mul_one])
    rw [dotProduct_smul, su, smul_eq_mul, mul_eq_zero] at horth
    rw [horth.resolve_right su0, zero_smul] at hw
    simp [sqNorm] at hw
  have eig₀ := heig.self_of_nhds
  have lcont : ContinuousAt l x₀ := by
    have e : ∀ᶠ x in 𝓝 x₀, l x = quadForm (M x) u / sqNorm u := by
      filter_upwards [heig] with x hx
      rw [quadForm_of_mulVec_eq hx, mul_div_cancel_right₀ _ (sqNorm_pos hu).ne']
    refine ContinuousAt.congr ?_ (e.mono fun x hx => hx.symm)
    refine ContinuousAt.div_const ?_ _
    unfold quadForm
    refine Complex.continuous_re.continuousAt.comp ?_
    simp only [dotProduct, mulVec]
    exact tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun j _ => (hc i j).mul tendsto_const_nhds)
  have Δ : Tendsto (fun x => ∑ i, ∑ j, ‖M x i j - M x₀ i j‖ + (l x₀ - l x)) (𝓝 x₀) (𝓝 0) := by
    have h1 : Tendsto (fun x => ∑ i, ∑ j, ‖M x i j - M x₀ i j‖) (𝓝 x₀)
        (𝓝 (∑ _i : m, ∑ _j : m, (0 : ℝ))) :=
      tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
        tendsto_iff_norm_sub_tendsto_zero.1 (hc i j)
    have h2 : Tendsto (fun x => l x₀ - l x) (𝓝 x₀) (𝓝 (l x₀ - l x₀)) :=
      tendsto_const_nhds.sub lcont
    simpa only [sum_const_zero, sub_self, add_zero] using h1.add h2
  filter_upwards [heig, Δ.eventually_lt_const γ0] with x hx hsmall v
  set c : ℂ := (star u ⬝ᵥ v) / (sqNorm u : ℂ) with hcdef
  set w := v - c • u with hw
  have orth : star u ⬝ᵥ w = 0 := by
    rw [hw, dotProduct_sub, dotProduct_smul, su, smul_eq_mul, hcdef, div_mul_cancel₀ _ su0,
      sub_self]
  have orth' : star w ⬝ᵥ u = 0 := by
    rw [star_dotProduct, orth, star_zero]
  have hv : v = c • u + w := by rw [hw, add_sub_cancel]
  obtain ⟨Q, N⟩ := quadForm_smul_add_of_orthogonal (hM x) hx orth c
  rw [← hv] at Q N
  have diff : quadForm (M x) w - quadForm (M x₀) w
      ≤ (∑ i, ∑ j, ‖M x i j - M x₀ i j‖) * sqNorm w := by
    have e : quadForm (M x) w - quadForm (M x₀) w = quadForm (M x - M x₀) w := by
      rw [quadForm, quadForm, quadForm, sub_mulVec, dotProduct_sub, Complex.sub_re]
    rw [e]
    exact (le_abs_self _).trans (abs_quadForm_le_sum _ _)
  have main : quadForm (M x) w ≤ l x * sqNorm w := by
    have g := gap w orth
    have : 0 ≤ (γ - (∑ i, ∑ j, ‖M x i j - M x₀ i j‖ + (l x₀ - l x))) * sqNorm w :=
      mul_nonneg (by linarith) (sqNorm_nonneg _)
    nlinarith
  rw [Q, N]
  linear_combination main

end PhysicsMath.Mathematics
