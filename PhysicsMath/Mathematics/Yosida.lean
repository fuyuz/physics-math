module

public import PhysicsMath.Mathematics.Stone

/-!
# Every self-adjoint operator generates a unitary group

For a self-adjoint `T` the resolvents `R(a) = (T - ia)⁻¹`, `a ≠ 0`, are bounded. The Yosida
approximations `Aₙ = n² (R(n) + R(-n))/2` are bounded self-adjoint operators that commute with each
other and converge to `T` on its domain, and `e^{-itAₙ}` converges strongly to the group generated
by `T`. Pure mathematics; no physical assumption is used.

## Main results
- `exists_unitaryGroup_generator_eq`: the converse of Stone's theorem

## References
- K. Yosida, *Functional Analysis*, Ch. IX
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* I, Theorem VIII.7
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate Topology
open MeasureTheory Filter Set

namespace PhysicsMath.Mathematics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {T : H →ₗ.[ℂ] H}

/-- A self-adjoint operator is symmetric. -/
theorem isFormalAdjoint_of_isSelfAdjoint (hT : IsSelfAdjoint T) : T.IsFormalAdjoint T := by
  have h := LinearPMap.adjoint_isFormalAdjoint hT.dense_domain
  rwa [LinearPMap.isSelfAdjoint_def.mp hT] at h

/-- `‖(T - ia) x‖² = ‖T x‖² + a² ‖x‖²` for a symmetric `T`. -/
theorem norm_sq_sub_smul (hT : IsSelfAdjoint T) (a : ℝ) (x : T.domain) :
    ‖T x - (Complex.I * a) • (x : H)‖ ^ 2 = ‖T x‖ ^ 2 + a ^ 2 * ‖(x : H)‖ ^ 2 := by
  have hreal : (⟪T x, (x : H)⟫_ℂ).im = 0 := by
    refine Complex.conj_eq_iff_im.mp ?_
    rw [inner_conj_symm]
    exact (isFormalAdjoint_of_isSelfAdjoint hT x x).symm
  have h : RCLike.re ⟪T x, (Complex.I * a) • (x : H)⟫_ℂ = 0 := by
    rw [inner_smul_right, RCLike.re_to_complex, Complex.mul_re, hreal]
    simp
  rw [@norm_sub_sq ℂ, h, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- **`T - ia` is surjective** for a self-adjoint `T` and a real `a ≠ 0`. -/
theorem surjective_sub_smul (hT : IsSelfAdjoint T) {a : ℝ} (ha : a ≠ 0) (y : H) :
    ∃ x : T.domain, T x - (Complex.I * a) • (x : H) = y := by
  set S : Submodule ℂ H := LinearMap.range (T.toFun - (Complex.I * a) • T.domain.subtype) with hS
  have hmem : ∀ z, z ∈ S ↔ ∃ x : T.domain, T x - (Complex.I * a) • (x : H) = z :=
    fun z => Iff.rfl
  have hclosed : IsClosed (S : Set H) := by
    refine IsSeqClosed.isClosed fun u z hu hz => ?_
    choose x hx using fun n => (hmem (u n)).mp (hu n)
    have hcauchy : CauchySeq fun n => (x n : H) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (|a| * ε)
        (mul_pos (abs_pos.mpr ha) hε)
      refine ⟨N, fun m hm n hn => ?_⟩
      have h1 : T (x m - x n) - (Complex.I * a) • ((x m - x n : T.domain) : H) = u m - u n := by
        rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub, ← hx m, ← hx n]
        abel
      have h2 := norm_sq_sub_smul hT a (x m - x n)
      rw [h1] at h2
      have h3 : (|a| * ‖(x m : H) - x n‖) ^ 2 ≤ ‖u m - u n‖ ^ 2 := by
        rw [h2, mul_pow, sq_abs, Submodule.coe_sub]
        exact le_add_of_nonneg_left (sq_nonneg _)
      have h4 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h3
      have h5 := hN m hm n hn
      rw [dist_eq_norm] at h5 ⊢
      exact lt_of_mul_lt_mul_left (h4.trans_lt h5) (abs_nonneg a)
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hTx : Tendsto (fun n => T (x n)) atTop (𝓝 (z + (Complex.I * a) • x₀)) := by
      refine (hz.add (hx₀.const_smul (Complex.I * a))).congr fun n => ?_
      rw [← hx n, sub_add_cancel]
    have hgraph : (x₀, z + (Complex.I * a) • x₀) ∈ T.graph :=
      hT.isClosed.mem_of_tendsto (hx₀.prodMk_nhds hTx)
        (Eventually.of_forall fun n => T.mem_graph (x n))
    obtain ⟨x', hx', hTx'⟩ := T.mem_graph_iff.mp hgraph
    refine (hmem z).mpr ⟨x', ?_⟩
    change (x' : H) = x₀ at hx'
    change T x' = z + (Complex.I * a) • x₀ at hTx'
    rw [hTx', hx', add_sub_cancel_right]
  have horth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    have h : ∀ x : T.domain, ⟪-((Complex.I * a) • v), (x : H)⟫_ℂ = ⟪v, T x⟫_ℂ := by
      intro x
      have h0 := Submodule.inner_left_of_mem_orthogonal ((hmem _).mpr ⟨x, rfl⟩) hv
      rw [inner_sub_right, inner_smul_right, sub_eq_zero] at h0
      rw [h0, inner_neg_left, inner_smul_left, map_mul, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hv' : v ∈ T.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists v ⟨_, h⟩
    have hTv : T.adjoint ⟨v, hv'⟩ = -((Complex.I * a) • v) :=
      LinearPMap.adjoint_apply_eq hT.dense_domain _ h
    have hA : T.adjoint = T := LinearPMap.isSelfAdjoint_def.mp hT
    have hv'' : v ∈ T.domain := hA ▸ hv'
    have hTv' : T ⟨v, hv''⟩ = -((Complex.I * a) • v) := by
      rw [← hTv]
      have h6 : T.adjoint ⟨v, hv'⟩ = T ⟨v, hv''⟩ := (le_of_eq hA).2 rfl
      exact h6.symm
    have h2 := norm_sq_sub_smul hT a ⟨v, hv''⟩
    have h3 := norm_sq_sub_smul hT (-a) ⟨v, hv''⟩
    have h4 : T ⟨v, hv''⟩ - (Complex.I * ((-a : ℝ) : ℂ)) • v = 0 := by
      rw [hTv', Complex.ofReal_neg, mul_neg, neg_smul, sub_neg_eq_add, neg_add_cancel]
    change ‖T ⟨v, hv''⟩ - (Complex.I * ((-a : ℝ) : ℂ)) • v‖ ^ 2 = _ at h3
    rw [h4, norm_zero, neg_sq] at h3
    have h5 : a ^ 2 * ‖v‖ ^ 2 = 0 := by
      have := sq_nonneg ‖T ⟨v, hv''⟩‖
      have := mul_nonneg (sq_nonneg a) (sq_nonneg ‖v‖)
      change (0 : ℝ) ^ 2 = ‖T ⟨v, hv''⟩‖ ^ 2 + a ^ 2 * ‖v‖ ^ 2 at h3
      linarith
    simpa [ha] using h5
  have : CompleteSpace S := hclosed.completeSpace_coe
  have htop : S = ⊤ := Submodule.orthogonal_eq_bot_iff.mp horth
  exact (hmem y).mp (htop ▸ Submodule.mem_top)

/-- The preimage of `y` under `T - ia` is unique. -/
theorem sub_smul_injective (hT : IsSelfAdjoint T) {a : ℝ} (ha : a ≠ 0) {x x' : T.domain}
    (h : T x - (Complex.I * a) • (x : H) = T x' - (Complex.I * a) • (x' : H)) : x = x' := by
  have h2 := norm_sq_sub_smul hT a (x - x')
  have h0 : T (x - x') - (Complex.I * a) • ((x - x' : T.domain) : H) = 0 := by
    rw [LinearPMap.map_sub, Submodule.coe_sub, smul_sub, sub_sub_sub_comm, h, sub_self]
  rw [h0, norm_zero] at h2
  have h3 : a ^ 2 * ‖((x - x' : T.domain) : H)‖ ^ 2 = 0 := by
    have := sq_nonneg ‖T (x - x')‖
    have := mul_nonneg (sq_nonneg a) (sq_nonneg ‖((x - x' : T.domain) : H)‖)
    nlinarith
  have h4 : ((x - x' : T.domain) : H) = 0 := by simpa [ha] using h3
  rw [Submodule.coe_sub, sub_eq_zero] at h4
  exact Subtype.ext h4

/-- The preimage of `y` under `T - ia`. -/
noncomputable def resolventPreimage (hT : IsSelfAdjoint T) {a : ℝ} (ha : a ≠ 0) (y : H) :
    T.domain :=
  (surjective_sub_smul hT ha y).choose

/-- The defining equation of the preimage. -/
theorem resolventPreimage_spec (hT : IsSelfAdjoint T) {a : ℝ} (ha : a ≠ 0) (y : H) :
    T (resolventPreimage hT ha y) - (Complex.I * a) • (resolventPreimage hT ha y : H) = y :=
  (surjective_sub_smul hT ha y).choose_spec

/-- The preimage of `(T - ia) x` is `x`. -/
theorem resolventPreimage_eq (hT : IsSelfAdjoint T) {a : ℝ} (ha : a ≠ 0) {x : T.domain} {y : H}
    (h : T x - (Complex.I * a) • (x : H) = y) : resolventPreimage hT ha y = x :=
  sub_smul_injective hT ha ((resolventPreimage_spec hT ha y).trans h.symm)

/-- The resolvent `(T - ia)⁻¹` of a self-adjoint operator, a bounded operator. -/
noncomputable def resolventCLM (hT : IsSelfAdjoint T) {a : ℝ} (ha : a ≠ 0) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun y => (resolventPreimage hT ha y : H)
      map_add' := fun y z => by
        rw [← Submodule.coe_add]
        congr 1
        refine resolventPreimage_eq hT ha ?_
        conv_rhs => rw [← resolventPreimage_spec hT ha y, ← resolventPreimage_spec hT ha z]
        rw [LinearPMap.map_add, Submodule.coe_add, smul_add]
        abel
      map_smul' := fun c y => by
        rw [RingHom.id_apply, ← Submodule.coe_smul]
        congr 1
        refine resolventPreimage_eq hT ha ?_
        conv_rhs => rw [← resolventPreimage_spec hT ha y]
        rw [LinearPMap.map_smul, Submodule.coe_smul, smul_sub, smul_comm c] }
    |a|⁻¹ fun y => by
      have h := norm_sq_sub_smul hT a (resolventPreimage hT ha y)
      rw [resolventPreimage_spec] at h
      have h3 : (|a| * ‖(resolventPreimage hT ha y : H)‖) ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [h, mul_pow, sq_abs]
        exact le_add_of_nonneg_left (sq_nonneg _)
      have h4 := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h3
      change ‖(resolventPreimage hT ha y : H)‖ ≤ |a|⁻¹ * ‖y‖
      rwa [le_inv_mul_iff₀ (abs_pos.mpr ha)]

/-- `‖(T - ia)⁻¹‖ ≤ 1/|a|`. -/
theorem norm_resolventCLM_apply_le (hT : IsSelfAdjoint T) {a : ℝ} (ha : a ≠ 0) (y : H) :
    ‖resolventCLM hT ha y‖ ≤ |a|⁻¹ * ‖y‖ := by
  refine (resolventCLM hT ha).le_of_opNorm_le ?_ y
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The adjoint of `(T - ia)⁻¹` is `(T + ia)⁻¹`. -/
theorem inner_resolventCLM (hT : IsSelfAdjoint T) {a : ℝ} (ha : a ≠ 0) (u v : H) :
    ⟪resolventCLM hT ha u, v⟫_ℂ = ⟪u, resolventCLM hT (neg_ne_zero.mpr ha) v⟫_ℂ := by
  set x := resolventPreimage hT ha u with hx
  set y := resolventPreimage hT (neg_ne_zero.mpr ha) v with hy
  change ⟪(x : H), v⟫_ℂ = ⟪u, (y : H)⟫_ℂ
  conv_lhs => rw [← resolventPreimage_spec hT (neg_ne_zero.mpr ha) v, ← hy]
  conv_rhs => rw [← resolventPreimage_spec hT ha u, ← hx]
  rw [inner_sub_right, inner_sub_left, inner_smul_left, inner_smul_right,
    isFormalAdjoint_of_isSelfAdjoint hT x y, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_neg]
  ring

/-- **The resolvent identity**. -/
theorem resolventCLM_sub (hT : IsSelfAdjoint T) {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) (u : H) :
    resolventCLM hT hc u - resolventCLM hT ha u
      = (Complex.I * (c - a)) • resolventCLM hT ha (resolventCLM hT hc u) := by
  set x := resolventPreimage hT hc u with hx
  have h : resolventPreimage hT ha (u + (Complex.I * (c - a)) • (x : H)) = x := by
    refine resolventPreimage_eq hT ha ?_
    conv_rhs => rw [← resolventPreimage_spec hT hc u, ← hx]
    rw [mul_sub, sub_smul]
    abel
  have h2 : resolventCLM hT ha (u + (Complex.I * (c - a)) • (x : H)) = (x : H) :=
    congrArg Subtype.val h
  rw [map_add, map_smul] at h2
  change (x : H) - _ = (Complex.I * (c - a)) • resolventCLM hT ha (x : H)
  rw [sub_eq_iff_eq_add']
  exact h2.symm

/-- The resolvents commute with each other. -/
theorem commute_resolventCLM (hT : IsSelfAdjoint T) {a c : ℝ} (ha : a ≠ 0) (hc : c ≠ 0) :
    Commute (resolventCLM hT ha) (resolventCLM hT hc) := by
  rcases eq_or_ne a c with rfl | hac
  · exact Commute.refl _
  refine ContinuousLinearMap.ext fun u => ?_
  have h1 := resolventCLM_sub hT ha hc u
  have h2 := resolventCLM_sub hT hc ha u
  have h3 : (Complex.I * (c - a)) • (resolventCLM hT ha (resolventCLM hT hc u)
      - resolventCLM hT hc (resolventCLM hT ha u)) = 0 := by
    have : Complex.I * ((a : ℂ) - c) = -(Complex.I * ((c : ℂ) - a)) := by ring
    rw [this, neg_smul] at h2
    rw [smul_sub, ← h1, ← neg_neg ((Complex.I * (c - a)) • resolventCLM hT hc _), ← h2]
    abel
  have hne : Complex.I * ((c : ℂ) - a) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hac.symm))
  exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left hne)

/-- `n + 1 ≠ 0`. -/
theorem succ_ne_zero_real (n : ℕ) : ((n : ℝ) + 1) ≠ 0 := by positivity

/-- `-(n + 1) ≠ 0`. -/
theorem neg_succ_ne_zero_real (n : ℕ) : -((n : ℝ) + 1) ≠ 0 := neg_ne_zero.mpr (succ_ne_zero_real n)

/-- The Yosida approximation `Aₙ = m² (R(m) + R(-m))/2` with `m = n + 1`. -/
noncomputable def yosida (hT : IsSelfAdjoint T) (n : ℕ) : H →L[ℂ] H :=
  ((((n : ℝ) + 1) ^ 2 / 2 : ℝ) : ℂ)
    • (resolventCLM hT (succ_ne_zero_real n) + resolventCLM hT (neg_succ_ne_zero_real n))

/-- The Yosida approximations are self-adjoint. -/
theorem isSelfAdjoint_yosida (hT : IsSelfAdjoint T) (n : ℕ) : IsSelfAdjoint (yosida hT n) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro u v
  change ⟪yosida hT n u, v⟫_ℂ = ⟪u, yosida hT n v⟫_ℂ
  have h1 := inner_resolventCLM hT (succ_ne_zero_real n) u v
  have h2 : ⟪resolventCLM hT (neg_succ_ne_zero_real n) u, v⟫_ℂ
      = ⟪u, resolventCLM hT (succ_ne_zero_real n) v⟫_ℂ := by
    have := inner_resolventCLM hT (succ_ne_zero_real n) v u
    rw [← inner_conj_symm, ← this, inner_conj_symm]
  simp only [yosida, smul_apply, add_apply, inner_smul_left, inner_smul_right, inner_add_left,
    inner_add_right, h1, h2, Complex.conj_ofReal]
  ring

/-- The Yosida approximations commute with each other. -/
theorem commute_yosida (hT : IsSelfAdjoint T) (n m : ℕ) : Commute (yosida hT n) (yosida hT m) := by
  refine Commute.smul_left (Commute.smul_right ?_ _) _
  exact ((commute_resolventCLM hT _ _).add_right (commute_resolventCLM hT _ _)).add_left
    ((commute_resolventCLM hT _ _).add_right (commute_resolventCLM hT _ _))

/-- `-ia (T - ia)⁻¹ → 1` strongly as `|a| → ∞`. -/
theorem tendsto_smul_resolventCLM (hT : IsSelfAdjoint T) {a : ℕ → ℝ} (ha : ∀ n, a n ≠ 0)
    (habs : ∀ n, |a n| = n + 1) (y : H) :
    Tendsto (fun n => (-(Complex.I * a n)) • resolventCLM hT (ha n) y) atTop (𝓝 y) := by
  have hbound : ∀ n (z : H), ‖(-(Complex.I * a n)) • resolventCLM hT (ha n) z‖ ≤ ‖z‖ := by
    intro n z
    rw [norm_smul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (norm_resolventCLM_apply_le hT (ha n) z)
      (abs_nonneg _)).trans (le_of_eq ?_)
    rw [mul_inv_cancel_left₀ (abs_ne_zero.mpr (ha n))]
  have hdom : ∀ x : T.domain,
      Tendsto (fun n => (-(Complex.I * a n)) • resolventCLM hT (ha n) x) atTop (𝓝 (x : H)) := by
    intro x
    have heq : ∀ n, (-(Complex.I * a n)) • resolventCLM hT (ha n) x
        = (x : H) - resolventCLM hT (ha n) (T x) := by
      intro n
      have h : resolventCLM hT (ha n) (T x - (Complex.I * a n) • (x : H)) = x :=
        congrArg Subtype.val (resolventPreimage_eq hT (ha n) rfl)
      rw [map_sub, map_smul] at h
      rw [eq_sub_iff_add_eq, neg_smul, neg_add_eq_sub]
      exact h
    simp only [heq]
    have h0 : Tendsto (fun n => resolventCLM hT (ha n) (T x)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => norm_resolventCLM_apply_le hT (ha n) (T x)) ?_
      simp only [habs]
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖T x‖
      simpa only [one_div, zero_mul] using this
    simpa using tendsto_const_nhds.sub h0
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp (hT.dense_domain y) (ε / 3) (by linarith)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hdom ⟨x, hx⟩) (ε / 3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 : dist ((-(Complex.I * a n)) • resolventCLM hT (ha n) y)
      ((-(Complex.I * a n)) • resolventCLM hT (ha n) x) ≤ dist y x := by
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, ← map_sub]
    exact hbound n _
  have h2 := hN n hn
  rw [dist_comm] at hxy
  calc _ ≤ dist ((-(Complex.I * a n)) • resolventCLM hT (ha n) y)
          ((-(Complex.I * a n)) • resolventCLM hT (ha n) x)
        + dist ((-(Complex.I * a n)) • resolventCLM hT (ha n) x) x + dist x y :=
        dist_triangle4 _ _ _ _
    _ < ε := by
        rw [dist_comm y x] at h1
        rw [dist_comm x y] at hxy ⊢
        linarith [dist_comm x y]

/-- **The Yosida approximations converge** to `T` on its domain. -/
theorem tendsto_yosida (hT : IsSelfAdjoint T) (x : T.domain) :
    Tendsto (fun n => yosida hT n x) atTop (𝓝 (T x)) := by
  have h1 := tendsto_smul_resolventCLM hT (a := fun n => (n : ℝ) + 1) succ_ne_zero_real
    (fun n => abs_of_nonneg (by positivity)) (T x)
  have h2 := tendsto_smul_resolventCLM hT (a := fun n => -((n : ℝ) + 1)) neg_succ_ne_zero_real
    (fun n => by rw [abs_neg, abs_of_nonneg (by positivity)]) (T x)
  have h := (h1.add h2).const_smul (2⁻¹ : ℂ)
  have hlim : (2⁻¹ : ℂ) • (T x + T x) = T x := by
    rw [← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [hlim] at h
  refine h.congr fun n => ?_
  have key : ∀ (a : ℝ) (ha : a ≠ 0), resolventCLM hT ha (T x)
      = x + (Complex.I * a) • resolventCLM hT ha x := by
    intro a ha
    have h : resolventCLM hT ha (T x - (Complex.I * a) • (x : H)) = x :=
      congrArg Subtype.val (resolventPreimage_eq hT ha rfl)
    rw [map_sub, map_smul, sub_eq_iff_eq_add] at h
    exact h
  have hm : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast succ_ne_zero_real n
  simp only [yosida, smul_apply, add_apply]
  rw [key _ (succ_ne_zero_real n), key _ (neg_succ_ne_zero_real n)]
  push_cast
  match_scalars <;> ring_nf
  all_goals simp only [Complex.I_sq]
  all_goals ring

/-- The unitary group `e^{-itAₙ}`. -/
noncomputable def yosidaExp (hT : IsSelfAdjoint T) (n : ℕ) (t : ℝ) : H →L[ℂ] H :=
  NormedSpace.exp (t • ((-Complex.I) • yosida hT n))

/-- `e^{-itAₙ}` is unitary. -/
theorem yosidaExp_mem_unitary (hT : IsSelfAdjoint T) (n : ℕ) (t : ℝ) :
    yosidaExp hT n t ∈ unitary (H →L[ℂ] H) := by
  have : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  refine NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ?_
  rw [skewAdjoint.mem_iff, star_smul, star_smul, star_neg, star_trivial,
    (isSelfAdjoint_yosida hT n).star_eq, Complex.star_def, Complex.conj_I, neg_neg, neg_smul,
    smul_neg, neg_neg]

/-- `e^{-itAₙ}` preserves the norm. -/
theorem norm_yosidaExp_apply (hT : IsSelfAdjoint T) (n : ℕ) (t : ℝ) (y : H) :
    ‖yosidaExp hT n t y‖ = ‖y‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (yosidaExp_mem_unitary hT n t) y

/-- The group law of `e^{-itAₙ}`. -/
theorem yosidaExp_add (hT : IsSelfAdjoint T) (n : ℕ) (s t : ℝ) :
    yosidaExp hT n (s + t) = yosidaExp hT n s * yosidaExp hT n t := by
  have : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ (H →L[ℂ] H)
  rw [yosidaExp, yosidaExp, yosidaExp, add_smul]
  exact NormedSpace.exp_add_of_commute (((Commute.refl _).smul_left s).smul_right t)

/-- `d/dt e^{-itAₙ} y = e^{-itAₙ} (-iAₙ y)`. -/
theorem hasDerivAt_yosidaExp (hT : IsSelfAdjoint T) (n : ℕ) (t : ℝ) (y : H) :
    HasDerivAt (fun s => yosidaExp hT n s y)
      (yosidaExp hT n t ((-Complex.I) • yosida hT n y)) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) ((-Complex.I) • yosida hT n) t
  exact ((ContinuousLinearMap.apply ℂ H y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t h

/-- `‖e^{-itAₙ} y - e^{-itAₘ} y‖ ≤ |t| ‖Aₙ y - Aₘ y‖`. -/
theorem norm_yosidaExp_sub_le (hT : IsSelfAdjoint T) (n m : ℕ) (t : ℝ) (y : H) :
    ‖yosidaExp hT n t y - yosidaExp hT m t y‖ ≤ |t| * ‖yosida hT n y - yosida hT m y‖ := by
  have hcomm : ∀ (k l : ℕ) (s : ℝ), Commute (yosida hT k) (yosidaExp hT l s) := fun k l s =>
    (((commute_yosida hT k l).smul_right (-Complex.I)).smul_right s).exp_right
  set f : ℝ → H := fun s => yosidaExp hT n s (yosidaExp hT m (t - s) y) with hf
  have hd : ∀ s, HasDerivAt f (yosidaExp hT n s (yosidaExp hT m (t - s)
      ((-Complex.I) • (yosida hT n y - yosida hT m y)))) s := by
    intro s
    have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) ((-Complex.I) • yosida hT n) s)
    have h2 := (hasDerivAt_yosidaExp hT m (t - s) y).comp_const_sub t s
    have h3 := (((ContinuousLinearMap.restrictScalarsL ℂ H H ℝ ℝ).hasFDerivAt.comp_hasDerivAt
      s h1).clm_apply h2)
    refine h3.congr_deriv ?_
    change yosidaExp hT n s (((-Complex.I) • yosida hT n) (yosidaExp hT m (t - s) y))
        + yosidaExp hT n s (-(yosidaExp hT m (t - s) ((-Complex.I) • yosida hT m y))) = _
    have h4 := DFunLike.congr_fun (hcomm n m (t - s)).eq y
    change yosida hT n (yosidaExp hT m (t - s) y) = yosidaExp hT m (t - s) (yosida hT n y) at h4
    rw [← map_add, smul_apply, h4]
    simp only [sub_eq_add_neg, map_add, map_neg, map_smul, smul_add, smul_neg]
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
    (C := ‖yosida hT n y - yosida hT m y‖) (fun s _ => (hd s).hasDerivWithinAt)
    (fun s _ => le_of_eq (by
      rw [norm_yosidaExp_apply, norm_yosidaExp_apply, norm_smul, norm_neg, Complex.norm_I,
        one_mul])) (mem_univ 0) (mem_univ t)
  have h0 : ∀ k, yosidaExp hT k 0 = 1 := fun k => by
    rw [yosidaExp, zero_smul, NormedSpace.exp_zero]
  simp only [hf, sub_self, sub_zero, h0, one_apply_eq_self, Real.norm_eq_abs] at h
  rwa [mul_comm]

/-- `e^{-itAₙ} y` converges for every `y`. -/
theorem cauchySeq_yosidaExp (hT : IsSelfAdjoint T) (t : ℝ) (y : H) :
    CauchySeq fun n => yosidaExp hT n t y := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp (hT.dense_domain y) (ε / 3) (by linarith)
  have hpos : 0 < |t| + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (tendsto_yosida hT ⟨x, hx⟩).cauchySeq
    (ε / 3 / (|t| + 1)) (by positivity)
  refine ⟨N, fun n hn m hm => ?_⟩
  have h1 : ∀ k, dist (yosidaExp hT k t y) (yosidaExp hT k t x) = dist y x := fun k => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_yosidaExp_apply]
  have h2 : dist (yosidaExp hT n t x) (yosidaExp hT m t x) < ε / 3 := by
    rw [dist_eq_norm]
    have h3 := hN n hn m hm
    rw [dist_eq_norm] at h3
    refine (norm_yosidaExp_sub_le hT n m t x).trans_lt ?_
    calc |t| * ‖yosida hT n x - yosida hT m x‖
        ≤ (|t| + 1) * ‖yosida hT n x - yosida hT m x‖ := by
          gcongr
          linarith
      _ < (|t| + 1) * (ε / 3 / (|t| + 1)) := mul_lt_mul_of_pos_left h3 hpos
      _ = ε / 3 := by field_simp
  calc _ ≤ dist (yosidaExp hT n t y) (yosidaExp hT n t x)
          + dist (yosidaExp hT n t x) (yosidaExp hT m t x)
          + dist (yosidaExp hT m t x) (yosidaExp hT m t y) := dist_triangle4 _ _ _ _
    _ < ε := by
        rw [dist_comm (yosidaExp hT m t x), h1, h1]
        linarith

/-- The strong limit of `e^{-itAₙ}`. -/
noncomputable def yosidaLimit (hT : IsSelfAdjoint T) (t : ℝ) (y : H) : H :=
  limUnder atTop fun n => yosidaExp hT n t y

/-- `e^{-itAₙ} y` converges to `yosidaLimit`. -/
theorem tendsto_yosidaLimit (hT : IsSelfAdjoint T) (t : ℝ) (y : H) :
    Tendsto (fun n => yosidaExp hT n t y) atTop (𝓝 (yosidaLimit hT t y)) :=
  (cauchySeq_yosidaExp hT t y).tendsto_limUnder

/-- The group law in the limit. -/
theorem yosidaLimit_add (hT : IsSelfAdjoint T) (s t : ℝ) (y : H) :
    yosidaLimit hT (s + t) y = yosidaLimit hT s (yosidaLimit hT t y) := by
  refine tendsto_nhds_unique (tendsto_yosidaLimit hT (s + t) y) ?_
  have h1 := tendsto_yosidaLimit hT s (yosidaLimit hT t y)
  have h2 : Tendsto (fun n => yosidaExp hT n s (yosidaExp hT n t y)
      - yosidaExp hT n s (yosidaLimit hT t y)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have := tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_yosidaLimit hT t y)
    refine this.congr fun n => ?_
    rw [← map_sub, norm_yosidaExp_apply]
  have h := h2.add h1
  rw [zero_add] at h
  refine h.congr fun n => ?_
  rw [sub_add_cancel, yosidaExp_add, mul_apply_eq_comp]

/-- `yosidaLimit` at time zero. -/
theorem yosidaLimit_zero (hT : IsSelfAdjoint T) (y : H) : yosidaLimit hT 0 y = y := by
  refine tendsto_nhds_unique (tendsto_yosidaLimit hT 0 y) (tendsto_const_nhds.congr fun n => ?_)
  rw [yosidaExp, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]

/-- The limit of the unitary groups `e^{-itAₙ}` as a unitary operator. -/
noncomputable def yosidaUnitary (hT : IsSelfAdjoint T) (t : ℝ) : H ≃ₗᵢ[ℂ] H where
  toFun := yosidaLimit hT t
  map_add' x y := by
    refine tendsto_nhds_unique (tendsto_yosidaLimit hT t (x + y)) ?_
    simpa only [map_add] using (tendsto_yosidaLimit hT t x).add (tendsto_yosidaLimit hT t y)
  map_smul' c x := by
    refine tendsto_nhds_unique (tendsto_yosidaLimit hT t (c • x)) ?_
    simpa only [map_smul, RingHom.id_apply] using (tendsto_yosidaLimit hT t x).const_smul c
  invFun := yosidaLimit hT (-t)
  left_inv x := by
    rw [← yosidaLimit_add, neg_add_cancel, yosidaLimit_zero]
  right_inv x := by
    rw [← yosidaLimit_add, add_neg_cancel, yosidaLimit_zero]
  norm_map' x := by
    change ‖yosidaLimit hT t x‖ = ‖x‖
    refine tendsto_nhds_unique (tendsto_yosidaLimit hT t x).norm
      (tendsto_const_nhds.congr fun n => ?_)
    rw [norm_yosidaExp_apply]

/-- On the domain of `T` the limit is Lipschitz in the time. -/
theorem norm_yosidaLimit_sub_le (hT : IsSelfAdjoint T) (x : T.domain) (s t : ℝ) :
    ‖yosidaLimit hT t x - yosidaLimit hT s x‖ ≤ ‖T x‖ * ‖t - s‖ := by
  refine le_of_tendsto_of_tendsto'
    ((tendsto_yosidaLimit hT t x).sub (tendsto_yosidaLimit hT s x)).norm
    ((tendsto_yosida hT x).norm.mul_const _) fun n => ?_
  exact convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => yosidaExp hT n s x)
    (fun r _ => (hasDerivAt_yosidaExp hT n r x).hasDerivWithinAt)
    (fun r _ => le_of_eq (by
      rw [norm_yosidaExp_apply, norm_smul, norm_neg, Complex.norm_I, one_mul]))
    (mem_univ s) (mem_univ t)

/-- Strong continuity of the limit. -/
theorem continuous_yosidaLimit (hT : IsSelfAdjoint T) (y : H) :
    Continuous fun t => yosidaLimit hT t y := by
  refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
  obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.mp hu
  obtain ⟨x, hx, hxy⟩ := Metric.mem_closure_iff.mp (hT.dense_domain y) ε hε
  refine ⟨fun t => yosidaLimit hT t x, ?_, fun t => hεu ?_⟩
  · refine (LipschitzWith.of_dist_le_mul (K := ‖T ⟨x, hx⟩‖₊) fun s t => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_yosidaLimit_sub_le hT ⟨x, hx⟩ t s
  · change dist (yosidaUnitary hT t y) (yosidaUnitary hT t x) < ε
    rwa [(yosidaUnitary hT t).dist_map]

/-- The unitary group of a self-adjoint operator. -/
noncomputable def unitaryGroupOfSelfAdjoint (hT : IsSelfAdjoint T) : UnitaryGroup H where
  U := yosidaUnitary hT
  add_apply := yosidaLimit_add hT
  continuous_apply := continuous_yosidaLimit hT

/-- For `x` in the domain of `T`, the derivative of the group at zero is `-i T x`. -/
theorem hasDerivAt_yosidaLimit_zero (hT : IsSelfAdjoint T) (x : T.domain) :
    HasDerivAt (fun t => yosidaLimit hT t x) ((-Complex.I) • T x) 0 := by
  set v := (-Complex.I) • T x with hv
  have hc : Continuous fun s => yosidaLimit hT s v := continuous_yosidaLimit hT v
  have hint : ∀ t, yosidaLimit hT t x = (x : H) + ∫ s in (0 : ℝ)..t, yosidaLimit hT s v := by
    intro t
    have hn : ∀ n, yosidaExp hT n t x - x
        = ∫ s in (0 : ℝ)..t, yosidaExp hT n s ((-Complex.I) • yosida hT n x) := by
      intro n
      have hcont : Continuous fun s => yosidaExp hT n s ((-Complex.I) • yosida hT n x) :=
        continuous_iff_continuousAt.mpr fun s =>
          (hasDerivAt_yosidaExp hT n s _).continuousAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hasDerivAt_yosidaExp hT n s x) (hcont.intervalIntegrable _ _)]
      rw [yosidaExp, yosidaExp, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
    have hv' : Tendsto (fun n => (-Complex.I) • yosida hT n x) atTop (𝓝 v) :=
      (tendsto_yosida hT x).const_smul _
    have hlim : ∀ s, Tendsto (fun n => yosidaExp hT n s ((-Complex.I) • yosida hT n x)) atTop
        (𝓝 (yosidaLimit hT s v)) := by
      intro s
      have h1 : Tendsto (fun n => yosidaExp hT n s ((-Complex.I) • yosida hT n x)
          - yosidaExp hT n s v) atTop (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
        refine (tendsto_iff_norm_sub_tendsto_zero.mp hv').congr fun n => ?_
        rw [← map_sub, norm_yosidaExp_apply]
      have h := h1.add (tendsto_yosidaLimit hT s v)
      rw [zero_add] at h
      exact h.congr fun n => sub_add_cancel _ _
    obtain ⟨C, hC⟩ := hv'.norm.bddAbove_range
    have h1 : Tendsto (fun n => ∫ s in (0 : ℝ)..t,
        yosidaExp hT n s ((-Complex.I) • yosida hT n x)) atTop
        (𝓝 (∫ s in (0 : ℝ)..t, yosidaLimit hT s v)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
        (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
        intervalIntegrable_const (Eventually.of_forall fun s _ => hlim s)
      · exact (continuous_iff_continuousAt.mpr fun s =>
          (hasDerivAt_yosidaExp hT n s _).continuousAt).aestronglyMeasurable
      · refine Eventually.of_forall fun s _ => ?_
        rw [norm_yosidaExp_apply]
        exact hC ⟨n, rfl⟩
    have h2 := (tendsto_yosidaLimit hT t x).sub (tendsto_const_nhds (x := (x : H)))
    have := tendsto_nhds_unique (h2.congr hn) h1
    rw [← this, add_sub_cancel]
  have h := ((hc.integral_hasStrictDerivAt 0 0).hasDerivAt).const_add (x : H)
  rw [funext hint]
  rwa [yosidaLimit_zero] at h

/-- **The converse of Stone's theorem**: every self-adjoint operator generates a strongly continuous
unitary group. -/
theorem generator_unitaryGroupOfSelfAdjoint (hT : IsSelfAdjoint T) :
    (unitaryGroupOfSelfAdjoint hT).generator = T := by
  set G := unitaryGroupOfSelfAdjoint hT with hG
  have hle : T ≤ G.generator := by
    have hmem : ∀ x : T.domain, ∃ h : (x : H) ∈ G.generator.domain,
        G.generator ⟨x, h⟩ = T x := by
      intro x
      obtain ⟨h, hK⟩ := G.mem_domain_of_hasDerivAt (hasDerivAt_yosidaLimit_zero hT x)
      refine ⟨h, ?_⟩
      rw [hK, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    refine ⟨fun x hx => (hmem ⟨x, hx⟩).1, fun x y hxy => ?_⟩
    obtain ⟨h, hK⟩ := hmem x
    rw [← hK]
    congr 1
    exact Subtype.ext hxy
  have hge : G.generator ≤ T := by
    have h := LinearPMap.IsFormalAdjoint.le_adjoint (T := T) (S := G.generator) hT.dense_domain
      (fun x y => by
        have h1 : G.generator ⟨x, hle.1 x.2⟩ = T x := (hle.2 rfl).symm
        rw [← h1]
        exact G.isFormalAdjoint_generator ⟨x, hle.1 x.2⟩ y)
    rwa [LinearPMap.isSelfAdjoint_def.mp hT] at h
  exact le_antisymm hge hle

/-- Every self-adjoint operator is the generator of a strongly continuous unitary group. -/
theorem exists_unitaryGroup_generator_eq (hT : IsSelfAdjoint T) :
    ∃ G : UnitaryGroup H, G.generator = T :=
  ⟨_, generator_unitaryGroupOfSelfAdjoint hT⟩

end PhysicsMath.Mathematics
