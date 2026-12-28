module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.ChernIntegral

/-!
# Curvature of conjugated families of projections, and twisted strips

The curvature `tr (P [∂₁P, ∂₂P])` under `P ↦ g P g⁻¹`. A strip `0 ≤ y ≤ T` whose edges are
identified by a unitary `U(x)` becomes an ordinary torus after the twist is undone continuously
inside a space of twice the dimension.

## Main results
- `ProjectionFrame.curvature_gauge`: the curvature of `g P g⁻¹`
- `Twist.isometry`: the homotopy
- `Twist.IsTwisted.isPeriodicIdempotent_torus`: the twisted strip is a torus
-/

@[expose] public section

open Matrix MeasureTheory Set Filter Complex
open scoped Real Topology ContDiff

namespace PhysicsMath.Mathematics

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The one-form `tr (g⁻¹ ∂_e g P)` by which the connection changes under `P ↦ g P g⁻¹`. -/
noncomputable def gaugeForm (P : ℝ × ℝ → Matrix n n ℂ) (g : ℝ × ℝ → Matrix m n ℂ)
    (h : ℝ × ℝ → Matrix n m ℂ) (e k : ℝ × ℝ) : ℂ :=
  (h k * matrixDeriv e g k * P k).trace

theorem contDiffAt_gaugeForm {P : ℝ × ℝ → Matrix n n ℂ} {g : ℝ × ℝ → Matrix m n ℂ}
    {h : ℝ × ℝ → Matrix n m ℂ} {e k : ℝ × ℝ} (hP : SmoothMatrixAt 2 P k)
    (hg : SmoothMatrixAt 2 g k) (hh : SmoothMatrixAt 2 h k) :
    ContDiffAt ℝ 1 (gaugeForm P g h e) k :=
  (((hh.of_le one_le_two).mul (SmoothMatrixAt.matrixDeriv (N := 1)
    (by rwa [one_add_one_eq_two]))).mul (hP.of_le one_le_two)).trace

/-- **The curvature of `g P h`**, where `h g = 1`: it differs from the curvature of `P` by the curl
of `tr (h ∂g P)`. -/
theorem ProjectionFrame.curvature_gauge [DecidableEq n] {P : ℝ × ℝ → Matrix n n ℂ}
    {S : Set (ℝ × ℝ)} {r : ℕ} (F : ProjectionFrame P S r) {g : ℝ × ℝ → Matrix m n ℂ}
    {h : ℝ × ℝ → Matrix n m ℂ} (hg : ∀ k, SmoothMatrixAt 2 g k)
    (hh : ∀ k, SmoothMatrixAt 2 h k) (hhg : ∀ k, h k * g k = 1)
    (hP : ∀ k, SmoothMatrixAt 2 P k) {k : ℝ × ℝ} (hk : k ∈ S) :
    projectionCurvature (fun k => g k * P k * h k) k = projectionCurvature P k
      + (fderiv ℝ (gaugeForm P g h (0, 1)) k (1, 0)
        - fderiv ℝ (gaugeForm P g h (1, 0)) k (0, 1)) := by
  let G : ProjectionFrame (fun k => g k * P k * h k) S r :=
    { V := fun k => g k * F.V k
      W := fun k => F.W k * h k
      isOpen := F.isOpen
      smooth_V := fun k hk => (hg k).mul (F.smooth_V k hk)
      smooth_W := fun k hk => (F.smooth_W k hk).mul (hh k)
      left_inv := fun k hk => by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h k), hhg, Matrix.one_mul, F.left_inv k hk]
      proj := fun k hk => by
        rw [← F.proj k hk]
        simp only [Matrix.mul_assoc] }
  have hA : ∀ e, ∀ x ∈ S, G.connection e x = F.connection e x + gaugeForm P g h e x := by
    intro e x hx
    have hd : matrixDeriv e G.V x
        = matrixDeriv e g x * F.V x + g x * matrixDeriv e F.V x :=
      matrixDeriv_mul ((hg x).differentiableAt two_ne_zero)
        ((F.smooth_V x hx).differentiableAt two_ne_zero)
    have h1 : F.W x * h x * (g x * matrixDeriv e F.V x) = F.W x * matrixDeriv e F.V x := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h x), hhg, Matrix.one_mul]
    have h2 : (F.W x * h x * (matrixDeriv e g x * F.V x)).trace = gaugeForm P g h e x := by
      rw [gaugeForm, ← F.proj x hx, Matrix.mul_assoc (F.W x), ← Matrix.mul_assoc (h x),
        Matrix.trace_mul_comm, Matrix.mul_assoc (h x * matrixDeriv e g x)]
    change (F.W x * h x * matrixDeriv e G.V x).trace = _
    rw [hd, Matrix.mul_add, Matrix.trace_add, h1, h2, add_comm]
    rfl
  have hD : ∀ e, fderiv ℝ (G.connection e) k
      = fderiv ℝ (F.connection e) k + fderiv ℝ (gaugeForm P g h e) k := by
    intro e
    have hev : G.connection e =ᶠ[𝓝 k] F.connection e + gaugeForm P g h e :=
      eventually_of_mem (F.isOpen.mem_nhds hk) (hA e)
    rw [hev.fderiv_eq, fderiv_add ((F.contDiffAt_connection hk).differentiableAt one_ne_zero)
      ((contDiffAt_gaugeForm (hP k) (hg k) (hh k)).differentiableAt one_ne_zero)]
  rw [G.curvature_eq hk, F.curvature_eq hk, hD, hD]
  simp only [_root_.add_apply]
  ring

theorem projectionCurvature_comp_add (P : ℝ × ℝ → Matrix n n ℂ) (τ k : ℝ × ℝ) :
    projectionCurvature (fun x => P (x + τ)) k = projectionCurvature P (k + τ) := by
  have h : ∀ e, matrixDeriv e (fun x => P (x + τ)) k = matrixDeriv e P (k + τ) := by
    intro e
    ext i j
    rw [matrixDeriv_apply, matrixDeriv_apply,
      fderiv_comp_add_right τ (𝕜 := ℝ) (f := fun x => P x i j) (x := k)]
  rw [projectionCurvature, projectionCurvature, h, h]

theorem projectionCurvature_congr {P Q : ℝ × ℝ → Matrix n n ℂ} {k : ℝ × ℝ} (h : P =ᶠ[𝓝 k] Q) :
    projectionCurvature P k = projectionCurvature Q k := by
  rw [projectionCurvature, projectionCurvature, matrixDeriv_congr h, matrixDeriv_congr h,
    h.eq_of_nhds]

namespace Twist

variable [DecidableEq n] (U : ℝ → Matrix n n ℂ) (T : ℝ)

/-- The angle of the homotopy: `π/2` for `y ≤ T/3` and `0` for `y ≥ 2T/3`. -/
noncomputable def angle (y : ℝ) : ℝ := π / 2 * (1 - Real.smoothTransition (3 * y / T - 1))

/-- The isometry `ℂⁿ → ℂ²ⁿ` that runs from the inclusion at `y ≤ T/3` to the inclusion after
`U†` at `y ≥ 2T/3`. -/
noncomputable def isometry (k : ℝ × ℝ) : Matrix (n ⊕ n) n ℂ :=
  fromRows
    (((Real.cos (angle T k.2) : ℂ) ^ 2) • (U k.1)ᴴ + ((Real.sin (angle T k.2) : ℂ) ^ 2) • 1)
    (((Real.cos (angle T k.2) : ℂ) * Real.sin (angle T k.2)) • (1 - U k.1))

variable {U T}

theorem conjTranspose_isometry_mul (hU : ∀ x, (U x)ᴴ * U x = 1) (k : ℝ × ℝ) :
    (isometry U T k)ᴴ * isometry U T k = 1 := by
  have h1 : U k.1 * (U k.1)ᴴ = 1 := mul_eq_one_comm.1 (hU k.1)
  have hcs : (Real.cos (angle T k.2) : ℂ) ^ 2 + (Real.sin (angle T k.2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (angle T k.2)
  set c : ℂ := ((Real.cos (angle T k.2) : ℝ) : ℂ) with hc
  set s : ℂ := ((Real.sin (angle T k.2) : ℝ) : ℂ) with hs
  have hcc : star c = c := conj_ofReal _
  have hss : star s = s := conj_ofReal _
  rw [isometry, conjTranspose_fromRows_eq_fromCols_conjTranspose, fromCols_mul_fromRows, ← hc,
    ← hs]
  simp only [conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
    conjTranspose_conjTranspose, star_pow, star_mul', hcc, hss, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, h1, hU]
  have key : (c ^ 2 + s ^ 2) ^ 2 = 1 := by rw [hcs, one_pow]
  conv_rhs => rw [← one_smul ℂ (1 : Matrix n n ℂ), ← key]
  module

omit [Fintype n] in
theorem isometry_of_le (hT : 0 < T) {k : ℝ × ℝ} (hk : k.2 ≤ T / 3) :
    isometry U T k = fromRows 1 0 := by
  have h : angle T k.2 = π / 2 := by
    rw [angle, Real.smoothTransition.zero_of_nonpos, sub_zero, mul_one]
    rw [sub_nonpos, div_le_one hT]
    linarith
  simp [isometry, h]

omit [Fintype n] in
theorem isometry_of_ge (hT : 0 < T) {k : ℝ × ℝ} (hk : 2 * T / 3 ≤ k.2) :
    isometry U T k = fromRows (U k.1)ᴴ 0 := by
  have h : angle T k.2 = 0 := by
    rw [angle, Real.smoothTransition.one_of_one_le, sub_self, mul_zero]
    rw [le_sub_iff_add_le, le_div_iff₀ hT]
    linarith
  simp [isometry, h]

omit [Fintype n] in
theorem smooth_isometry (hU : ∀ x, SmoothMatrixAt 2 U x) (k : ℝ × ℝ) :
    SmoothMatrixAt 2 (isometry U T) k := by
  have ha : ContDiffAt ℝ 2 (fun k : ℝ × ℝ => angle T k.2) k :=
    contDiffAt_const.mul (contDiffAt_const.sub (Real.smoothTransition.contDiffAt.comp k
      (((contDiffAt_const.mul contDiffAt_snd).div_const T).sub contDiffAt_const)))
  have hc : ContDiffAt ℝ 2 (fun k : ℝ × ℝ => (Real.cos (angle T k.2) : ℂ)) k :=
    ofRealCLM.contDiff.contDiffAt.comp k (Real.contDiff_cos.contDiffAt.comp k ha)
  have hs : ContDiffAt ℝ 2 (fun k : ℝ × ℝ => (Real.sin (angle T k.2) : ℂ)) k :=
    ofRealCLM.contDiff.contDiffAt.comp k (Real.contDiff_sin.contDiffAt.comp k ha)
  have hV : SmoothMatrixAt 2 (fun k : ℝ × ℝ => U k.1) k := fun i j =>
    (hU k.1 i j).comp k contDiffAt_fst
  intro i j
  rcases i with i | i
  · exact ((hc.pow 2).mul (hV.conjTranspose i j)).add ((hs.pow 2).mul contDiffAt_const)
  · exact (hc.mul hs).mul (contDiffAt_const.sub (hV i j))

/-- The one-form `tr (U† ∂ₓU P)` of the twist. -/
noncomputable def form (P : ℝ × ℝ → Matrix n n ℂ) (U : ℝ → Matrix n n ℂ) : ℝ × ℝ → ℂ :=
  gaugeForm P (fun k => U k.1) (fun k => (U k.1)ᴴ) (1, 0)

/-- The strip `0 ≤ y ≤ T` with its twisted boundary condition, turned into a torus. -/
noncomputable def torus (P : ℝ × ℝ → Matrix n n ℂ) (U : ℝ → Matrix n n ℂ) (T : ℝ)
    (k : ℝ × ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  isometry U T k * P k * (isometry U T k)ᴴ

/-- The data of a twisted translation symmetry. -/
structure IsTwisted (P : ℝ × ℝ → Matrix n n ℂ) (U : ℝ → Matrix n n ℂ) (T : ℝ) : Prop where
  /-- `P` is a smooth periodic family of projections. -/
  idempotent : IsPeriodicIdempotent P
  /-- The twist is `C²`. -/
  smooth : ∀ x, SmoothMatrixAt 2 U x
  /-- The twist is unitary. -/
  unitary : ∀ x, (U x)ᴴ * U x = 1
  /-- The twist has period `2π`. -/
  periodic : Function.Periodic U (2 * π)
  /-- A translation by `T` in the second variable is the conjugation by the twist. -/
  shift : ∀ x y, P (x, y + T) = U x * P (x, y) * (U x)ᴴ

variable {P : ℝ × ℝ → Matrix n n ℂ} {U : ℝ → Matrix n n ℂ} {T : ℝ}

omit [Fintype n] [DecidableEq n] in
theorem smooth_fst (hU : ∀ x, SmoothMatrixAt 2 U x) (k : ℝ × ℝ) :
    SmoothMatrixAt 2 (fun k : ℝ × ℝ => U k.1) k := fun i j => (hU k.1 i j).comp k contDiffAt_fst

theorem IsTwisted.exists_frame (h : IsTwisted P U T) :
    ∃ r : ℕ, ∀ k, ∃ S : Set (ℝ × ℝ), k ∈ S ∧ Nonempty (ProjectionFrame P S r) := by
  obtain ⟨r, _, _, _, _, hr⟩ := exists_factorization_of_idempotent (h.idempotent.idem 0)
  exact ⟨r, h.idempotent.exists_frame hr⟩

theorem IsTwisted.contDiffAt_form (h : IsTwisted P U T) (k : ℝ × ℝ) :
    ContDiffAt ℝ 1 (form P U) k :=
  contDiffAt_gaugeForm (h.idempotent.smooth k) (smooth_fst h.smooth k)
    (smooth_fst h.smooth k).conjTranspose

/-- The curvature on the next strip. -/
theorem IsTwisted.curvature_add (h : IsTwisted P U T) (k : ℝ × ℝ) :
    projectionCurvature P (k + (0, T))
      = projectionCurvature P k - fderiv ℝ (form P U) k (0, 1) := by
  set V : ℝ × ℝ → Matrix n n ℂ := fun k => U k.1 with hV
  have hVs : ∀ k, SmoothMatrixAt 2 V k := smooth_fst h.smooth
  have hP := h.idempotent
  obtain ⟨r, hframe⟩ := h.exists_frame
  have hU := h.smooth
  have hUU := h.unitary
  have hshift := h.shift
  set Φ := form P U with hΦ
  change _ = _ - fderiv ℝ (gaugeForm P V (fun k => (V k)ᴴ) (1, 0)) k (0, 1)
  obtain ⟨S, hk, ⟨F⟩⟩ := hframe k
  have h := F.curvature_gauge hVs (fun k => (hVs k).conjTranspose) (fun k => hUU k.1)
    hP.smooth hk
  have he : (fun k => V k * P k * (V k)ᴴ) = fun k => P (k + (0, T)) := by
    funext x
    have : x + (0, T) = (x.1, x.2 + T) := Prod.ext (add_zero _) rfl
    rw [this]
    exact (hshift x.1 x.2).symm
  have h0 : gaugeForm P V (fun k => (V k)ᴴ) (0, 1) = fun _ => 0 := by
    funext x
    have : matrixDeriv (0, 1) V x = 0 := by
      ext i j
      have hd : DifferentiableAt ℝ (fun x => U x i j) x.1 :=
        (hU x.1 i j).differentiableAt two_ne_zero
      have h := (hd.hasFDerivAt.comp x (hasFDerivAt_fst (𝕜 := ℝ) (p := x))).fderiv
      rw [matrixDeriv_apply, show (fun x => V x i j) = (fun x => U x i j) ∘ Prod.fst from rfl,
        h]
      simp
    rw [gaugeForm, this, Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero]
  rw [he, projectionCurvature_comp_add, h0] at h
  rw [h]
  simp [sub_eq_add_neg]

omit [DecidableEq n] in
theorem form_eq (k : ℝ × ℝ) :
    form P U k = ((U k.1)ᴴ * matrixDeriv (1, 0) (fun k => U k.1) k * P k).trace := rfl

/-- The two edges of the strip match after the homotopy. -/
theorem IsTwisted.torus_add (h : IsTwisted P U T) (x y : ℝ) (h1 : -(T / 3) < y)
    (h2 : y < T / 3) :
    torus P U T (x, y + T) = torus P U T (x, y) := by
  have hT0 : 0 < T := by linarith
  have hUU := h.unitary
  have hshift := h.shift
  set g := isometry U T with hg
  have e1 : g (x, y) = fromRows 1 0 := isometry_of_le hT0 h2.le
  have e2 : g (x, y + T) = fromRows (U x)ᴴ 0 :=
    isometry_of_ge hT0 (show 2 * T / 3 ≤ y + T by linarith)
  have e : (fromRows (U x)ᴴ 0 : Matrix (n ⊕ n) n ℂ) = fromRows 1 0 * (U x)ᴴ := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  simp only [torus, ← hg, e1, e2, hshift]
  rw [e, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U x)ᴴ (U x), hUU, Matrix.one_mul,
    ← Matrix.mul_assoc (U x)ᴴ (U x), hUU, Matrix.one_mul]

/-- Near the first period, the torus is the strip rescaled. -/
theorem IsTwisted.torus_fract {q : ℕ} (hq : 0 < q) (h : IsTwisted P U (2 * π / q)) (x y : ℝ)
    (h1 : -(π / 2) < y) (h2 : y < 5 * π / 2) :
    torus P U (2 * π / q) (x, Int.fract (y / (2 * π)) * (2 * π / q))
      = torus P U (2 * π / q) (x, y / q) := by
  set T : ℝ := 2 * π / q with hT
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hT0 : 0 < T := div_pos Real.two_pi_pos (by positivity)
  have hglue : ∀ x y : ℝ, -(T / 3) < y → y < T / 3 →
      torus P U T (x, y + T) = torus P U T (x, y) := h.torus_add
  set Q := torus P U T with hQ
  have hπ := Real.pi_pos
  have hy : y / q = y / (2 * π) * T := by rw [hT]; field_simp
  have hu1 : -(1 / 4) < y / (2 * π) := by rw [lt_div_iff₀ (by positivity)]; linarith
  have hu2 : y / (2 * π) < 5 / 4 := by rw [div_lt_iff₀ (by positivity)]; linarith
  set u := y / (2 * π)
  rw [hy]
  rcases lt_or_ge u 0 with h0 | h0
  · have hf : Int.fract u = u + 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
    rw [hf, add_mul, one_mul, hglue]
    · nlinarith
    · nlinarith
  rcases lt_or_ge u 1 with h3 | h3
  · rw [Int.fract_eq_self.2 ⟨h0, h3⟩]
  · have hf : Int.fract u = u - 1 := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith, by linarith, 1, by push_cast; ring⟩
    have := hglue x ((u - 1) * T) (by nlinarith) (by nlinarith)
    rw [hf, ← this]
    congr 2
    ring

theorem IsTwisted.eventuallyEq_torus {q : ℕ} (hq : 0 < q) (h : IsTwisted P U (2 * π / q))
    (x y : ℝ) (h1 : -(π / 2) < y) (h2 : y < 5 * π / 2) :
    (fun k => torus P U (2 * π / q) (k.1, Int.fract (k.2 / (2 * π)) * (2 * π / q)))
      =ᶠ[𝓝 (x, y)] fun k => torus P U (2 * π / q) (k.1, k.2 / q) := by
  have : ∀ᶠ k : ℝ × ℝ in 𝓝 (x, y), k.2 ∈ Ioo (-(π / 2)) (5 * π / 2) :=
    continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h1 h2)
  filter_upwards [this] with k hk
  exact h.torus_fract hq k.1 k.2 hk.1 hk.2

omit [DecidableEq n] in
private theorem rescale_apply (q : ℕ) (k : ℝ × ℝ) :
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((q : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ)) k
      = (k.1, k.2 / q) := by
  simp [div_eq_inv_mul]

theorem IsTwisted.smooth_torus (h : IsTwisted P U T) (k : ℝ × ℝ) :
    SmoothMatrixAt 2 (torus P U T) k :=
  ((smooth_isometry h.smooth k).mul (h.idempotent.smooth k)).mul
    (smooth_isometry h.smooth k).conjTranspose

/-- **The twisted strip is a torus.** -/
theorem IsTwisted.isPeriodicIdempotent_torus {q : ℕ} (hq : 0 < q)
    (h : IsTwisted P U (2 * π / q)) : IsPeriodicIdempotent fun k =>
      torus P U (2 * π / q) (k.1, Int.fract (k.2 / (2 * π)) * (2 * π / q)) := by
  have hP := h.idempotent
  have hU := h.smooth
  have hper := h.periodic
  have hQs := h.smooth_torus
  have hQ'loc := h.eventuallyEq_torus hq
  set T : ℝ := 2 * π / q with hT
  set g := isometry U T with hg
  have hgg : ∀ k, (g k)ᴴ * g k = 1 := conjTranspose_isometry_mul h.unitary
  set Q := torus P U T with hQ
  set Q' : ℝ × ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    fun k => Q (k.1, Int.fract (k.2 / (2 * π)) * T) with hQ'
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((q : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hLa : ∀ k : ℝ × ℝ, L k = (k.1, k.2 / q) := rescale_apply q
  have hQ'per : ∀ k, Q' (k + (0, 2 * π)) = Q' k := by
    intro k
    have : (k.2 + 2 * π) / (2 * π) = k.2 / (2 * π) + 1 := by
      have := Real.pi_ne_zero
      field_simp
    simp [hQ', this, Int.fract_add_one]
  have hQper : ∀ x y, Q (x + 2 * π, y) = Q (x, y) := by
    intro x y
    have h1 : g (x + 2 * π, y) = g (x, y) := by
      simp only [hg, isometry, hper x]
    have h2 : P (x + 2 * π, y) = P (x, y) := by
      have := hP.periodic_fst (x, y)
      simpa using this
    simp only [hQ, torus, ← hg, h1, h2]
  exact
    { smooth := fun k => by
        have hπ := Real.pi_pos
        set y₀ : ℝ := Int.fract (k.2 / (2 * π)) * (2 * π) with hy₀
        set j : ℤ := ⌊k.2 / (2 * π)⌋ with hj
        have hk : k.2 = y₀ + j * (2 * π) := by
          have h := Int.fract_add_floor (k.2 / (2 * π))
          rw [hy₀, hj, ← add_mul, h]
          field_simp
        have hper' : ∀ k, Q' (k - (0, j * (2 * π))) = Q' k := by
          have h : Function.Periodic Q' (0, 2 * π) := hQ'per
          intro k
          have := h.sub_int_mul_eq j (x := k)
          have e : ((0, j * (2 * π)) : ℝ × ℝ) = j * ((0, 2 * π) : ℝ × ℝ) :=
            Prod.ext (by simp) (by simp)
          rw [e]
          exact this
        have h0 : 0 ≤ y₀ := mul_nonneg (Int.fract_nonneg _) (by positivity)
        have h1 : y₀ < 2 * π := by
          have := Int.fract_lt_one (k.2 / (2 * π))
          nlinarith
        have hs : ∀ i i', ContDiffAt ℝ 2 (fun x => Q' x i i') (k.1, y₀) := by
          intro i i'
          have h := ((hQs (L (k.1, y₀))) i i').comp (k.1, y₀) L.contDiff.contDiffAt
          refine h.congr_of_eventuallyEq ((hQ'loc k.1 y₀ (by linarith) (by linarith)).mono
            fun x hx => ?_)
          rw [Function.comp_apply, hLa]
          change _ = torus P U T (x.1, x.2 / q) i i'
          exact congrFun (congrFun hx i) i'
        intro i i'
        have e : (fun x => Q' x i i')
            = (fun x => Q' x i i') ∘ fun x => x - (0, j * (2 * π)) :=
          funext fun x => by rw [Function.comp_apply, hper']
        have ek : k - (0, j * (2 * π)) = (k.1, y₀) :=
          Prod.ext (by simp) (by simp [hk])
        rw [e]
        exact (ek ▸ hs i i').comp k (contDiffAt_id.sub contDiffAt_const)
      idem := fun k => by
        simp only [hQ', hQ, torus, ← hg]
        set x := (k.1, Int.fract (k.2 / (2 * π)) * T)
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (g x)ᴴ (g x), hgg, Matrix.one_mul, ← Matrix.mul_assoc (P x),
          hP.idem]
      periodic_fst := fun k => by
        have : (k + (2 * π, 0)).2 = k.2 := add_zero _
        simp only [hQ', this]
        exact hQper _ _
      periodic_snd := hQ'per }

/-- The curvature integral of the torus is that of the strip. -/
theorem IsTwisted.integral_curvature_torus {q : ℕ} (hq : 0 < q)
    (h : IsTwisted P U (2 * π / q)) :
    (∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π, projectionCurvature
        (fun k => torus P U (2 * π / q) (k.1, Int.fract (k.2 / (2 * π)) * (2 * π / q))) (x, y))
      = ∫ x in (0 : ℝ)..2 * π, ∫ y in (0 : ℝ)..2 * π / q,
          projectionCurvature (torus P U (2 * π / q)) (x, y) := by
  have hQs := h.smooth_torus
  have hQ'loc := h.eventuallyEq_torus hq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  set T : ℝ := 2 * π / q with hT
  set Q := torus P U T with hQ
  set Q' : ℝ × ℝ → Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    fun k => Q (k.1, Int.fract (k.2 / (2 * π)) * T) with hQ'
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((q : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hLa : ∀ k : ℝ × ℝ, L k = (k.1, k.2 / q) := rescale_apply q
  refine intervalIntegral.integral_congr fun x _ => ?_
  have h : ∀ y ∈ uIcc (0 : ℝ) (2 * π), projectionCurvature Q' (x, y)
      = (q : ℂ)⁻¹ * projectionCurvature Q (x, y / q) := by
    intro y hy
    rw [uIcc_of_le Real.two_pi_pos.le] at hy
    have hπ := Real.pi_pos
    have he : Q' =ᶠ[𝓝 (x, y)] fun k => Q (L k) :=
      (hQ'loc x y (by linarith [hy.1]) (by linarith [hy.2])).trans
        (Eventually.of_forall fun k => by simp only [hLa])
    rw [projectionCurvature_congr he]
    have hd : ∀ e, matrixDeriv e (fun k => Q (L k)) (x, y)
        = matrixDeriv (L e) Q (L (x, y)) := by
      intro e
      ext i i'
      rw [matrixDeriv_apply, matrixDeriv_apply]
      have h := ((((hQs (L (x, y))) i i').differentiableAt two_ne_zero).hasFDerivAt.comp
        (x, y) L.hasFDerivAt).fderiv
      exact congr($h e)
    have e1 : L (1, 0) = (1, 0) := by rw [hLa]; simp
    have e2 : L (0, 1) = (q : ℝ)⁻¹ • (0, 1) := by rw [hLa]; simp
    have hs : matrixDeriv ((q : ℝ)⁻¹ • (0, 1)) Q (L (x, y))
        = (q : ℂ)⁻¹ • matrixDeriv (0, 1) Q (L (x, y)) := by
      ext i i'
      rw [matrixDeriv_apply, map_smul, Matrix.smul_apply, matrixDeriv_apply, Complex.real_smul,
        smul_eq_mul, ofReal_inv, ofReal_natCast]
    rw [projectionCurvature, projectionCurvature, hd, hd, e1, e2, hs, hLa,
      Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (fun z => projectionCurvature Q (x, z)) hq0, zero_div,
    ← hT, Complex.real_smul, ofReal_natCast, inv_mul_cancel_left₀]
  exact_mod_cast hq.ne'

end Twist

/-- A line derivative of a `C¹` function on the plane. -/
theorem hasDerivAt_line_fst {f : ℝ × ℝ → ℂ} (hf : ∀ k, ContDiffAt ℝ 1 f k) (x y : ℝ) :
    HasDerivAt (fun x => f (x, y)) (fderiv ℝ f (x, y) (1, 0)) x :=
  ((hf (x, y)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))

theorem continuous_fderiv_apply_of_contDiffAt {f : ℝ × ℝ → ℂ} (hf : ∀ k, ContDiffAt ℝ 1 f k)
    (v : ℝ × ℝ) : Continuous fun k => fderiv ℝ f k v :=
  ((contDiff_iff_contDiffAt.2 hf).continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem integral_line_snd {f : ℝ × ℝ → ℂ} (hf : ∀ k, ContDiffAt ℝ 1 f k) (x b c : ℝ) :
    (∫ y in b..c, fderiv ℝ f (x, y) (0, 1)) = f (x, c) - f (x, b) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => f (x, y))
    (f' := fun y => fderiv ℝ f (x, y) (0, 1)) (fun y _ => ?_)
    (((continuous_fderiv_apply_of_contDiffAt hf _).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  exact ((hf (x, y)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt y
    ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))

theorem intervalIntegrable_of_continuous₂ {f : ℝ × ℝ → ℂ} (hf : Continuous f) (b c : ℝ) :
    (∀ x, IntervalIntegrable (fun y => f (x, y)) volume b c)
      ∧ ∀ d e : ℝ, IntervalIntegrable (fun x => ∫ y in b..c, f (x, y)) volume d e :=
  ⟨fun _ => (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _,
    fun _ _ => (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => f (x, y)) hf b c).intervalIntegrable _ _⟩

end PhysicsMath.Mathematics
