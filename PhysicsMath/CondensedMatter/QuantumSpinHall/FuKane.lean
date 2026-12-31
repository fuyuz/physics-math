module

public import PhysicsMath.CondensedMatter.QuantumSpinHall.Invariant
public import PhysicsMath.Mathematics.PfaffianReflection

/-!
# Fu and Kane's formula for a crystal with inversion symmetry

If the crystal also has inversion symmetry, a Hermitian unitary `Π` with `Π P(k) Π = P(-k)` that
commutes with time reversal, the `ℤ₂` invariant is determined by the four momenta `Γ` with
`Γ = -Γ` modulo the reciprocal lattice. There `Π` commutes with `P(Γ)`, the number `N(Γ)` of
filled states with `Π = -1` is even, and `(-1)^ν = ∏_Γ (-1)^{N(Γ)/2}` (Fu and Kane).

## Physical assumptions
Those of `Invariant`, and inversion symmetry: a matrix `Π` with `Π† = Π`, `Π² = 1`,
`Π W = W Π̄` and `Π P(k) Π = P(-k)`. These describe the system.

## Main definitions
- `IsInversionSymmetric W Par P`
- `oddStates Par P k`: `tr (P(k) (1 - Π) / 2)`, at `Γ` the number of filled states with `Π = -1`

## Main results
- `z2Invariant_eq_fuKane`: `N(Γ)` is even and `(-1)^ν = ∏_Γ (-1)^{N(Γ)/2}`

## Not covered
Crystals without inversion symmetry, for which the invariant has to be computed from a basis;
interactions; disorder; three dimensions.

## References
- L. Fu, C. L. Kane, *Topological insulators with inversion symmetry*, Phys. Rev. B **76**,
  045302 (2007)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumSpinHall

open Matrix Complex Set
open PhysicsMath.Mathematics
open scoped Real ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Inversion symmetry** of a band with time reversal symmetry: a Hermitian unitary `Par` that
commutes with time reversal and maps the filled states at `k` to those at `-k`. -/
structure IsInversionSymmetric (W Par : Matrix n n ℂ) (P : ℝ × ℝ → Matrix n n ℂ) : Prop where
  /-- Inversion is Hermitian. -/
  isHermitian : Par.IsHermitian
  /-- Its square is `1`. -/
  sq : Par * Par = 1
  /-- It commutes with time reversal: `Π W = W Π̄`. -/
  commute : Par * W = W * Par.map (starRingEnd ℂ)
  /-- **Inversion symmetry** of the band. -/
  symm : ∀ k, Par * P k * Par = P (-k)

/-- `tr (P(k) (1 - Π) / 2)`: at a momentum with `-k = k` modulo the reciprocal lattice the number
of filled states with `Π = -1`. -/
noncomputable def oddStates (Par : Matrix n n ℂ) (P : ℝ × ℝ → Matrix n n ℂ) (k : ℝ × ℝ) : ℂ :=
  (P k * ((2 : ℂ)⁻¹ • (1 - Par))).trace

variable {W Par : Matrix n n ℂ} {P : ℝ × ℝ → Matrix n n ℂ} {r : ℕ}
  {V : ℝ × ℝ → Matrix n (Fin r × Fin 2) ℂ}

/-- The basis at `k`, reversed in time and inverted, spans the states at `k` again. -/
private theorem isProjFrame_timeInversion (hP : IsKramersFamily W P)
    (hI : IsInversionSymmetric W Par P) {a b : ℝ} (hV : IsStripFrame P V a b) {x y : ℝ}
    (hy : y ∈ Icc a b) :
    IsProjFrame (P (x, y)) (Par * W * (V (x, y)).map (starRingEnd ℂ)) := by
  have h1 := (hV.frame x y hy).map_conj
  have h2 := h1.unitary_conj hP.unitary
  rw [hP.symm] at h2
  have hPar : Parᴴ * Par = 1 := by rw [hI.isHermitian.eq, hI.sq]
  have h3 := h2.unitary_conj hPar
  rwa [hI.isHermitian.eq, hI.symm, neg_neg, ← Matrix.mul_assoc Par] at h3

/-- Inversion composed with time reversal is antisymmetric: `(Π W)ᵀ = -(Π W)`. -/
private theorem transpose_par_mul (hP : IsKramersFamily W P)
    (hI : IsInversionSymmetric W Par P) : (Par * W)ᵀ = -(Par * W) := by
  have hsq := transpose_eq_neg_of_sq_neg hP.unitary hP.sq_neg
  have hPt : Parᵀ = Par.map (starRingEnd ℂ) := by
    conv_rhs => rw [← hI.isHermitian.eq]
    ext i j
    simp
  rw [transpose_mul, hsq, hPt, Matrix.neg_mul, ← hI.commute]

/-- The inverted basis at `k` spans the states at `-k`. -/
private theorem isProjFrame_inversion (hI : IsInversionSymmetric W Par P) {a b : ℝ}
    (hV : IsStripFrame P V a b) {x y : ℝ} (hy : y ∈ Icc a b) :
    IsProjFrame (P (-(x, y))) (Par * V (x, y)) := by
  have hPar : Parᴴ * Par = 1 := by rw [hI.isHermitian.eq, hI.sq]
  have h := (hV.frame x y hy).unitary_conj hPar
  rwa [hI.isHermitian.eq, hI.symm] at h

/-- A logarithm `L` of a loop `f` with `f(-x) f(x) = 1` satisfies `L(π) = L(0) + i π m`, where
`m` is the winding number of the loop. -/
private theorem exists_log_of_mul_neg_eq_one {f : ℝ → ℂ} (hf : IsLoop f)
    (h : ∀ x, f (-x) * f x = 1) :
    ∃ L : ℝ → ℂ, Continuous L ∧ (∀ x, exp (L x) = f x)
      ∧ L π = L 0 + loopWinding f * (π * I) := by
  obtain ⟨L, hL, he, hper⟩ := hf.exists_log
  refine ⟨L, hL, he, ?_⟩
  -- `L (-x) + L x` is constant
  have hexp : ∀ x, exp (L (-x) + L x) = exp (2 * L 0) := by
    have hsq : ∀ x, exp (L (-x) + L x) = 1 := fun x => by rw [exp_add, he, he, h]
    intro x
    have h0 := hsq 0
    rw [neg_zero, ← two_mul] at h0
    rw [hsq, h0]
  have hsum := eq_add_of_exp_eq (L := fun x => L (-x) + L x) (M := fun _ => 2 * L 0)
    ((hL.comp continuous_neg).add hL) continuous_const hexp π 0
  rw [neg_zero] at hsum
  have h1 := hper (-π)
  rw [show -π + 2 * π = π by ring] at h1
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * hsum

/-- **An inversion symmetric momentum**: there `q = V† Π V` is a Hermitian involution, the number
`N` of odd states is even, the Pfaffians of `w = q v` and of `v` differ by `(-1)^{N/2}`, and
`det q = 1`. -/
private theorem pfaffian_inversion_point (hI : IsInversionSymmetric W Par P) {k : ℝ × ℝ}
    {U : Matrix n (Fin r × Fin 2) ℂ} (hU : IsProjFrame (P k) U)
    {q v w : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ} (hq : q = Uᴴ * Par * U)
    (hqu : qᴴ * q = 1) (hvu : vᴴ * v = 1) (hva : vᵀ = -v) (hw : w = q * v) (hwa : wᵀ = -w)
    {N : ℕ} (hN : oddStates Par P k = N) :
    Even N ∧ pfaffian w = (-1) ^ (N / 2) * pfaffian v ∧ q.det = 1 := by
  have hqh : qᴴ = q := by
    rw [hq, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hI.isHermitian.eq, Matrix.mul_assoc]
  have hq2 : q * q = 1 := by
    conv_lhs => arg 1; rw [← hqh]
    exact hqu
  have htr : ((2 : ℂ)⁻¹ • (1 - q)).trace = N := by
    have e : (2 : ℂ)⁻¹ • (1 - q) = Uᴴ * ((2 : ℂ)⁻¹ • (1 - Par)) * U := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        hU.isometry, hq]
    rw [e, trace_mul_comm, ← Matrix.mul_assoc, hU.proj, ← hN, oddStates]
  obtain ⟨h1, h2, h3⟩ := pfaffian_involution_mul hqh hq2 hvu hva (hw ▸ hwa) htr
  exact ⟨h1, by rw [hw, h2], h3⟩

/-- **One line** `k₂ = y ∈ {0, π}`: the numbers `N`, `N'` of odd states at its two inversion
symmetric momenta are even, the winding number `m` of `det (V(-k)† Π V(k))` along the line is even,
and the sign of the line is `(-1)^{N/2} (-1)^{N'/2} e^{-imπ/2}`. -/
private theorem fuKane_line (hP : IsKramersFamily W P) (hI : IsInversionSymmetric W Par P)
    (hV : IsStripFrame P V (-π) π) {y : ℝ} (hline : y = 0 ∨ y = π) {N N' : ℕ}
    (hN : oddStates Par P (0, y) = N) (hN' : oddStates Par P (π, y) = N') :
    ∃ m : ℤ, Even N ∧ Even N' ∧ Even m
      ∧ loopWinding (fun x => ((V (-x, y))ᴴ * Par * V (x, y)).det) = m
      ∧ sewingSign (sewing W V y)
        = (-1) ^ (N / 2) * (-1) ^ (N' / 2) * exp (-(m * (π * I)) / 2) := by
  have hπ := Real.pi_pos
  have hy' : y ∈ Icc (-π) π := by
    rcases hline with rfl | rfl <;> constructor <;> linarith
  have hV₀ : IsStripFrame P V 0 π :=
    ⟨hV.continuous, hV.periodic, fun x y hy => hV.frame x y ⟨by linarith [hy.1], hy.2⟩⟩
  have hy₀ : y ∈ Icc (0 : ℝ) π := by
    rcases hline with rfl | rfl <;> constructor <;> linarith
  -- the antisymmetric matrix `v(k) = V(k)† Π W V̄(k)`
  set M : Matrix n n ℂ := Par * W with hM
  have hMt : Mᵀ = -M := transpose_par_mul hP hI
  set v : ℝ × ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ :=
    fun k => (V k)ᴴ * M * (V k).map (starRingEnd ℂ) with hv
  have hframe : ∀ x, ∀ y ∈ Icc (-π) π, IsProjFrame (P (x, y)) (M * (V (x, y)).map
      (starRingEnd ℂ)) := fun x y hy => isProjFrame_timeInversion hP hI hV hy
  have hVv : ∀ x, ∀ y ∈ Icc (-π) π,
      V (x, y) * v (x, y) = M * (V (x, y)).map (starRingEnd ℂ) := fun x y hy => by
    rw [hv]
    simp only
    rw [Matrix.mul_assoc _ M, ← Matrix.mul_assoc, (hV.frame x y hy).proj, ← (hframe x y hy).proj,
      Matrix.mul_assoc, (hframe x y hy).isometry, Matrix.mul_one]
  have hva : ∀ k, (v k)ᵀ = -v k := by
    intro k
    have h1 : ((V k).map (starRingEnd ℂ))ᵀ = (V k)ᴴ := rfl
    have h2 : (V k)ᴴᵀ = (V k).map (starRingEnd ℂ) := rfl
    simp only [hv]
    rw [transpose_mul, transpose_mul, h1, h2, hMt, Matrix.neg_mul, Matrix.mul_neg]
    simp only [Matrix.mul_assoc]
  have hvu : ∀ x, ∀ y ∈ Icc (-π) π, (v (x, y))ᴴ * v (x, y) = 1 := fun x y hy => by
    simp only [hv, Matrix.mul_assoc]
    exact (hV.frame x y hy).conjTranspose_mul_unitary (hframe x y hy)
  have hvc : Continuous v := (hV.continuous.matrix_conjTranspose.matrix_mul
    continuous_const).matrix_mul (hV.continuous.matrix_map continuous_conj)
  have hPfc : Continuous fun k => pfaffian (v k) := hvc.matrix_pfaffian
  set q : ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ :=
    fun x => (V (-x, y))ᴴ * Par * V (x, y) with hq
  have hqc : Continuous q := ((hV.continuous.comp (by fun_prop)).matrix_conjTranspose.matrix_mul
    continuous_const).matrix_mul (hV.continuous.comp (by fun_prop))
  have hPy : ∀ x, P (-(x, y)) = P (-x, y) := by
    intro x
    rcases hline with rfl | rfl
    · rw [Prod.neg_mk, neg_zero]
    · have := hP.periodic_snd (-(x, π))
      rw [← this]
      congr 1
      exact Prod.ext (add_zero _) (by simp [two_mul])
  have hParVy : ∀ x, IsProjFrame (P (-x, y)) (Par * V (x, y)) := fun x => by
    rw [← hPy]
    exact isProjFrame_inversion hI hV hy'
  have hqu : ∀ x, (q x)ᴴ * q x = 1 := fun x => by
    simp only [hq, Matrix.mul_assoc]
    exact (hV.frame (-x) y hy').conjTranspose_mul_unitary (hParVy x)
  have hqadj : ∀ x, q (-x) = (q x)ᴴ := fun x => by
    simp only [hq, neg_neg]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hI.isHermitian.eq, Matrix.mul_assoc]
  have hwqv : ∀ x, sewing W V y x = q x * v (x, y) := fun x => by
    simp only [hq]
    rw [Matrix.mul_assoc _ (V (x, y)), hVv x y hy', sewing, hM]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Par Par, hI.sq, Matrix.one_mul]
  have hqp : ∀ x, q (x + 2 * π) = q x := fun x => by
    simp only [hq, hV.periodic_neg, hV.periodic]
  have hδ : IsLoop fun x => (q x).det :=
    ⟨hqc.matrix_det, fun x => by simp only [hqp], fun x => det_ne_zero_of_left_inverse (hqu x)⟩
  obtain ⟨L, hL, he, hLπ⟩ := exists_log_of_mul_neg_eq_one hδ fun x => by
    have h := congrArg det (hqu x)
    rw [det_mul, det_one] at h
    rwa [hqadj, det_conjTranspose, ← det_conjTranspose]
  set m := loopWinding (fun x => (q x).det) with hm
  set s : ℝ → ℂ := fun x => pfaffian (v (x, y)) * exp (L x / 2) with hs
  have hsc : Continuous s := (hPfc.comp (by fun_prop)).mul (continuous_exp.comp (hL.div_const _))
  have hs2 : ∀ x, s x ^ 2 = (sewing W V y x).det := fun x => by
    have h : exp (L x / 2) ^ 2 = (q x).det := by rw [sq, ← exp_add, add_halves, he]
    rw [hs, mul_pow, pfaffian_sq (hva _), h, hwqv, det_mul, mul_comm]
  have hw := hV₀.isSewing hP hy₀ hline
  rw [hw.sewingSign_eq hsc.continuousOn fun x _ => hs2 x]
  -- the two momenta of the line
  have point : ∀ x, V (-x, y) = V (x, y) → ∀ N : ℕ, oddStates Par P (x, y) = N →
      Even N ∧ pfaffian (sewing W V y x) = (-1) ^ (N / 2) * pfaffian (v (x, y))
        ∧ (q x).det = 1 := by
    intro x hx N hN
    have hwp : sewing W V y (-x) = sewing W V y x := by simp only [sewing, neg_neg, hx]
    have hwa : (sewing W V y x)ᵀ = -sewing W V y x := by
      have h := hw.neg x
      rw [hwp] at h
      conv_rhs => rw [h, neg_neg]
    exact pfaffian_inversion_point hI (hV.frame x y hy') (by simp only [hq, hx]) (hqu x)
      (hvu x y hy') (hva _) (hwqv x) hwa hN
  have hx0 : V (-0, y) = V (0, y) := by rw [neg_zero]
  have hxπ : V (-π, y) = V (π, y) := by
    have h := hV.periodic (-π) y
    rwa [show -π + 2 * π = π by ring, eq_comm] at h
  obtain ⟨hN0, hpf0, hd0⟩ := point 0 hx0 N hN
  obtain ⟨hNπ, hpfπ, hdπ⟩ := point π hxπ N' hN'
  have hL0 : exp (L 0) = 1 := by rw [he, hd0]
  have hmeven : Even m := by
    have h : exp (m * (π * I)) = 1 := by
      have h := he π
      rw [hdπ, hLπ, exp_add, hL0, one_mul] at h
      exact h
    rw [exp_intCast_mul, exp_pi_mul_I] at h
    rcases Int.even_or_odd m with hm | hm
    · exact hm
    · rw [hm.neg_one_zpow] at h
      exact absurd h (by norm_num)
  refine ⟨m, hN0, hNπ, hmeven, rfl, ?_⟩
  have hsne : ∀ x, s x ≠ 0 := fun x h => hw.det_ne_zero x (by rw [← hs2, h, zero_pow two_ne_zero])
  have hpfv : ∀ x, pfaffian (v (x, y)) ≠ 0 := fun x h => hsne x (by simp only [hs, h, zero_mul])
  have hsplit : exp (L π / 2) = exp (L 0 / 2) * exp ((m * (π * I)) / 2) := by
    rw [← exp_add, hLπ]
    ring_nf
  have hhalf : exp (L 0 / 2) * exp (L 0 / 2) = 1 := by rw [← exp_add, add_halves, hL0]
  rw [hpf0, hpfπ, neg_div, Complex.exp_neg]
  simp only [hs]
  rw [hsplit]
  have h1 := hpfv 0
  have h2 := hpfv π
  have h3 := exp_ne_zero (L 0 / 2)
  have h4 := exp_ne_zero ((m * (π * I)) / 2)
  field_simp
  rw [sq, hhalf]

/-- **The winding numbers of the two lines agree**: `det (V(-k)† Π V(k))` winds as often along
`k₂ = 0` as along `k₂ = π`. -/
private theorem loopWinding_inversion_zero_eq_pi (hP : IsKramersFamily W P)
    (hI : IsInversionSymmetric W Par P) (hV : IsStripFrame P V (-π) π) :
    loopWinding (fun x => ((V (-x, 0))ᴴ * Par * V (x, 0)).det)
      = loopWinding fun x => ((V (-x, π))ᴴ * Par * V (x, π)).det := by
  have hπ := Real.pi_pos
  have hV₀ : IsStripFrame P V 0 π :=
    ⟨hV.continuous, hV.periodic, fun x y hy => hV.frame x y ⟨by linarith [hy.1], hy.2⟩⟩
  have h0 : (0 : ℝ) ∈ Icc (-π) π := ⟨by linarith, hπ.le⟩
  have hpi : (π : ℝ) ∈ Icc (-π) π := right_mem_Icc.2 (by linarith)
  have hmpi : (-π : ℝ) ∈ Icc (-π) π := left_mem_Icc.2 (by linarith)
  have hPar : Parᴴ * Par = 1 := by rw [hI.isHermitian.eq, hI.sq]
  have hdet0 : ∀ A : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ, Aᴴ * A = 1 → A.det ≠ 0 :=
    fun A hA => det_ne_zero_of_left_inverse hA
  -- the matrix `V(-k)† Π V(k)`, continuous on the whole strip
  set F : ℝ × ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ :=
    fun k => (V (-k))ᴴ * Par * V k with hF
  have hFc : Continuous F := ((hV.continuous.comp continuous_neg).matrix_conjTranspose.matrix_mul
    continuous_const).matrix_mul hV.continuous
  have hFu : ∀ x, ∀ y ∈ Icc (-π) π, (F (x, y))ᴴ * F (x, y) = 1 := fun x y hy => by
    have hny : -y ∈ Icc (-π) π := ⟨neg_le_neg hy.2, neg_le.1 hy.1⟩
    have h' := isProjFrame_inversion hI hV hy (x := x)
    rw [Prod.neg_mk] at h'
    simp only [hF, Prod.neg_mk, Matrix.mul_assoc]
    exact (hV.frame (-x) (-y) hny).conjTranspose_mul_unitary h'
  set c : ℝ → ℝ := fun y => (projIcc (-π) π (by linarith) y : ℝ) with hc
  have hcm : ∀ y, c y ∈ Icc (-π) π := fun y => (projIcc (-π) π _ y).2
  have hcc : Continuous c := continuous_subtypeVal.comp continuous_projIcc
  have hcy : ∀ y ∈ Icc (-π) π, c y = y := fun y hy => by simp only [hc, projIcc_of_mem _ hy]
  have homot : ∀ G : ℝ × ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ, Continuous G →
      (∀ x y, G (x + 2 * π, y) = G (x, y)) →
      (∀ x, ∀ y ∈ Icc (-π) π, (G (x, y))ᴴ * G (x, y) = 1) → ∀ y ∈ Icc (-π) π,
      ∀ y' ∈ Icc (-π) π, loopWinding (fun x => (G (x, y)).det)
        = loopWinding fun x => (G (x, y')).det := by
    intro G hG hGp hGu y hy y' hy'
    have h := loopWinding_eq_of_continuous (F := fun k : ℝ × ℝ => (G (k.1, c k.2)).det)
      (hG.comp (continuous_fst.prodMk (hcc.comp continuous_snd))).matrix_det
      (fun x y => by simp only [hGp]) (fun k => hdet0 _ (hGu _ _ (hcm _))) y y'
    simpa only [hcy y hy, hcy y' hy'] using h
  -- the change of basis between `k₂ = π` and `k₂ = -π`
  have hPπ : ∀ x, P (x, -π) = P (x, π) := fun x => by
    have h := hP.periodic_snd (x, -π)
    rw [Prod.mk_add_mk, add_zero, show -π + 2 * π = π by ring] at h
    exact h.symm
  set g : ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ :=
    fun x => (V (x, π))ᴴ * V (x, -π) with hg
  have hfπ : ∀ x, IsProjFrame (P (x, π)) (V (x, -π)) := fun x =>
    hPπ x ▸ hV.frame x (-π) hmpi
  have hVg : ∀ x, V (x, -π) = V (x, π) * g x := fun x =>
    ((hV.frame x π hpi).mul_conjTranspose_mul (hfπ x)).symm
  have hgu : ∀ x, (g x)ᴴ * g x = 1 := fun x =>
    (hV.frame x π hpi).conjTranspose_mul_unitary (hfπ x)
  have hgl : IsLoop fun x => (g x).det :=
    ⟨((hV.continuous.comp (by fun_prop)).matrix_conjTranspose.matrix_mul
        (hV.continuous.comp (by fun_prop))).matrix_det,
      fun x => by simp only [hg, hV.periodic], fun x => hdet0 _ (hgu x)⟩
  have hgc : IsLoop fun x => conj (g x).det := hgl.conj
  have hgcn : IsLoop fun x => conj (g (-x)).det := hgl.comp_neg.conj
  have hwind_gcn : loopWinding (fun x => conj (g (-x)).det) = loopWinding fun x => (g x).det := by
    rw [loopWinding_conj hgl.comp_neg, loopWinding_comp_neg hgl, neg_neg]
  have hwπ := hV₀.isSewing hP (right_mem_Icc.2 hπ.le) (Or.inr rfl)
  have hd : loopWinding (fun x => (g x).det) = 0 := by
    set U : ℝ × ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ :=
      fun k => (V (-k))ᴴ * W * (V k).map (starRingEnd ℂ) with hU
    have hUu : ∀ x, ∀ y ∈ Icc (-π) π, (U (x, y))ᴴ * U (x, y) = 1 := fun x y hy => by
      have hny : -y ∈ Icc (-π) π := ⟨neg_le_neg hy.2, neg_le.1 hy.1⟩
      have h' : IsProjFrame (P (-x, -y)) (W * (V (x, y)).map (starRingEnd ℂ)) := by
        have h4 := (isProjFrame_timeInversion hP hI hV hy (x := x)).unitary_conj hPar
        rw [hI.isHermitian.eq, hI.symm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hI.sq,
          Matrix.one_mul] at h4
        exact h4
      simp only [hU, Prod.neg_mk, Matrix.mul_assoc]
      exact (hV.frame (-x) (-y) hny).conjTranspose_mul_unitary h'
    have h := homot U (((hV.continuous.comp continuous_neg).matrix_conjTranspose.matrix_mul
        continuous_const).matrix_mul (hV.continuous.matrix_map continuous_conj))
      (fun x y => by
        simp only [hU, Prod.neg_mk, hV.periodic_neg, hV.periodic]) hUu π hpi (-π) hmpi
    have e1 : (fun x => (U (x, π)).det)
        = fun x => conj (g (-x)).det * (sewing W V π x).det := by
      funext x
      simp only [hU, Prod.neg_mk, sewing]
      rw [hVg, conjTranspose_mul, Matrix.mul_assoc (g (-x))ᴴ, Matrix.mul_assoc (g (-x))ᴴ,
        det_mul, det_conjTranspose, starRingEnd_apply]
    have e2 : (fun x => (U (x, -π)).det)
        = fun x => (sewing W V π x).det * conj (g x).det := by
      funext x
      simp only [hU, Prod.neg_mk, sewing, neg_neg]
      have hc : (V (x, π) * g x).map (starRingEnd ℂ)
          = (V (x, π)).map (starRingEnd ℂ) * (g x).map (starRingEnd ℂ) := Matrix.map_mul ..
      have hcd : ((g x).map (starRingEnd ℂ)).det = conj (g x).det :=
        ((starRingEnd ℂ).map_det (g x)).symm
      rw [hVg, hc, ← hcd, ← det_mul]
      simp only [Matrix.mul_assoc]
    rw [e1, e2, loopWinding_mul hgcn hwπ.isLoop_det, loopWinding_mul hwπ.isLoop_det hgc,
      hwind_gcn, loopWinding_conj hgl] at h
    omega
  have h := homot F hFc (fun x y => by
    simp only [hF, Prod.neg_mk, hV.periodic_neg, hV.periodic]) hFu
    0 h0 π hpi
  have e0 : (fun x => (F (x, 0)).det) = fun x => ((V (-x, 0))ᴴ * Par * V (x, 0)).det := by
    funext x
    simp only [hF, Prod.neg_mk, neg_zero]
  have eπ : (fun x => (F (x, π)).det)
      = fun x => conj (g (-x)).det * ((V (-x, π))ᴴ * Par * V (x, π)).det := by
    funext x
    simp only [hF, Prod.neg_mk]
    rw [hVg, conjTranspose_mul, Matrix.mul_assoc (g (-x))ᴴ, Matrix.mul_assoc (g (-x))ᴴ,
      det_mul, det_conjTranspose, starRingEnd_apply]
  have hqπ : IsLoop fun x => ((V (-x, π))ᴴ * Par * V (x, π)).det := by
    refine ⟨(((hV.continuous.comp (by fun_prop)).matrix_conjTranspose.matrix_mul
      continuous_const).matrix_mul (hV.continuous.comp (by fun_prop))).matrix_det,
      fun x => by simp only [hV.periodic_neg, hV.periodic], fun x hx => ?_⟩
    have h := congrFun eπ x
    rw [hx, mul_zero] at h
    exact hdet0 _ (hFu x π hpi) h
  rw [e0, eπ, loopWinding_mul hgcn hqπ, hwind_gcn, hd, zero_add] at h
  exact h

/-- **Fu and Kane's formula**: at the four momenta `Γ` with `Γ = -Γ` the number `N(Γ)` of filled
states with `Π = -1` is even, and `(-1)^ν = ∏_Γ (-1)^{N(Γ)/2}`. -/
theorem z2Invariant_eq_fuKane (hP : IsKramersFamily W P) (hI : IsInversionSymmetric W Par P)
    {N₀₀ N₁₀ N₀₁ N₁₁ : ℕ} (h₀₀ : oddStates Par P (0, 0) = N₀₀)
    (h₁₀ : oddStates Par P (π, 0) = N₁₀) (h₀₁ : oddStates Par P (0, π) = N₀₁)
    (h₁₁ : oddStates Par P (π, π) = N₁₁) :
    (Even N₀₀ ∧ Even N₁₀ ∧ Even N₀₁ ∧ Even N₁₁) ∧
      z2Invariant W P = (-1) ^ (N₀₀ / 2) * (-1) ^ (N₁₀ / 2) * (-1) ^ (N₀₁ / 2)
        * (-1) ^ (N₁₁ / 2) := by
  have hπ := Real.pi_pos
  obtain ⟨r, V, hV⟩ := hP.exists_stripFrame (a := -π) (b := π) (by linarith)
  have hV₀ : IsStripFrame P V 0 π :=
    ⟨hV.continuous, hV.periodic, fun x y hy => hV.frame x y ⟨by linarith [hy.1], hy.2⟩⟩
  obtain ⟨m, hN0, hN1, hme, hm, h1⟩ := fuKane_line hP hI hV (Or.inl rfl) h₀₀ h₁₀
  obtain ⟨m', hN2, hN3, -, hm', h2⟩ := fuKane_line hP hI hV (Or.inr rfl) h₀₁ h₁₁
  have hmm : m = m' := by
    have h := loopWinding_inversion_zero_eq_pi hP hI hV
    rwa [hm, hm'] at h
  refine ⟨⟨hN0, hN1, hN2, hN3⟩, ?_⟩
  obtain ⟨j, hj⟩ := hme
  have hexp : exp (-(m * (π * I)) / 2) * exp (-(m * (π * I)) / 2) = 1 := by
    have h : exp (-(m * (π * I)) / 2) * exp (-(m * (π * I)) / 2)
        = exp ((-j : ℤ) * (2 * π * I)) := by
      rw [← exp_add, hj]
      push_cast
      ring_nf
    rw [h, exp_int_mul_two_pi_mul_I]
  rw [z2Invariant_eq hP hV₀, z2Sign, h1, h2, ← hmm]
  linear_combination (-1 : ℂ) ^ (N₀₀ / 2) * (-1) ^ (N₁₀ / 2) * (-1) ^ (N₀₁ / 2)
    * (-1) ^ (N₁₁ / 2) * hexp

end PhysicsMath.CondensedMatter.QuantumSpinHall
