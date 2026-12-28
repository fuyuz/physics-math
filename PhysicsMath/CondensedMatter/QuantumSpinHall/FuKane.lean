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

private theorem isProjFrame_unitary {ι : Type*} [Fintype ι] [DecidableEq ι] {Q U : Matrix n n ℂ}
    {F : Matrix n ι ℂ} (hF : IsProjFrame Q F) (hU : Uᴴ * U = 1) :
    IsProjFrame (U * Q * Uᴴ) (U * F) := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul,
      hF.isometry]
  · rw [conjTranspose_mul, ← hF.proj]
    simp only [Matrix.mul_assoc]

/-- The basis at `k`, reversed in time and inverted, spans the states at `k` again. -/
private theorem isProjFrame_timeInversion (hP : IsKramersFamily W P)
    (hI : IsInversionSymmetric W Par P) {a b : ℝ} (hV : IsStripFrame P V a b) {x y : ℝ}
    (hy : y ∈ Icc a b) :
    IsProjFrame (P (x, y)) (Par * W * (V (x, y)).map (starRingEnd ℂ)) := by
  have h := hV.frame x y hy
  have h1 : IsProjFrame ((P (x, y)).map (starRingEnd ℂ)) ((V (x, y)).map (starRingEnd ℂ)) := by
    have hc : ((V (x, y)).map (starRingEnd ℂ))ᴴ = (V (x, y))ᴴ.map (starRingEnd ℂ) := rfl
    refine ⟨?_, ?_⟩
    · rw [hc, ← Matrix.map_mul, h.isometry, Matrix.map_one _ (map_zero _) (map_one _)]
    · rw [hc, ← Matrix.map_mul, h.proj]
  have h2 := isProjFrame_unitary h1 hP.unitary
  rw [hP.symm] at h2
  have hPar : Parᴴ * Par = 1 := by rw [hI.isHermitian.eq, hI.sq]
  have h3 := isProjFrame_unitary h2 hPar
  rwa [hI.isHermitian.eq, hI.symm, neg_neg, ← Matrix.mul_assoc Par] at h3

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
  have h0 : (0 : ℝ) ∈ Icc (-π) π := ⟨by linarith, hπ.le⟩
  have hpi : (π : ℝ) ∈ Icc (-π) π := right_mem_Icc.2 (by linarith)
  have hmpi : (-π : ℝ) ∈ Icc (-π) π := left_mem_Icc.2 (by linarith)
  have hPar : Parᴴ * Par = 1 := by rw [hI.isHermitian.eq, hI.sq]
  -- the antisymmetric matrix `v(k) = V(k)† Π W V̄(k)`
  set M : Matrix n n ℂ := Par * W with hM
  have hMt : Mᵀ = -M := by
    have hsq : Wᵀ = -W := by
      have h1 : W.map (starRingEnd ℂ) * Wᵀ = 1 := by
        have h := congrArg (fun A => A.map (starRingEnd ℂ)) hP.unitary
        simp only [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
        have e : Wᴴ.map (starRingEnd ℂ) = Wᵀ := by
          ext i j
          simp
        rw [e] at h
        exact mul_eq_one_comm.1 h
      have h := congrArg (· * Wᵀ) hP.sq_neg
      simp only [Matrix.mul_assoc, h1, Matrix.mul_one, Matrix.neg_mul, Matrix.one_mul] at h
      calc Wᵀ = -(-Wᵀ) := (neg_neg _).symm
        _ = -W := by rw [← h]
    have hPt : Parᵀ = Par.map (starRingEnd ℂ) := by
      conv_rhs => rw [← hI.isHermitian.eq]
      ext i j
      simp
    rw [hM, transpose_mul, hsq, hPt, Matrix.neg_mul, ← hI.commute]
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
    have e : (v (x, y))ᴴ * v (x, y) = (V (x, y) * v (x, y))ᴴ * (V (x, y) * v (x, y)) := by
      conv_rhs => rw [conjTranspose_mul, Matrix.mul_assoc (v (x, y))ᴴ,
        ← Matrix.mul_assoc (V (x, y))ᴴ, (hV.frame x y hy).isometry, Matrix.one_mul]
    rw [e, hVv x y hy, (hframe x y hy).isometry]
  have hvc : Continuous v := (hV.continuous.matrix_conjTranspose.matrix_mul
    continuous_const).matrix_mul (hV.continuous.matrix_map continuous_conj)
  have hPfc : Continuous fun k => pfaffian (v k) := by
    unfold pfaffian
    exact continuous_const.mul (continuous_finsetSum _ fun σ _ => continuous_const.mul
      (continuous_finsetProd _ fun i _ => hvc.matrix_elem _ _))
  -- the matrix `V(-k)† Π V(k)`, continuous on the whole strip
  set F : ℝ × ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ :=
    fun k => (V (-k))ᴴ * Par * V k with hF
  have hFc : Continuous F := ((hV.continuous.comp continuous_neg).matrix_conjTranspose.matrix_mul
    continuous_const).matrix_mul hV.continuous
  have hParV : ∀ x, ∀ y ∈ Icc (-π) π, IsProjFrame (P (-(x, y))) (Par * V (x, y)) :=
    fun x y hy => by
      have h := isProjFrame_unitary (hV.frame x y hy) hPar
      rwa [hI.isHermitian.eq, hI.symm] at h
  have hFu : ∀ x, ∀ y ∈ Icc (-π) π, (F (x, y))ᴴ * F (x, y) = 1 := fun x y hy => by
    have hny : -y ∈ Icc (-π) π := ⟨neg_le_neg hy.2, neg_le.1 hy.1⟩
    have h := hV.frame (-x) (-y) hny
    have h' := hParV x y hy
    rw [Prod.neg_mk] at h'
    simp only [hF, Prod.neg_mk]
    rw [Matrix.mul_assoc _ Par, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (V (-x, -y)), h.proj, ← h'.proj, Matrix.mul_assoc,
      h'.isometry, Matrix.mul_one, h'.isometry]
  have hdet0 : ∀ A : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ, Aᴴ * A = 1 → A.det ≠ 0 := by
    intro A hA h
    have := congrArg det hA
    rw [det_mul, h, mul_zero, det_one] at this
    exact zero_ne_one this
  -- the two lines
  have line : ∀ y ∈ Icc (0 : ℝ) π, y = 0 ∨ y = π → ∀ N N' : ℕ,
      oddStates Par P (0, y) = N → oddStates Par P (π, y) = N' →
      ∃ m : ℤ, Even N ∧ Even N' ∧ Even m
        ∧ loopWinding (fun x => ((V (-x, y))ᴴ * Par * V (x, y)).det) = m
        ∧ sewingSign (sewing W V y) = (-1) ^ (N / 2) * (-1) ^ (N' / 2) * exp (-(m * (π * I)) / 2) := by
    intro y hy hline N N' hN hN'
    have hy' : y ∈ Icc (-π) π := ⟨by linarith [hy.1], hy.2⟩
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
      exact hParV x y hy'
    have hqu : ∀ x, (q x)ᴴ * q x = 1 := fun x => by
      have h := hV.frame (-x) y hy'
      have h' := hParVy x
      simp only [hq]
      rw [Matrix.mul_assoc _ Par, conjTranspose_mul, conjTranspose_conjTranspose,
        Matrix.mul_assoc, ← Matrix.mul_assoc (V (-x, y)), h.proj, ← h'.proj, Matrix.mul_assoc,
        h'.isometry, Matrix.mul_one, h'.isometry]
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
      have h : V (-(x + 2 * π), y) = V (-x, y) := by
        have h := hV.periodic (-(x + 2 * π)) y
        rw [show -(x + 2 * π) + 2 * π = -x by ring] at h
        exact h.symm
      simp only [hq, h, hV.periodic]
    have hδ : IsLoop fun x => (q x).det :=
      ⟨hqc.matrix_det, fun x => by simp only [hqp], fun x => hdet0 _ (hqu x)⟩
    obtain ⟨L, hL, he, hper⟩ := hδ.exists_log
    set m := loopWinding (fun x => (q x).det) with hm
    -- `L (-x) + L x` is constant
    have hsum : ∀ x, L (-x) + L x = 2 * L 0 := by
      intro x
      have hexp : ∀ x, exp (L (-x) + L x) = exp (2 * L 0) := by
        have hsq : ∀ x, exp (L (-x) + L x) = 1 := fun x => by
          rw [exp_add, he, he, hqadj, det_conjTranspose]
          have h := congrArg det (hqu x)
          rwa [det_mul, det_conjTranspose, det_one] at h
        intro x
        have h0 := hsq 0
        rw [neg_zero, ← two_mul] at h0
        rw [hsq, h0]
      have h := eq_add_of_exp_eq (L := fun x => L (-x) + L x) (M := fun _ => 2 * L 0)
        ((hL.comp continuous_neg).add hL) continuous_const hexp x 0
      rw [neg_zero] at h
      linear_combination h
    set s : ℝ → ℂ := fun x => pfaffian (v (x, y)) * exp (L x / 2) with hs
    have hsc : Continuous s := (hPfc.comp (by fun_prop)).mul (continuous_exp.comp (hL.div_const _))
    have hs2 : ∀ x, s x ^ 2 = (sewing W V y x).det := fun x => by
      have h : exp (L x / 2) ^ 2 = (q x).det := by rw [sq, ← exp_add, add_halves, he]
      rw [hs, mul_pow, pfaffian_sq (hva _), h, hwqv, det_mul, mul_comm]
    have hw := hV₀.isSewing hP hy hline
    rw [hw.sewingSign_eq hsc.continuousOn fun x _ => hs2 x]
    -- the two momenta of the line
    have point : ∀ x, V (-x, y) = V (x, y) → ∀ N : ℕ, oddStates Par P (x, y) = N →
        Even N ∧ pfaffian (sewing W V y x) = (-1) ^ (N / 2) * pfaffian (v (x, y))
          ∧ (q x).det = 1 := by
      intro x hx N hN
      have h := hV.frame x y hy'
      have hqx : q x = (V (x, y))ᴴ * Par * V (x, y) := by simp only [hq, hx]
      have hqh : (q x)ᴴ = q x := by
        rw [hqx, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          hI.isHermitian.eq, Matrix.mul_assoc]
      have hq2 : q x * q x = 1 := by
        conv_lhs => arg 1; rw [← hqh]
        exact hqu x
      have hqv : (q x * v (x, y))ᵀ = -(q x * v (x, y)) := by
        rw [← hwqv]
        have h := hw.neg x
        have hwp : sewing W V y (-x) = sewing W V y x := by
          simp only [sewing, neg_neg, hx]
        rw [hwp] at h
        conv_rhs => rw [h, neg_neg]
      have htr : ((2 : ℂ)⁻¹ • (1 - q x)).trace = N := by
        have e : (2 : ℂ)⁻¹ • (1 - q x)
            = (V (x, y))ᴴ * ((2 : ℂ)⁻¹ • (1 - Par)) * V (x, y) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
            h.isometry, hqx]
        rw [e, trace_mul_comm, ← Matrix.mul_assoc, h.proj, ← hN, oddStates]
      obtain ⟨h1, h2, h3⟩ := pfaffian_involution_mul hqh hq2 (hvu x y hy') (hva _) hqv htr
      exact ⟨h1, by rw [hwqv, h2], h3⟩
    have hx0 : V (-0, y) = V (0, y) := by rw [neg_zero]
    have hxπ : V (-π, y) = V (π, y) := by
      have h := hV.periodic (-π) y
      rwa [show -π + 2 * π = π by ring, eq_comm] at h
    obtain ⟨hN0, hpf0, hd0⟩ := point 0 hx0 N hN
    obtain ⟨hNπ, hpfπ, hdπ⟩ := point π hxπ N' hN'
    have hLπ : L π = L 0 + m * (π * I) := by
      have h1 := hper (-π)
      rw [show -π + 2 * π = π by ring] at h1
      have h2 := hsum π
      linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2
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
  obtain ⟨m, hN0, hN1, hme, hm, h1⟩ := line 0 (left_mem_Icc.2 hπ.le) (Or.inl rfl) _ _ h₀₀ h₁₀
  obtain ⟨m', hN2, hN3, -, hm', h2⟩ := line π (right_mem_Icc.2 hπ.le) (Or.inr rfl) _ _ h₀₁ h₁₁
  -- the winding numbers of the two lines agree
  have hmm : m = m' := by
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
    have hVneg : ∀ x y : ℝ, V (-(x + 2 * π), y) = V (-x, y) := fun x y => by
      have h := hV.periodic (-(x + 2 * π)) y
      rw [show -(x + 2 * π) + 2 * π = -x by ring] at h
      exact h.symm
    -- the change of basis between `k₂ = π` and `k₂ = -π`
    have hPπ : ∀ x, P (x, -π) = P (x, π) := fun x => by
      have h := hP.periodic_snd (x, -π)
      rw [Prod.mk_add_mk, add_zero, show -π + 2 * π = π by ring] at h
      exact h.symm
    set g : ℝ → Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℂ :=
      fun x => (V (x, π))ᴴ * V (x, -π) with hg
    have hVg : ∀ x, V (x, -π) = V (x, π) * g x := fun x => by
      have h := hV.frame x π hpi
      have h' := hV.frame x (-π) hmpi
      rw [hPπ] at h'
      simp only [hg]
      rw [← Matrix.mul_assoc, h.proj, ← h'.proj, Matrix.mul_assoc, h'.isometry, Matrix.mul_one]
    have hgu : ∀ x, (g x)ᴴ * g x = 1 := fun x => by
      have h' := hV.frame x (-π) hmpi
      have e : (g x)ᴴ * g x = (V (x, π) * g x)ᴴ * (V (x, π) * g x) := by
        conv_rhs => rw [conjTranspose_mul, Matrix.mul_assoc (g x)ᴴ,
          ← Matrix.mul_assoc (V (x, π))ᴴ, (hV.frame x π hpi).isometry, Matrix.one_mul]
      rw [e, ← hVg, h'.isometry]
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
        have h := hV.frame (-x) (-y) hny
        have h' : IsProjFrame (P (-x, -y)) (W * (V (x, y)).map (starRingEnd ℂ)) := by
          have h3 := hframe x y hy
          have h4 := isProjFrame_unitary h3 hPar
          rw [hI.isHermitian.eq, hI.symm, hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hI.sq,
            Matrix.one_mul] at h4
          exact h4
        simp only [hU, Prod.neg_mk]
        rw [Matrix.mul_assoc _ W, conjTranspose_mul, conjTranspose_conjTranspose,
          Matrix.mul_assoc, ← Matrix.mul_assoc (V (-x, -y)), h.proj, ← h'.proj, Matrix.mul_assoc,
          h'.isometry, Matrix.mul_one, h'.isometry]
      have h := homot U (((hV.continuous.comp continuous_neg).matrix_conjTranspose.matrix_mul
          continuous_const).matrix_mul (hV.continuous.matrix_map continuous_conj))
        (fun x y => by simp only [hU, Prod.neg_mk, hVneg, hV.periodic]) hUu π hpi (-π) hmpi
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
    have h := homot F hFc (fun x y => by simp only [hF, Prod.neg_mk, hVneg, hV.periodic]) hFu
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
        fun x => by simp only [hVneg, hV.periodic], fun x hx => ?_⟩
      have h := congrFun eπ x
      rw [hx, mul_zero] at h
      exact hdet0 _ (hFu x π hpi) h
    rw [e0, eπ, loopWinding_mul hgcn hqπ, hwind_gcn, hd, zero_add, hm, hm'] at h
    exact h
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
