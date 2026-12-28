module

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import PhysicsMath.QuantumMechanics.AdiabaticTheorem.WilczekZee

/-!
# Holonomies that do not commute: the tripod

Three states `0, 1, 2` coupled to a fourth state `3` with the amplitudes `Ω(s)`, a unit vector:
`K(s) = |3⟩⟨Ω| + |Ω⟩⟨3|`. The states orthogonal to `Ω` in the span of `0, 1, 2` have the energy
`0` for every `s`, a level of rank two with the gap `1`. Two loops of `Ω` that start at the same
point, `Ω = (cos θ, 0, sin θ)` with `θ = π / 4`, have Wilczek–Zee matrices that do not commute, so
the state after running through both loops depends on their order.

## Physical assumptions
None beyond the description of the system.

## Main results
- `isGappedLevel₁`, `isGappedLevel₂`: the dark states are a gapped level
- `holonomy₁`, `holonomy₂`: the two Wilczek–Zee matrices
- `holonomy_not_commute`: **the holonomies do not commute**

## References
- F. Wilczek, A. Zee, *Appearance of gauge structure in simple dynamical systems*, Phys. Rev. Lett.
  **52**, 2111 (1984)
-/

@[expose] public section

open Set InnerProductSpace Matrix Complex
open scoped InnerProductSpace Real

namespace PhysicsMath.QuantumMechanics.AdiabaticTheorem.Tripod

open PhysicsMath.QuantumMechanics.Foundations PhysicsMath.Mathematics

/-- The four states: `0, 1, 2` and the excited state `3`. -/
abbrev Space := EuclideanSpace ℂ (Fin 4)

/-- The excited state. -/
noncomputable def excited : Space := !₂[0, 0, 0, 1]

/-- The amplitudes along the first loop. -/
noncomputable def amplitude₁ (s : ℝ) : Space :=
  !₂[(Real.cos (π / 4) : ℂ), 0, Real.sin (π / 4) * exp ((2 * π * s : ℝ) * I), 0]

/-- The amplitudes along the second loop. -/
noncomputable def amplitude₂ (s : ℝ) : Space :=
  !₂[(Real.cos (π / 4) * Real.cos (2 * π * s) : ℝ),
    (Real.cos (π / 4) * Real.sin (2 * π * s) : ℝ), (Real.sin (π / 4) : ℂ), 0]

/-- The dark states along the first loop. -/
noncomputable def frame₁ : Fin 2 → ℝ → Space :=
  ![fun _ => !₂[0, 1, 0, 0],
    fun s => !₂[-(Real.sin (π / 4) : ℂ), 0, Real.cos (π / 4) * exp ((2 * π * s : ℝ) * I), 0]]

/-- The dark states along the second loop. -/
noncomputable def frame₂ : Fin 2 → ℝ → Space :=
  ![fun s => !₂[(-Real.sin (2 * π * s) : ℝ), (Real.cos (2 * π * s) : ℝ), 0, 0],
    fun s => !₂[(-(Real.sin (π / 4) * Real.cos (2 * π * s)) : ℝ),
      (-(Real.sin (π / 4) * Real.sin (2 * π * s)) : ℝ), (Real.cos (π / 4) : ℂ), 0]]

/-- The Hamiltonian `|3⟩⟨Ω| + |Ω⟩⟨3|`. -/
noncomputable def hamiltonian (Ω : ℝ → Space) (s : ℝ) : Observable Space :=
  ⟨rankOne ℂ excited (Ω s) + rankOne ℂ (Ω s) excited, by
    rw [selfAdjoint.mem_iff, star_add, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne, adjoint_rankOne, add_comm]⟩

/-- The projection onto the dark states of a frame. -/
noncomputable def darkProjection (v : Fin 2 → ℝ → Space) (s : ℝ) : Space →L[ℂ] Space :=
  ∑ i, rankOne ℂ (v i s) (v i s)

private theorem exp_mul_conj (t : ℝ) :
    (starRingEnd ℂ) (exp ((t : ℂ) * I)) * exp ((t : ℂ) * I) = 1 := by
  rw [conj_mul', norm_exp_ofReal_mul_I]
  norm_num

private theorem cos_sq_add_sin_sq' (t : ℝ) :
    (Real.cos t : ℂ) ^ 2 + (Real.sin t : ℂ) ^ 2 = 1 := by
  exact_mod_cast Real.cos_sq_add_sin_sq t

private theorem inner_four (a b c d a' b' c' d' : ℂ) :
    ⟪(!₂[a, b, c, d] : Space), !₂[a', b', c', d']⟫_ℂ
      = (starRingEnd ℂ) a * a' + (starRingEnd ℂ) b * b' + (starRingEnd ℂ) c * c'
        + (starRingEnd ℂ) d * d' := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, mul_comm]

private theorem contDiff_four {a b c d : ℝ → ℂ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (hc : ContDiff ℝ 2 c) (hd : ContDiff ℝ 2 d) :
    ContDiff ℝ 2 fun s => (!₂[a s, b s, c s, d s] : Space) := by
  refine contDiff_piLp' (p := 2) fun i => ?_
  fin_cases i
  exacts [ha, hb, hc, hd]

private theorem contDiff_phase : ContDiff ℝ 2 fun s : ℝ => exp ((2 * π * s : ℝ) * I) :=
  ((ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const).cexp

private theorem contDiff_cos' : ContDiff ℝ 2 fun s : ℝ => Real.cos (2 * π * s) :=
  Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)

private theorem contDiff_sin' : ContDiff ℝ 2 fun s : ℝ => Real.sin (2 * π * s) :=
  Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

private theorem contDiff_amplitude₁ : ContDiff ℝ 2 amplitude₁ :=
  contDiff_four contDiff_const contDiff_const (contDiff_const.mul contDiff_phase) contDiff_const

private theorem contDiff_amplitude₂ : ContDiff ℝ 2 amplitude₂ :=
  contDiff_four (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_cos'))
    (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_sin')) contDiff_const contDiff_const

private theorem contDiff_frame₁ (i : Fin 2) : ContDiff ℝ 2 (frame₁ i) := by
  fin_cases i
  · exact contDiff_const
  · exact contDiff_four contDiff_const contDiff_const (contDiff_const.mul contDiff_phase)
      contDiff_const

private theorem contDiff_frame₂ (i : Fin 2) : ContDiff ℝ 2 (frame₂ i) := by
  fin_cases i
  · exact contDiff_four (ofRealCLM.contDiff.comp contDiff_sin'.neg)
      (ofRealCLM.contDiff.comp contDiff_cos') contDiff_const contDiff_const
  · exact contDiff_four
      (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_cos').neg)
      (ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_sin').neg) contDiff_const
      contDiff_const

/-- What the dark states need to be a gapped level: with the excited state and the amplitudes they
form an orthonormal basis. -/
private structure IsDarkFrame (Ω : ℝ → Space) (v : Fin 2 → ℝ → Space) : Prop where
  basis : ∀ s, Orthonormal ℂ ![excited, Ω s, v 0 s, v 1 s]

private theorem isDarkFrame₁ : IsDarkFrame amplitude₁ frame₁ := by
  refine ⟨fun s => orthonormal_iff_ite.2 fun i j => ?_⟩
  have h1 := exp_mul_conj (2 * π * s)
  have h2 := cos_sq_add_sin_sq' (π / 4)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val, cons_val_zero,
      cons_val_one, excited, amplitude₁, frame₁, inner_four, map_zero, map_one, map_mul, map_neg,
      conj_ofReal,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, Fin.reduceEq, ↓reduceIte]
  · linear_combination h2 + (Real.sin (π / 4) : ℂ) ^ 2 * h1
  · linear_combination (Real.sin (π / 4) : ℂ) * (Real.cos (π / 4) : ℂ) * h1
  · linear_combination (Real.sin (π / 4) : ℂ) * (Real.cos (π / 4) : ℂ) * h1
  · linear_combination h2 + (Real.cos (π / 4) : ℂ) ^ 2 * h1

private theorem isDarkFrame₂ : IsDarkFrame amplitude₂ frame₂ := by
  refine ⟨fun s => orthonormal_iff_ite.2 fun i j => ?_⟩
  have h1 := cos_sq_add_sin_sq' (2 * π * s)
  have h2 := cos_sq_add_sin_sq' (π / 4)
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cons_val, cons_val_zero,
      cons_val_one, excited, amplitude₂, frame₂, inner_four, map_zero, map_one, map_mul, map_neg,
      conj_ofReal,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, Fin.reduceEq, ↓reduceIte,
      ofReal_mul, ofReal_neg]
  · linear_combination h2 + (Real.cos (π / 4) : ℂ) ^ 2 * h1
  · ring
  · linear_combination (-(Real.cos (π / 4) * Real.sin (π / 4) : ℂ)) * h1
  · ring
  · linear_combination h1
  · ring
  · linear_combination (-(Real.cos (π / 4) * Real.sin (π / 4) : ℂ)) * h1
  · ring
  · linear_combination h2 + (Real.sin (π / 4) : ℂ) ^ 2 * h1

private theorem isOrthonormalFrame {Ω : ℝ → Space} {v : Fin 2 → ℝ → Space} (h : IsDarkFrame Ω v)
    (hv : ∀ i, ContDiff ℝ 2 (v i)) : IsOrthonormalFrame (darkProjection v) v where
  contDiff i := (hv i).of_le one_le_two
  orthonormal s := by
    have h1 := (h.basis s).comp ![2, 3] (by decide)
    have e : (![excited, Ω s, v 0 s, v 1 s] ∘ ![2, 3]) = fun i => v i s := by
      funext i
      fin_cases i <;> rfl
    rwa [e] at h1
  proj_apply s x := by
    simp [darkProjection]

private theorem isGappedLevel {Ω : ℝ → Space} {v : Fin 2 → ℝ → Space} (h : IsDarkFrame Ω v)
    (hΩ : ContDiff ℝ 2 Ω) (hv : ∀ i, ContDiff ℝ 2 (v i)) :
    IsGappedLevel (hamiltonian Ω) (fun _ => 0) (darkProjection v) 1 where
  contDiff_K := ((contDiff_rankOne contDiff_const hΩ).add
    (contDiff_rankOne hΩ contDiff_const)).of_le one_le_two
  contDiff_E := contDiff_const
  contDiff_P := ContDiff.sum fun i _ => contDiff_rankOne (hv i) (hv i)
  gapped s := by
    have hb := orthonormal_iff_ite.1 (h.basis s)
    have heΩ : ⟪excited, excited⟫_ℂ = 1 ∧ ⟪Ω s, Ω s⟫_ℂ = 1 ∧ ⟪excited, Ω s⟫_ℂ = 0
        ∧ ⟪Ω s, excited⟫_ℂ = 0 := ⟨hb 0 0, hb 1 1, hb 0 1, hb 1 0⟩
    have hev : ∀ i, ⟪excited, v i s⟫_ℂ = 0 ∧ ⟪Ω s, v i s⟫_ℂ = 0 := by
      intro i
      fin_cases i
      exacts [⟨hb 0 2, hb 1 2⟩, ⟨hb 0 3, hb 1 3⟩]
    refine
      { selfAdjoint := (hamiltonian Ω s).2
        proj := (isOrthonormalFrame h hv).isStarProjection s
        eigen := ?_
        gap_pos := one_pos
        gap := fun x hx => ?_ }
    · ext1 x
      have h0 : (hamiltonian Ω s : Space →L[ℂ] Space) (darkProjection v s x) = 0 := by
        rw [(isOrthonormalFrame h hv).proj_apply, map_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hamiltonian, (hev i).1, (hev i).2]
      rw [mul_apply_eq_comp, h0, ofReal_zero, zero_smul, _root_.zero_apply]
    · -- the basis is complete: a vector without dark components lies in the span of the others
      set b := basisOfOrthonormalOfCardEqFinrank (h.basis s) (by simp) with hbdef
      have hbc : ⇑b = ![excited, Ω s, v 0 s, v 1 s] := by
        rw [hbdef, coe_basisOfOrthonormalOfCardEqFinrank]
      set o := b.toOrthonormalBasis (hbc ▸ h.basis s) with ho
      have hoc : ⇑o = ![excited, Ω s, v 0 s, v 1 s] := by
        rw [ho, Module.Basis.coe_toOrthonormalBasis, hbc]
      have hdark : ∀ i, ⟪v i s, x⟫_ℂ = 0 := fun i => by
        have h1 := congrArg (fun y => ⟪v i s, y⟫_ℂ) hx
        simp only [(isOrthonormalFrame h hv).proj_apply, inner_zero_right] at h1
        rwa [((isOrthonormalFrame h hv).orthonormal s).inner_right_fintype] at h1
      have hx' : x = ⟪excited, x⟫_ℂ • excited + ⟪Ω s, x⟫_ℂ • Ω s := by
        conv_lhs => rw [← o.sum_repr' x]
        simp [hoc, Fin.sum_univ_four, hdark]
      have hKx : (hamiltonian Ω s : Space →L[ℂ] Space) x
          = ⟪Ω s, x⟫_ℂ • excited + ⟪excited, x⟫_ℂ • Ω s := by
        simp [hamiltonian]
      have hnorm : ∀ α β : ℂ, ‖α • excited + β • Ω s‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 := by
        intro α β
        have he : ‖excited‖ = 1 := (h.basis s).norm_eq_one 0
        have hw : ‖Ω s‖ = 1 := (h.basis s).norm_eq_one 1
        rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℂ), norm_smul,
          norm_smul, he, hw]
        · ring
        · rw [inner_smul_left, inner_smul_right, heΩ.2.2.1, mul_zero, mul_zero]
      rw [ofReal_zero, zero_smul, sub_zero, one_mul]
      refine le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_)
      conv_lhs => rw [hx']
      rw [hKx, hnorm, hnorm, add_comm]

/-- **The dark states of the first loop are a gapped level** of the tripod Hamiltonian. -/
theorem isGappedLevel₁ :
    IsGappedLevel (hamiltonian amplitude₁) (fun _ => 0) (darkProjection frame₁) 1 :=
  isGappedLevel isDarkFrame₁ contDiff_amplitude₁ contDiff_frame₁

/-- **The dark states of the second loop are a gapped level** of the tripod Hamiltonian. -/
theorem isGappedLevel₂ :
    IsGappedLevel (hamiltonian amplitude₂) (fun _ => 0) (darkProjection frame₂) 1 :=
  isGappedLevel isDarkFrame₂ contDiff_amplitude₂ contDiff_frame₂

/-- Both loops are closed and start with the same Hamiltonian and the same dark states. -/
theorem loops_base :
    amplitude₁ 0 = amplitude₂ 0 ∧ amplitude₁ 1 = amplitude₁ 0 ∧ amplitude₂ 1 = amplitude₂ 0
      ∧ ∀ i, frame₁ i 0 = frame₂ i 0 ∧ frame₁ i 1 = frame₁ i 0 ∧ frame₂ i 1 = frame₂ i 0 := by
  have h1 : exp (2 * π * I) = 1 := exp_two_pi_mul_I
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · simp [amplitude₁, amplitude₂]
  · simp [amplitude₁, h1]
  · simp [amplitude₂]
  · fin_cases i <;> simp [frame₁, frame₂, h1]

private theorem hasDerivAt_four {a b c d : ℝ → ℂ} {a' b' c' d' : ℂ} {s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) (hc : HasDerivAt c c' s)
    (hd : HasDerivAt d d' s) :
    HasDerivAt (fun s => (!₂[a s, b s, c s, d s] : Space)) !₂[a', b', c', d'] s := by
  have e : ∀ x y z w : ℂ, (!₂[x, y, z, w] : Space)
      = x • !₂[1, 0, 0, 0] + y • !₂[0, 1, 0, 0] + z • !₂[0, 0, 1, 0] + w • !₂[0, 0, 0, 1] := by
    intro x y z w
    ext i
    fin_cases i <;> simp
  simp only [e (a _), e a']
  exact (((ha.smul_const _).add (hb.smul_const _)).add (hc.smul_const _)).add (hd.smul_const _)

/-- **The first loop** gives the diagonal matrix with the entries `1` and `exp(-2πi cos² θ)`,
here `-1`. -/
theorem holonomy₁ :
    holonomyMatrix (darkProjection frame₁) frame₁ 1 = !![1, 0; 0, -1] := by
  have h := isOrthonormalFrame isDarkFrame₁ contDiff_frame₁
  set G : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s => !![1, 0; 0, exp ((-(π * s) : ℝ) * I)] with hG
  have hc : (Real.cos (π / 4) : ℂ) ^ 2 = 1 / 2 := by
    have h2 : Real.cos (π / 4) ^ 2 = 1 / 2 := by
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [← ofReal_pow, h2]
    norm_num
  have hphase : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp ((2 * π * s : ℝ) * I))
      (exp ((2 * π * s : ℝ) * I) * (2 * π * I)) s := fun s => by
    have h1 := ((((hasDerivAt_id s).const_mul (2 * π)).ofReal_comp).mul_const I).cexp
    simpa using h1
  have hv0 : ∀ s, deriv (frame₁ 0) s = 0 := fun s => deriv_const _ _
  have hv1 : ∀ s, deriv (frame₁ 1) s
      = !₂[0, 0, Real.cos (π / 4) * (exp ((2 * π * s : ℝ) * I) * (2 * π * I)), 0] := fun s =>
    (hasDerivAt_four (hasDerivAt_const s _) (hasDerivAt_const s _) ((hphase s).const_mul _)
      (hasDerivAt_const s _)).deriv
  have e := h.eq_holonomyMatrix (G := G) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hG])
    (fun s => by
      have h1 := exp_mul_conj (-(π * s))
      rw [mul_comm] at h1
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hG, Matrix.mul_apply, Fin.sum_univ_two, -ofReal_neg, -ofReal_mul]
      exact h1)
    (fun s i j => by
      have h1 := exp_mul_conj (2 * π * s)
      have hd : HasDerivAt (fun s : ℝ => exp ((-(π * s) : ℝ) * I))
          (exp ((-(π * s) : ℝ) * I) * (-π * I)) s := by
        have h2 := (((((hasDerivAt_id s).const_mul π).neg).ofReal_comp).mul_const I).cexp
        simpa using h2
      fin_cases i <;> fin_cases j <;>
        simp only [hG, connectionMatrix, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
          of_apply, hv0, hv1, inner_zero_right, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          cons_val_zero, cons_val_one, cons_val', empty_val',
          cons_val_fin_one] <;>
        simp only [Fin.isValue, cons_val_zero, cons_val_one, frame₁, inner_four, map_zero,
          map_one, map_mul, map_neg,
          conj_ofReal, mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_zero]
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
      · refine hd.congr_deriv ?_
        simp only [ofReal_neg, ofReal_mul, ofReal_ofNat] at h1 ⊢
        linear_combination (2 * π * I * exp (-((π : ℂ) * s) * I)) * hc
          + (2 * π * I * exp (-((π : ℂ) * s) * I)) * (Real.cos (π / 4) : ℂ) ^ 2 * h1) 1
  rw [e, hG]
  simp [exp_neg_pi_mul_I]

/-- **The second loop** gives the rotation by the angle `2π sin θ = √2 π`. -/
theorem holonomy₂ :
    holonomyMatrix (darkProjection frame₂) frame₂ 1
      = !![(Real.cos (2 * π * Real.sin (π / 4)) : ℂ), Real.sin (2 * π * Real.sin (π / 4));
        -Real.sin (2 * π * Real.sin (π / 4)), Real.cos (2 * π * Real.sin (π / 4))] := by
  have h := isOrthonormalFrame isDarkFrame₂ contDiff_frame₂
  set b : ℝ := 2 * π * Real.sin (π / 4) with hb
  set G : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s =>
    !![(Real.cos (b * s) : ℂ), Real.sin (b * s); -Real.sin (b * s), Real.cos (b * s)] with hG
  have hb' : (b : ℂ) = 2 * π * Real.sin (π / 4) := by
    rw [hb]
    push_cast
    ring
  have ha : ∀ s : ℝ, HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) s := fun s => by
    simpa using (hasDerivAt_id s).const_mul (2 * π)
  have hv0 : ∀ s, deriv (frame₂ 0) s
      = !₂[((-(Real.cos (2 * π * s) * (2 * π)) : ℝ) : ℂ),
        ((-Real.sin (2 * π * s) * (2 * π) : ℝ) : ℂ), 0, 0] :=
    fun s => (hasDerivAt_four (ha s).sin.neg.ofReal_comp (ha s).cos.ofReal_comp
      (hasDerivAt_const s _) (hasDerivAt_const s _)).deriv
  have hv1 : ∀ s, deriv (frame₂ 1) s
      = !₂[((-(Real.sin (π / 4) * (-Real.sin (2 * π * s) * (2 * π))) : ℝ) : ℂ),
        ((-(Real.sin (π / 4) * (Real.cos (2 * π * s) * (2 * π))) : ℝ) : ℂ), 0, 0] := fun s =>
    (hasDerivAt_four ((ha s).cos.const_mul _).neg.ofReal_comp
      ((ha s).sin.const_mul _).neg.ofReal_comp (hasDerivAt_const s _)
      (hasDerivAt_const s _)).deriv
  have e := h.eq_holonomyMatrix (G := G) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hG])
    (fun s => by
      have h1 := cos_sq_add_sin_sq' (b * s)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [hG, Matrix.mul_apply, Fin.sum_univ_two, conj_ofReal, -ofReal_cos, -ofReal_sin,
          -ofReal_mul]
      · linear_combination h1
      · ring
      · ring
      · linear_combination h1)
    (fun s i j => by
      have h1 := cos_sq_add_sin_sq' (2 * π * s)
      have hbs : HasDerivAt (fun s : ℝ => b * s) b s := by
        simpa using (hasDerivAt_id s).const_mul b
      fin_cases i <;> fin_cases j <;>
        simp only [hG, connectionMatrix, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_two,
          of_apply, hv0, hv1, Fin.zero_eta, Fin.mk_one, Fin.isValue,
          cons_val_zero, cons_val_one, cons_val', empty_val', cons_val_fin_one] <;>
        simp only [Fin.isValue, cons_val_zero, cons_val_one, frame₂, inner_four,
          map_zero, conj_ofReal, mul_zero, add_zero]
      · refine hbs.cos.ofReal_comp.congr_deriv ?_
        simp only [ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_cos, ofReal_sin,
          ofReal_div] at h1 hb' ⊢
        rw [hb']
        linear_combination (2 * π * sin ((π : ℂ) / 4) * sin (2 * π * sin ((π : ℂ) / 4) * s)) * h1
      · refine hbs.sin.ofReal_comp.congr_deriv ?_
        simp only [ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_cos, ofReal_sin,
          ofReal_div] at h1 hb' ⊢
        rw [hb']
        linear_combination (-(2 * π * sin ((π : ℂ) / 4) * cos (2 * π * sin ((π : ℂ) / 4) * s))) * h1
      · refine hbs.sin.ofReal_comp.neg.congr_deriv ?_
        simp only [ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_cos, ofReal_sin,
          ofReal_div] at h1 hb' ⊢
        rw [hb']
        linear_combination (2 * π * sin ((π : ℂ) / 4) * cos (2 * π * sin ((π : ℂ) / 4) * s)) * h1
      · refine hbs.cos.ofReal_comp.congr_deriv ?_
        simp only [ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_cos, ofReal_sin,
          ofReal_div] at h1 hb' ⊢
        rw [hb']
        linear_combination (2 * π * sin ((π : ℂ) / 4) * sin (2 * π * sin ((π : ℂ) / 4) * s)) * h1) 1
  rw [e, hG]
  simp only [mul_one]

/-- **The holonomies of the two loops do not commute.** -/
theorem holonomy_not_commute :
    ¬Commute (holonomyMatrix (darkProjection frame₁) frame₁ 1)
      (holonomyMatrix (darkProjection frame₂) frame₂ 1) := by
  have hsin : Real.sin (2 * π * Real.sin (π / 4)) < 0 := by
    have h2 : 2 * π * Real.sin (π / 4) = √2 * π := by
      rw [Real.sin_pi_div_four]
      ring
    have h3 : 1 < √2 := by
      rw [Real.lt_sqrt zero_le_one]
      norm_num
    have h4 : √2 < 2 := by
      rw [Real.sqrt_lt' two_pos]
      norm_num
    have h5 : 0 < Real.sin (√2 * π - π) :=
      Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    rw [Real.sin_sub_pi] at h5
    rw [h2]
    linarith
  rw [holonomy₁, holonomy₂]
  intro hc
  have h := congrFun (congrFun hc.eq 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, one_mul, zero_mul, add_zero, zero_add, mul_neg, mul_one,
    mul_zero] at h
  have h0 := self_eq_neg.1 h
  exact hsin.ne (by exact_mod_cast h0)

end PhysicsMath.QuantumMechanics.AdiabaticTheorem.Tripod
