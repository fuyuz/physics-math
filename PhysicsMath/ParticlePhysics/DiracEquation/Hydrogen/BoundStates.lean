module

public import PhysicsMath.ParticlePhysics.DiracEquation.Hydrogen.Normalization

/-!
# The bound states of the Dirac atom

For an electron in the field of a point charge with `0 < ζ = Z α < 1`, every `n ≥ 1` and
`1 ≤ J ≤ n` (`J = |κ| = j + 1/2`, `n = n' + J`) the energy

`E(n, J) = M [1 + ζ²/(n - J + √(J² - ζ²))²]^{-1/2}`

has square integrable solutions of `(α·p + β M - ζ/r) u = E u`, with both signs of `κ` for `J < n`
(their number is counted in `Multiplicity.lean`). The energies increase strictly with `J` and with
`n`; the lowest one is `E(1, 1) = M √(1 - ζ²)`, which tends to `0` for
`ζ → 1`.

## Physical assumptions
The Dirac equation in the Coulomb field of a point charge (`Reduction.lean`). The charge of the
nucleus enters through `ζ`, an input. The motion and the size of the nucleus are neglected.

## Conventions
`ħ = c = 1`. The eigenvalue equation is asked for `x ≠ 0`; `WeakStates.lean` shows that the
states are eigenfunctions in the weak sense on the whole space.

## Main definitions
- `IsDiracAtomEigenfunction M ζ E u`: `u` is differentiable and `H u = E u` for `x ≠ 0`, and
  `|u|²` is integrable
- `diracAtomEnergy M ζ n J`: `E(n, J)`
- `diracAtomEigenspace M ζ E`: the vector space of these functions
- `minusState`, `plusState`: the states with `κ = -J` and `κ = +J`

## Main results
- `isDiracAtomEigenfunction_minusState`, `isDiracAtomEigenfunction_plusState`
- `diracAtomEnergy_lt_of_lt_J`, `diracAtomEnergy_lt_of_lt_n`, `diracAtomEnergy_one_one_le`
- `tendsto_diracAtomEnergy_one_one`

## What is not covered
That there are no further states: this needs that the spinor
harmonics are complete. `Uniqueness.lean` shows that the radial equations have no further
bound states. Also not covered: the finite size and the motion of the nucleus, the radiative
corrections, the scattering states, and `Z α ≥ 1`, where the point charge is not a good model.

## References
- W. Gordon, *Die Energieniveaus des Wasserstoffatoms nach der Diracschen Quantentheorie des
  Elektrons*, Z. Phys. 48, 11 (1928)
- C. G. Darwin, *The wave equations of the electron*, Proc. R. Soc. Lond. A 118, 654 (1928)
- A. Sommerfeld, *Zur Quantentheorie der Spektrallinien*, Ann. Phys. 356, 1 (1916)
-/

@[expose] public section

open MeasureTheory Set Complex Matrix Filter Module
open scoped Topology

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Mathematics
open PhysicsMath.Electromagnetism.Electrostatics (Space)

variable {M ζ E : ℝ}

/-- A square integrable eigenfunction of the Dirac atom: `u` is differentiable and
`(α·p + β M - ζ/r) u = E u` for `x ≠ 0`, and `∫ |u|² < ∞`. -/
structure IsDiracAtomEigenfunction (M ζ E : ℝ) (u : Space → SpinorIndex → ℂ) : Prop where
  /-- `u` is differentiable away from the nucleus. -/
  differentiable : ∀ y, y ≠ 0 → DifferentiableAt ℝ u y
  /-- The stationary Dirac equation away from the nucleus. -/
  equation : ∀ y, y ≠ 0 → diracCoulombHamiltonian M ζ u y = (E : ℂ) • u y
  /-- The probability density is integrable. -/
  integrable : Integrable (probabilityDensity u)

/-- The square integrable eigenfunctions of energy `E` form a vector space. -/
noncomputable def diracAtomEigenspace (M ζ E : ℝ) :
    Submodule ℂ (Space → SpinorIndex → ℂ) where
  carrier := {u | IsDiracAtomEigenfunction M ζ E u}
  zero_mem' := by
    refine ⟨fun _ _ => differentiableAt_const _, fun y _ => ?_, ?_⟩
    · have h : ∀ i, partialDeriv i (0 : Space → SpinorIndex → ℂ) y = 0 := fun i =>
        partialDeriv_const i 0 y
      simp [diracCoulombHamiltonian, h]
    · have h : probabilityDensity 0 = 0 := by
        funext y
        simp [probabilityDensity]
      rw [h]
      exact integrable_zero _ _ _
  add_mem' := by
    intro u v hu hv
    refine ⟨fun y hy => (hu.differentiable y hy).add (hv.differentiable y hy), fun y hy => ?_, ?_⟩
    · rw [diracCoulombHamiltonian_add (hu.differentiable y hy) (hv.differentiable y hy),
        hu.equation y hy, hv.equation y hy, Pi.add_apply, smul_add]
    · refine ((hu.integrable.add hv.integrable).const_mul 2).mono' ?_
        (Eventually.of_forall fun y => ?_)
      · have hc : ContinuousOn (u + v) {0}ᶜ := fun y hy =>
          ((hu.differentiable y hy).add (hv.differentiable y hy)).continuousAt.continuousWithinAt
        have h : ContinuousOn (probabilityDensity (u + v)) {0}ᶜ :=
          continuousOn_finsetSum _ fun a _ => continuous_normSq.comp_continuousOn
            ((continuous_apply a).comp_continuousOn hc)
        have h' := h.aestronglyMeasurable (μ := volume) (measurableSet_singleton _).compl
        rwa [restrict_compl_singleton] at h'
      · simp only [probabilityDensity, Pi.add_apply]
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => normSq_nonneg _),
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        have h := normSq_nonneg (u y a - v y a)
        rw [normSq_sub] at h
        rw [normSq_add]
        linarith
  smul_mem' := by
    intro c u hu
    refine ⟨fun y hy => (hu.differentiable y hy).const_smul c, fun y hy => ?_, ?_⟩
    · rw [diracCoulombHamiltonian_const_smul (hu.differentiable y hy), hu.equation y hy,
        Pi.smul_apply, smul_comm]
    · have h : probabilityDensity (c • u) = fun y => normSq c * probabilityDensity u y := by
        funext y
        simp only [probabilityDensity, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
      rw [h]
      exact hu.integrable.const_mul _

/-- **Sommerfeld's formula** for the energy of the states with principal quantum number `n` and
`J = j + 1/2`. -/
noncomputable def diracAtomEnergy (M ζ : ℝ) (n J : ℕ) : ℝ :=
  sommerfeldEnergy M ζ (n - J + √((J : ℝ) ^ 2 - ζ ^ 2))

/-! ### The states from solutions of the radial equations -/

theorem isDiracAtomEigenfunction_minusWave {l : ℕ} {p : SpinorPoly} (hp : IsSpinorHarmonic l p)
    {G F : ℝ → ℝ} (h : IsDiracRadialSolution M ζ E (-(l + 1 : ℝ)) G F)
    (hi : IntegrableOn (fun r => G r ^ 2 + F r ^ 2) (Ioi 0)) :
    IsDiracAtomEigenfunction M ζ E (minusWave l p G F) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_,
    integrable_probabilityDensity_minusWave hp.isHomogeneous hi⟩
  · exact differentiableAt_minusWave hy (h _ (radius_pos hy)).1 (h _ (radius_pos hy)).2
  · have h1 := hamiltonian_minusWave_eq (M := M) (ζ := ζ) (E := E) hp hy
      (h _ (radius_pos hy)).1 (h _ (radius_pos hy)).2
    simp only [sub_self, neg_zero, zero_div, ofReal_zero, mul_zero, zero_smul] at h1
    rw [← sub_eq_zero, h1]
    funext c
    rcases c with c | c <;> rfl

theorem isDiracAtomEigenfunction_plusWave {l : ℕ} {p : SpinorPoly} (hp : IsSpinorHarmonic l p)
    {G F : ℝ → ℝ} (h : IsDiracRadialSolution M ζ E (l + 1 : ℝ) G F)
    (hi : IntegrableOn (fun r => G r ^ 2 + F r ^ 2) (Ioi 0)) :
    IsDiracAtomEigenfunction M ζ E (plusWave l p G F) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_,
    integrable_probabilityDensity_plusWave hp.isHomogeneous hi⟩
  · exact differentiableAt_plusWave hy (h _ (radius_pos hy)).1 (h _ (radius_pos hy)).2
  · have h1 := hamiltonian_plusWave_eq (M := M) (ζ := ζ) (E := E) hp hy
      (h _ (radius_pos hy)).1 (h _ (radius_pos hy)).2
    simp only [sub_self, neg_zero, zero_div, ofReal_zero, mul_zero, zero_smul] at h1
    rw [← sub_eq_zero, h1]
    funext c
    rcases c with c | c <;> rfl

/-- The state with `κ = -J`, principal quantum number `n` and angular part `p` of degree
`J - 1`. -/
noncomputable def minusState (M ζ : ℝ) (n J : ℕ) (p : SpinorPoly) : Space → SpinorIndex → ℂ :=
  minusWave (J - 1) p (radialG M ζ (-J) (n - J)) (radialF M ζ (-J) (n - J))

/-- The state with `κ = +J`; it is zero for `J = n`. -/
noncomputable def plusState (M ζ : ℝ) (n J : ℕ) (p : SpinorPoly) : Space → SpinorIndex → ℂ :=
  plusWave (J - 1) p (radialG M ζ J (n - J)) (radialF M ζ J (n - J))

section States

variable {n J : ℕ}

theorem lt_abs_of_one_le (hζ : ζ < 1) (hJ : 1 ≤ J) :
    ζ < |(J : ℝ)| ∧ ζ < |(-J : ℝ)| := by
  have h : ζ < (J : ℝ) := hζ.trans_le (by exact_mod_cast hJ)
  rw [abs_neg, Nat.abs_cast]
  exact ⟨h, h⟩

private theorem radialEnergy_eq (hJn : J ≤ n) {κ : ℝ} (hκ : κ ^ 2 = (J : ℝ) ^ 2) :
    radialEnergy M ζ κ (n - J) = diracAtomEnergy M ζ n J := by
  rw [radialEnergy, diracAtomEnergy, diracExponent, hκ, Nat.cast_sub hJn]

theorem isDiracAtomEigenfunction_minusState (hM : 0 < M) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (hJ : 1 ≤ J) (hJn : J ≤ n) {p : SpinorPoly} (hp : IsSpinorHarmonic (J - 1) p) :
    IsDiracAtomEigenfunction M ζ (diracAtomEnergy M ζ n J) (minusState M ζ n J p) := by
  have h := (lt_abs_of_one_le hζ1 hJ).2
  have hl : (((J - 1 : ℕ) : ℝ) + 1) = J := by
    rw [Nat.cast_sub hJ, Nat.cast_one, sub_add_cancel]
  rw [← radialEnergy_eq hJn (neg_sq (J : ℝ))]
  refine isDiracAtomEigenfunction_minusWave hp ?_ (integrableOn_sq_radial hM hζ h)
  rw [hl]
  exact isDiracRadialSolution_radial hM hζ h _

theorem isDiracAtomEigenfunction_plusState (hM : 0 < M) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (hJ : 1 ≤ J) (hJn : J ≤ n) {p : SpinorPoly} (hp : IsSpinorHarmonic (J - 1) p) :
    IsDiracAtomEigenfunction M ζ (diracAtomEnergy M ζ n J) (plusState M ζ n J p) := by
  have h := (lt_abs_of_one_le hζ1 hJ).1
  have hl : (((J - 1 : ℕ) : ℝ) + 1) = J := by
    rw [Nat.cast_sub hJ, Nat.cast_one, sub_add_cancel]
  rw [← radialEnergy_eq hJn rfl]
  refine isDiracAtomEigenfunction_plusWave hp ?_ (integrableOn_sq_radial hM hζ h)
  rw [hl]
  exact isDiracRadialSolution_radial hM hζ h _

end States

/-! ### The order of the energies -/

private theorem sommerfeldEnergy_strictMono (hM : 0 < M) (hζ : ζ ≠ 0) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) : sommerfeldEnergy M ζ a < sommerfeldEnergy M ζ b := by
  have h1 : ζ ^ 2 / b ^ 2 < ζ ^ 2 / a ^ 2 :=
    div_lt_div_of_pos_left (by positivity) (pow_pos ha 2)
      (pow_lt_pow_left₀ hab ha.le two_ne_zero)
  exact div_lt_div_of_pos_left hM (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_lt_sqrt (by positivity) (by linarith))

private theorem sq_sub_pos {J : ℕ} (hζ : 0 ≤ ζ) (hζ1 : ζ < 1) (hJ : 1 ≤ J) :
    0 < (J : ℝ) ^ 2 - ζ ^ 2 :=
  sq_sub_sq_pos hζ (lt_abs_of_one_le hζ1 hJ).1

private theorem index_pos {n J : ℕ} (hζ : 0 ≤ ζ) (hζ1 : ζ < 1) (hJ : 1 ≤ J) (hJn : J ≤ n) :
    0 < (n : ℝ) - J + √((J : ℝ) ^ 2 - ζ ^ 2) :=
  add_pos_of_nonneg_of_pos (sub_nonneg.2 (by exact_mod_cast hJn))
    (Real.sqrt_pos.2 (sq_sub_pos hζ hζ1 hJ))

theorem diracAtomEnergy_pos (hM : 0 < M) (n J : ℕ) : 0 < diracAtomEnergy M ζ n J :=
  sommerfeldEnergy_pos hM

/-- **The energies increase with `n`** for fixed `J`. -/
theorem diracAtomEnergy_lt_of_lt_n (hM : 0 < M) (hζ : 0 < ζ) (hζ1 : ζ < 1) {n m J : ℕ}
    (hJ : 1 ≤ J) (hJn : J ≤ n) (hnm : n < m) :
    diracAtomEnergy M ζ n J < diracAtomEnergy M ζ m J := by
  refine sommerfeldEnergy_strictMono hM hζ.ne' (index_pos hζ.le hζ1 hJ hJn) ?_
  have : (n : ℝ) < m := by exact_mod_cast hnm
  linarith

private theorem index_lt_succ {J : ℕ} (hζ : 0 < ζ) (hζ1 : ζ < 1) (hJ : 1 ≤ J) :
    √((J : ℝ) ^ 2 - ζ ^ 2) + 1 < √(((J + 1 : ℕ) : ℝ) ^ 2 - ζ ^ 2) := by
  have h0 := sq_sub_pos hζ.le hζ1 hJ
  have h1 : √((J : ℝ) ^ 2 - ζ ^ 2) < J := by
    rw [Real.sqrt_lt' (by exact_mod_cast hJ)]
    exact sub_lt_self _ (pow_pos hζ 2)
  apply Real.lt_sqrt_of_sq_lt
  rw [add_sq, Real.sq_sqrt h0.le, Nat.cast_add, Nat.cast_one]
  nlinarith

/-- **The energies increase with `J`** for fixed `n`. -/
theorem diracAtomEnergy_lt_of_lt_J (hM : 0 < M) (hζ : 0 < ζ) (hζ1 : ζ < 1) {n J K : ℕ}
    (hJ : 1 ≤ J) (hJK : J < K) (hKn : K ≤ n) :
    diracAtomEnergy M ζ n J < diracAtomEnergy M ζ n K := by
  have hmono : StrictMonoOn (fun K : ℕ => √((K : ℝ) ^ 2 - ζ ^ 2) - K) (Ici 1) := by
    refine strictMonoOn_of_lt_add_one ordConnected_Ici fun K _ hK _ => ?_
    have h := index_lt_succ hζ hζ1 (mem_Ici.1 hK)
    push_cast at h ⊢
    linarith
  have h := hmono (mem_Ici.2 hJ) (mem_Ici.2 (hJ.trans hJK.le)) hJK
  refine sommerfeldEnergy_strictMono hM hζ.ne' (index_pos hζ.le hζ1 hJ (hJK.le.trans hKn)) ?_
  simp only at h
  linarith

/-- **The ground state** `E(1, 1) = M √(1 - ζ²)`. -/
theorem diracAtomEnergy_one_one (hζ : ζ ^ 2 < 1) :
    diracAtomEnergy M ζ 1 1 = M * √(1 - ζ ^ 2) := by
  have h : 0 < 1 - ζ ^ 2 := sub_pos.2 hζ
  rw [diracAtomEnergy, Nat.cast_one, sub_self, zero_add, one_pow,
    sommerfeldEnergy_eq (Real.sqrt_pos.2 h), Real.sq_sqrt h.le, sub_add_cancel, Real.sqrt_one,
    div_one]

/-- `E(1, 1)` is the lowest of the energies `E(n, J)`. -/
theorem diracAtomEnergy_one_one_le (hM : 0 < M) (hζ : 0 < ζ) (hζ1 : ζ < 1) {n J : ℕ}
    (hJ : 1 ≤ J) (hJn : J ≤ n) : diracAtomEnergy M ζ 1 1 ≤ diracAtomEnergy M ζ n J := by
  have h1 : diracAtomEnergy M ζ 1 1 ≤ diracAtomEnergy M ζ J J := by
    have h : ∀ K : ℕ, diracAtomEnergy M ζ K K = sommerfeldEnergy M ζ √((K : ℝ) ^ 2 - ζ ^ 2) :=
      fun K => by rw [diracAtomEnergy, sub_self, zero_add]
    rw [h, h]
    rcases hJ.eq_or_lt with rfl | hJ'
    · exact le_rfl
    refine (sommerfeldEnergy_strictMono hM hζ.ne'
      (Real.sqrt_pos.2 (sq_sub_pos hζ.le hζ1 le_rfl))
      (Real.sqrt_lt_sqrt (sq_sub_pos hζ.le hζ1 le_rfl).le ?_)).le
    have : ((1 : ℕ) : ℝ) < J := by exact_mod_cast hJ'
    exact sub_lt_sub_right (pow_lt_pow_left₀ this (Nat.cast_nonneg _) two_ne_zero) _
  rcases hJn.eq_or_lt with rfl | hJn'
  · exact h1
  exact h1.trans (diracAtomEnergy_lt_of_lt_n hM hζ hζ1 hJ le_rfl hJn').le

/-- **The ground state energy tends to `0` for `ζ → 1`**: beyond `Z α = 1`, that is `Z ≈ 137`, the
point charge has no such ground state. -/
theorem tendsto_diracAtomEnergy_one_one (M : ℝ) :
    Tendsto (fun ζ => diracAtomEnergy M ζ 1 1) (𝓝[<] 1) (𝓝 0) := by
  have h : Tendsto (fun ζ : ℝ => M * √(1 - ζ ^ 2)) (𝓝[<] 1) (𝓝 (M * √(1 - 1 ^ 2))) :=
    ((by fun_prop : Continuous fun ζ : ℝ => M * √(1 - ζ ^ 2)).tendsto 1).mono_left
      nhdsWithin_le_nhds
  rw [one_pow, sub_self, Real.sqrt_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (-1 : ℝ) < 1 by norm_num)] with ζ hζ
  exact (diracAtomEnergy_one_one ((sq_lt_one_iff_abs_lt_one ζ).2 (abs_lt.2 hζ))).symm

end PhysicsMath.ParticlePhysics.DiracEquation
