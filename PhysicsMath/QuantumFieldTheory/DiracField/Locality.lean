module

public import PhysicsMath.Mathematics.Anticommute
public import PhysicsMath.QuantumFieldTheory.DiracField.Solution
public import PhysicsMath.QuantumFieldTheory.FreeField.Locality

/-!
# Locality of the Dirac field

The anticommutator `{ψ(t, f), ψ(s, g)†}` is `∫ f(x)† u(t - s, x) dx`, where `u` is the solution of
the Dirac equation with the initial data `g`. By the finite speed of propagation it vanishes if
the supports of `f` at the time `t` and of `g` at the time `s` are spacelike separated. So the
fields in spacelike separated regions anticommute, and products of an even number of them commute.
The fields themselves anticommute rather than commute, so they are not observables.

## Physical assumptions
- The free Dirac field as defined in `Field.lean`.

## Main results
- `inner_evolution_testState`: `⟪e^{iht} f̂, e^{ihs} ĝ⟫ = ∫ f† u(t - s, ·)`
- `anticomm_diracField_star_of_spacelike`: **locality**
- `commute_diracField_mul_of_spacelike`: even products commute

## References
- P. Jordan, E. Wigner, *Über das Paulische Äquivalenzverbot*, Z. Phys. **47**, 631 (1928)
- R. Haag, D. Kastler, *An algebraic approach to quantum field theory*, J. Math. Phys. **5**, 848
  (1964)
-/

@[expose] public noncomputable section

open MeasureTheory Set Matrix SchwartzMap FourierTransform
open PhysicsMath.Mathematics PhysicsMath.QuantumFieldTheory.FreeField
open scoped InnerProductSpace ComplexConjugate Real Distributions

namespace PhysicsMath.QuantumFieldTheory.DiracField

variable {m : Type} [Fintype m] [DecidableEq m]
  {α : Fin 3 → Matrix m m ℂ} {β : Matrix m m ℂ} {M : ℝ}

/-- `⟪e^{iht} f̂, e^{ihs} ĝ⟫ = ∫ f(x)† u(t - s, x) dx` with the solution `u` of the Dirac
equation with the initial data `g`. -/
theorem inner_evolution_testState (h : IsHermitianDirac α β) (hM : 0 < M) (t s : ℝ)
    (f g : SpinorTest m) :
    ⟪mulFamily (evolution α β M t) (testState f),
        mulFamily (evolution α β M s) (testState g)⟫_ℂ
      = ∫ x, ⟪f x, diracSolution α β M g (t - s) x⟫_ℂ := by
  have hE := isBddContinuous_evolution (α := α) (β := β) h hM
  set v : Space 3 → Spinor m := fun ξ =>
    evolution α β M (s - t) ξ (𝓕 (spinorSchwartz g) ξ) with hv
  have hvi : Integrable v := by
    refine ((𝓕 (spinorSchwartz g)).integrable.norm.const_mul 3).mono'
      ((hE (s - t)).continuous.clm_apply (𝓕 (spinorSchwartz g)).continuous).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    exact (evolution α β M (s - t) ξ).le_of_opNorm_le (norm_evolution_le h hM _ _) _
  -- the left side in momentum space
  have h1 : ⟪mulFamily (evolution α β M t) (testState f),
        mulFamily (evolution α β M s) (testState g)⟫_ℂ
      = ∫ ξ, ⟪𝓕 (spinorSchwartz f) ξ, v ξ⟫_ℂ := by
    have h2 : mulFamily (evolution α β M s) (testState g)
        = mulFamily (evolution α β M t)
          (mulFamily (evolution α β M (s - t)) (testState g)) := by
      rw [← mul_apply_eq_comp, ← mulFamily_mul (hE t) (hE (s - t))]
      congr 2
      funext ξ
      rw [← evolution_add h hM, add_sub_cancel]
    rw [h2, ← evolutionEquiv_apply h hM t, ← evolutionEquiv_apply h hM t,
      LinearIsometryEquiv.inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [testState_ae f, testState_ae g,
      mulFamily_ae (hE (s - t)) (testState g)] with ξ h3 h4 h5
    rw [h3, h5, h4]
  -- Fubini
  have hi : Integrable (fun p : Space 3 × Space 3 =>
      ⟪f p.1, (𝐞 ⟪p.2, p.1⟫_ℝ : ℂ) • v p.2⟫_ℂ) (volume.prod volume) := by
    have hfi : Integrable (fun x => f x) := (spinorSchwartz f).integrable
    have hc : Continuous fun p : Space 3 × Space 3 => (𝐞 ⟪p.2, p.1⟫_ℝ : ℂ) :=
      continuous_subtypeVal.comp
        (Real.continuous_fourierChar.comp (continuous_snd.inner continuous_fst))
    refine (hfi.norm.mul_prod hvi.norm).mono' ?_ (ae_of_all _ fun p => ?_)
    · exact (f.continuous.comp continuous_fst).aestronglyMeasurable.inner
        (hc.aestronglyMeasurable.smul hvi.aestronglyMeasurable.comp_snd)
    · refine (norm_inner_le_norm _ _).trans_eq ?_
      rw [norm_smul, Circle.norm_coe, one_mul]
  have h6 : ∀ x, ⟪f x, diracSolution α β M g (t - s) x⟫_ℂ
      = ∫ ξ, ⟪f x, (𝐞 ⟪ξ, x⟫_ℝ : ℂ) • v ξ⟫_ℂ := by
    intro x
    have h7 : Integrable fun ξ => (𝐞 ⟪ξ, x⟫_ℝ : ℂ) • v ξ :=
      hvi.bdd_smul (1 : ℝ) (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const))).aestronglyMeasurable
        (ae_of_all _ fun ξ => (Circle.norm_coe _).le)
    rw [integral_inner h7, diracSolution, neg_sub]
  rw [h1, integral_congr_ae (ae_of_all _ h6), integral_integral_swap hi]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  have h8 : 𝓕 (spinorSchwartz f) ξ = ∫ x, (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) • f x := by
    rw [fourier_coe, Real.fourier_eq]
    rfl
  have h9 : Integrable fun x => (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) • f x :=
    (spinorSchwartz f).integrable.bdd_smul (1 : ℝ)
      (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
        (continuous_id.inner continuous_const).neg)).aestronglyMeasurable
      (ae_of_all _ fun x => (Circle.norm_coe _).le)
  change ⟪𝓕 (spinorSchwartz f) ξ, v ξ⟫_ℂ = ∫ x, ⟪f x, (𝐞 ⟪ξ, x⟫_ℝ : ℂ) • v ξ⟫_ℂ
  rw [h8, ← inner_conj_symm, ← integral_inner h9, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have h10 : conj (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) = (𝐞 ⟪ξ, x⟫_ℝ : ℂ) := by
    rw [← Circle.coe_inv_eq_conj, AddChar.map_neg_eq_inv, inv_inv, real_inner_comm]
  beta_reduce
  rw [inner_conj_symm, inner_smul_left, inner_smul_right, h10]

/-- **Locality**: the anticommutator of the field and its adjoint vanishes if the supports of `f`
at the time `t` and of `g` at the time `s` are spacelike separated. -/
theorem anticomm_diracField_star_of_spacelike (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m)
    (h : IsHermitianDirac α β) (hM : 0 < M) {t s : ℝ} {f g : SpinorTest m}
    (hs : Spacelike t s (tsupport f) (tsupport g)) :
    diracField κ α β M t f * star (diracField κ α β M s g)
      + star (diracField κ α β M s g) * diracField κ α β M t f = 0 := by
  have h0 : ∀ x, ⟪f x, diracSolution α β M g (t - s) x⟫_ℂ = 0 := by
    intro x
    rcases eq_or_ne (f x) 0 with hx | hx
    · rw [hx, inner_zero_left]
    rw [diracSolution_eq_zero_of_spacelike h hM g fun y hy =>
      hs x (subset_tsupport _ hx) y hy, inner_zero_right]
  rw [anticomm_diracField_star, inner_evolution_testState h hM]
  simp only [h0, integral_zero, zero_smul]

/-- `x` is the field or its adjoint at the time `t`, smeared over the region `A` of space. -/
def IsFieldIn (κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m) (α : Fin 3 → Matrix m m ℂ)
    (β : Matrix m m ℂ) (M t : ℝ) (A : Set (Space 3))
    (x : States κ α β M →L[ℂ] States κ α β M) : Prop :=
  ∃ f : SpinorTest m, tsupport f ⊆ A ∧
    (x = diracField κ α β M t f ∨ x = star (diracField κ α β M t f))

/-- Fields and adjoint fields in spacelike separated regions anticommute. -/
theorem anticomm_of_isFieldIn {κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m} (h : IsHermitianDirac α β)
    (hM : 0 < M) {t s : ℝ} {A B : Set (Space 3)} (hs : Spacelike t s A B)
    {x y : States κ α β M →L[ℂ] States κ α β M} (hx : IsFieldIn κ α β M t A x)
    (hy : IsFieldIn κ α β M s B y) : x * y + y * x = 0 := by
  obtain ⟨f, hf, hx⟩ := hx
  obtain ⟨g, hg, hy⟩ := hy
  have h1 : Spacelike t s (tsupport f) (tsupport g) := fun a ha b hb => hs a (hf ha) b (hg hb)
  have h2 : Spacelike s t (tsupport g) (tsupport f) := fun b hb a ha => by
    rw [abs_sub_comm, norm_sub_rev]
    exact h1 a ha b hb
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact anticomm_diracField κ t s f g
  · exact anticomm_diracField_star_of_spacelike κ h hM h1
  · rw [add_comm]
    exact anticomm_diracField_star_of_spacelike κ h hM h2
  · have := congrArg star (anticomm_diracField κ (α := α) (β := β) (M := M) s t g f)
    rwa [star_add, star_mul, star_mul, star_zero] at this

/-- **Locality of even products**: products of two fields or adjoint fields in spacelike separated
regions commute. -/
theorem commute_diracField_mul_of_spacelike {κ : Solutions m ≃ₗᵢ⋆[ℂ] Solutions m}
    (h : IsHermitianDirac α β) (hM : 0 < M) {t s : ℝ} {A B : Set (Space 3)}
    (hs : Spacelike t s A B) {x₁ x₂ y₁ y₂ : States κ α β M →L[ℂ] States κ α β M}
    (h₁ : IsFieldIn κ α β M t A x₁) (h₂ : IsFieldIn κ α β M t A x₂)
    (k₁ : IsFieldIn κ α β M s B y₁) (k₂ : IsFieldIn κ α β M s B y₂) :
    Commute (x₁ * x₂) (y₁ * y₂) :=
  commute_mul_mul_of_anticommute (anticomm_of_isFieldIn h hM hs h₁ k₁)
    (anticomm_of_isFieldIn h hM hs h₁ k₂) (anticomm_of_isFieldIn h hM hs h₂ k₁)
    (anticomm_of_isFieldIn h hM hs h₂ k₂)

end PhysicsMath.QuantumFieldTheory.DiracField
