module

public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.StatisticalMechanics.HardSpheres.Liouville

/-!
# Marginals

For `N = s + m` spheres the state splits into the state `a` of the first `s` spheres and the state
`b` of the other `m`. The density of the first `s` spheres is

`f⁽ˢ⁾(a) = ∫ 1_D(a, b) f(a, b) db`,

where `D = phaseSpace ε N` consists of the states without overlap. If the spheres are
indistinguishable, that is, `f` is symmetric under their exchange, this is the density of any `s`
of them. It is normalized, symmetric, and `f⁽ˢ⁾` is obtained from `f⁽ˢ⁺¹⁾` by integrating over the
last sphere.

## Physical assumptions
Those of `Postulates.lean` (`IsHardSphereMotion`).

## Main definitions
- `joinStates h a b`: the state of `N = s + m` spheres
- `firstStates h z`: the state of the first `s` spheres
- `marginal ε h f`: the density of the first `s` spheres

## Main results
- `integral_mul_marginal`: `∫ φ f⁽ˢ⁾ = ∫_D φ(first s) f`
- `integrable_marginal`, `integral_marginal`: integrability and normalization
- `marginal_ae_eq_integral_marginal`: `f⁽ˢ⁾ = ∫ f⁽ˢ⁺¹⁾`
- `ae_marginal_comp_perm`: symmetry

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
- I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and
  short-range potentials*, arXiv:1208.5753
-/

@[expose] public section

open MeasureTheory Set Filter

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {N s m : ℕ} {ε : ℝ} {f φ : State N → ℝ}

/-! ## Splitting the state -/

/-- The state of `N = s + m` spheres, of which the first `s` have the state `a` and the others the
state `b`. -/
def joinStates (h : s + m = N) (a : State s) (b : State m) : State N :=
  fun k => Fin.append a b (Fin.cast h.symm k)

/-- The state of the first `s` spheres. -/
def firstStates (h : s + m = N) (z : State N) : State s :=
  fun i => z (Fin.cast h (Fin.castAdd m i))

@[simp] theorem joinStates_first (h : s + m = N) (a : State s) (b : State m) (i : Fin s) :
    joinStates h a b (Fin.cast h (Fin.castAdd m i)) = a i := by
  simp [joinStates]

@[simp] theorem joinStates_rest (h : s + m = N) (a : State s) (b : State m) (j : Fin m) :
    joinStates h a b (Fin.cast h (Fin.natAdd s j)) = b j := by
  simp [joinStates]

@[simp] theorem firstStates_joinStates (h : s + m = N) (a : State s) (b : State m) :
    firstStates h (joinStates h a b) = a :=
  funext fun i => joinStates_first h a b i

theorem measurable_firstStates (h : s + m = N) : Measurable (firstStates h) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

/-- Splitting the spheres as a measurable equivalence. -/
def joinEquiv (h : s + m = N) : State s × State m ≃ᵐ State N :=
  (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin s ⊕ Fin m => Particle).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin N => Particle)
      (finSumFinEquiv.trans (finCongr h)))

@[simp] theorem coe_joinEquiv (h : s + m = N) :
    (joinEquiv h : State s × State m → State N) = fun p => joinStates h p.1 p.2 := by
  funext p k
  set e : Fin s ⊕ Fin m ≃ Fin N := finSumFinEquiv.trans (finCongr h) with he
  obtain ⟨x, rfl⟩ := e.surjective k
  rw [joinEquiv, ← he, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
    Equiv.piCongrLeft_apply_apply, MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  rcases x with x | x <;> simp [he, joinStates, Equiv.sumPiEquivProdPi_symm_apply]

/-- Splitting the spheres preserves the phase space volume. -/
theorem measurePreserving_joinEquiv (h : s + m = N) :
    MeasurePreserving (joinEquiv h) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin N => Particle) _).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin s ⊕ Fin m => Particle))

theorem measurePreserving_joinStates (h : s + m = N) :
    MeasurePreserving (fun p : State s × State m => joinStates h p.1 p.2) volume volume :=
  coe_joinEquiv h ▸ measurePreserving_joinEquiv h

theorem measurable_joinStates (h : s + m = N) :
    Measurable fun p : State s × State m => joinStates h p.1 p.2 :=
  (measurePreserving_joinStates h).measurable

/-! ## Marginals -/

/-- **The density of the first `s` spheres**: the density `f` of all spheres, on the states
without overlap, integrated over the states of the other spheres. -/
noncomputable def marginal (ε : ℝ) (h : s + m = N) (f : State N → ℝ) (a : State s) : ℝ :=
  ∫ b : State m, (phaseSpace ε N).indicator f (joinStates h a b)

private theorem integrable_indicator_joinStates (h : s + m = N)
    (hf : IntegrableOn f (phaseSpace ε N)) :
    Integrable (fun p : State s × State m =>
      (phaseSpace ε N).indicator f (joinStates h p.1 p.2)) (volume.prod volume) := by
  have h1 := (measurePreserving_joinStates h).integrable_comp_of_integrable
    (hf.integrable_indicator (measurableSet_phaseSpace ε N))
  rwa [Measure.volume_eq_prod] at h1

theorem integrable_marginal (h : s + m = N) (hf : IntegrableOn f (phaseSpace ε N)) :
    Integrable (marginal ε h f) :=
  (integrable_indicator_joinStates h hf).integral_prod_left

theorem marginal_nonneg (h : s + m = N) (hf : ∀ z, 0 ≤ f z) (a : State s) :
    0 ≤ marginal ε h f a :=
  integral_nonneg fun _ => indicator_nonneg (fun z _ => hf z) _

/-- **Integrals against a marginal** are integrals over all spheres. -/
theorem integral_mul_marginal (h : s + m = N) (hf : IntegrableOn f (phaseSpace ε N))
    {ψ : State s → ℝ} (hψ : Measurable ψ) {C : ℝ} (hC : ∀ a, |ψ a| ≤ C) :
    ∫ a, ψ a * marginal ε h f a = ∫ z in phaseSpace ε N, ψ (firstStates h z) * f z := by
  have hint : Integrable (fun p : State s × State m =>
      ψ p.1 * (phaseSpace ε N).indicator f (joinStates h p.1 p.2)) (volume.prod volume) :=
    (integrable_indicator_joinStates h hf).bdd_mul (c := C)
      (hψ.comp measurable_fst).aestronglyMeasurable (Eventually.of_forall fun p => hC p.1)
  have e : ∀ a, ψ a * marginal ε h f a
      = ∫ b, ψ a * (phaseSpace ε N).indicator f (joinStates h a b) := fun a =>
    (integral_const_mul _ _).symm
  rw [integral_congr_ae (Eventually.of_forall e), integral_integral hint,
    ← integral_indicator (measurableSet_phaseSpace ε N), ← Measure.volume_eq_prod]
  rw [← (measurePreserving_joinEquiv h).integral_comp', coe_joinEquiv]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  classical
  simp only [indicator_apply, firstStates_joinStates]
  split
  exacts [rfl, mul_zero _]

/-- **Normalization**: all marginals have the integral of `f`. -/
theorem integral_marginal (h : s + m = N) (hf : IntegrableOn f (phaseSpace ε N)) :
    ∫ a, marginal ε h f a = ∫ z in phaseSpace ε N, f z := by
  simpa using integral_mul_marginal h hf (ψ := fun _ => 1) measurable_const (C := 1) (by simp)

/-- A marginal vanishes where the first spheres overlap. -/
theorem marginal_eq_zero_of_notMem (h : s + m = N) {a : State s} (ha : a ∉ phaseSpace ε s) :
    marginal ε h f a = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun b => indicator_of_notMem (fun hD => ?_) _)
  refine ha fun i j hij => ?_
  have h1 := hD (Fin.cast h (Fin.castAdd m i)) (Fin.cast h (Fin.castAdd m j))
    fun e => hij (Fin.castAdd_injective _ _ (Fin.cast_injective _ e))
  simpa using h1

/-! ## Consistency -/

private theorem joinStates_snoc (h : s + (m + 1) = N) (h' : s + 1 + m = N) (a : State s)
    (x : Particle) (b : State m) :
    joinStates h' (Fin.snoc a x) b = joinStates h a (Fin.cons x b) := by
  funext k
  rw [joinStates, joinStates, Fin.append_left_snoc]
  rfl

/-- **Consistency**: the marginal of `s` spheres is that of `s + 1` spheres, integrated over the
last one. -/
theorem marginal_ae_eq_integral_marginal (h : s + (m + 1) = N) (h' : s + 1 + m = N)
    (hf : IntegrableOn f (phaseSpace ε N)) :
    ∀ᵐ a : State s, marginal ε h f a = ∫ x : Particle, marginal ε h' f (Fin.snoc a x) := by
  have h1 := integrable_indicator_joinStates h hf
  filter_upwards [h1.prod_right_ae] with a ha
  have hc := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Particle) 0).symm
  have hcoe : ∀ p : Particle × State m,
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Particle) 0).symm p
        = Fin.cons p.1 p.2 := fun p => by
    rw [← Fin.insertNth_zero']
    rfl
  have hint := hc.integrable_comp_of_integrable ha
  rw [marginal, ← hc.integral_comp']
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine integral_congr_ae (Eventually.of_forall fun b => ?_)
    dsimp only
    rw [hcoe, joinStates_snoc h h']
  · exact hint

/-! ## Symmetry -/

theorem comp_perm_mem_phaseSpace (σ : Equiv.Perm (Fin N)) {z : State N} :
    z ∘ σ ∈ phaseSpace ε N ↔ z ∈ phaseSpace ε N := by
  refine ⟨fun h i j hij => ?_, fun h i j hij => h _ _ (σ.injective.ne hij)⟩
  simpa using h (σ.symm i) (σ.symm j) (σ.symm.injective.ne hij)

/-- **Symmetry**: if the density of all spheres is symmetric under their exchange, so are the
marginals. -/
theorem ae_marginal_comp_perm (h : s + m = N)
    (hf : ∀ σ : Equiv.Perm (Fin N), ∀ᵐ z : State N, z ∈ phaseSpace ε N → f (z ∘ σ) = f z)
    (τ : Equiv.Perm (Fin s)) :
    ∀ᵐ a : State s, marginal ε h f (a ∘ τ) = marginal ε h f a := by
  set σ : Equiv.Perm (Fin N) := (finSumFinEquiv.trans (finCongr h)).permCongr
    (Equiv.sumCongr τ (Equiv.refl (Fin m))) with hσ
  have hj : ∀ (a : State s) (b : State m), joinStates h (a ∘ τ) b = joinStates h a b ∘ σ := by
    intro a b
    funext k
    obtain ⟨x, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective k
    simp only [Function.comp_apply, hσ, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rcases x with x | x <;> simp [joinStates]
  have h1 := (measurePreserving_joinStates h).quasiMeasurePreserving.ae (hf σ)
  rw [Measure.volume_eq_prod] at h1
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with a ha
  refine integral_congr_ae (ha.mono fun b hb => ?_)
  classical
  dsimp only at hb ⊢
  simp only [indicator_apply, hj, comp_perm_mem_phaseSpace]
  split
  · rename_i hD
    exact hb hD
  · rfl

end PhysicsMath.StatisticalMechanics.HardSpheres
