module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PhysicsMath.GaugeTheory.Lattice.Basic
public import PhysicsMath.Mathematics.ReweightedAverage

/-!
# Elitzur's theorem: a local gauge symmetry cannot be broken spontaneously

A symmetry breaking field `h` is coupled to the edges: the weight of Wilson's measure is multiplied
by `exp (h ∑_e s_e (U_e))` with arbitrary continuous `|s_e| ≤ 1`, which need not be gauge
invariant. Let `f` be an observable whose average over the gauge transformations at the vertices of
a set `X` vanishes. Then `|⟨f⟩_h| ≤ sup |f| · (exp (2 |h| m) - 1)`, where `m` is the number of
edges with an end in `X`. The bound does not depend on `β` or on the size of the lattice, so `⟨f⟩_h`
tends to zero with `h` uniformly in the volume. There is no local order parameter.

## Physical assumptions
Those of `Lattice/Basic.lean`; the field `s` is an input.

## Main results
- `norm_sourceExpectation_le`: the bound
- `expectation_eq_zero_of_average`: at `h = 0` the expectation value vanishes
- `tendstoUniformly_sourceExpectation`: the limit `h → 0` is uniform in the volume
- `norm_sourceExpectation_link_le`: the bound for the matrix elements of a single link

## References
- S. Elitzur, *Impossibility of spontaneously breaking local symmetries*,
  Phys. Rev. D 12, 3978 (1975)
-/

@[expose] public section

open Real MeasureTheory Matrix Filter Topology PhysicsMath.Mathematics

namespace PhysicsMath.GaugeTheory.Lattice

variable {V E P G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {N : ℕ} {ρ : G →* unitaryGroup (Fin N) ℂ} [Fintype E] [Fintype P] [DecidableEq V]

/-- A gauge transformation at the vertices of `X`, extended by one outside `X`. -/
def extendGauge (X : Finset V) (g : X → G) (v : V) : G := if h : v ∈ X then g ⟨v, h⟩ else 1

omit [Fintype P] in
/-- The edges with an end in `X`. -/
def edgesAt (Λ : PlaquetteLattice V E P) (X : Finset V) : Finset E :=
  Finset.univ.filter fun e => Λ.src e ∈ X ∨ Λ.tgt e ∈ X

variable (ρ) in
/-- The expectation value in the presence of the field `h`, coupled to each edge through
`s_e (U_e)`. -/
noncomputable def sourceExpectation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Λ : PlaquetteLattice V E P) (β h : ℝ) (s : E → G → ℝ) (f : (E → G) → F) : F :=
  (∫ U, weight ρ Λ β U * exp (h * ∑ e, s e (U e)) ∂haarPi G E)⁻¹ •
    ∫ U, (weight ρ Λ β U * exp (h * ∑ e, s e (U e))) • f U ∂haarPi G E

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  (Λ : PlaquetteLattice V E P) {X : Finset V}

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [Fintype E]
  [Fintype P] in
/-- The gauge transform depends continuously on the transformation and on the field. -/
theorem continuous_gauge_extend_prod (src tgt : E → V) :
    Continuous fun p : (X → G) × (E → G) => gauge src tgt (extendGauge X p.1) p.2 := by
  have h : ∀ v : V, Continuous fun g : X → G => extendGauge X g v := fun v => by
    unfold extendGauge
    split <;> fun_prop
  refine continuous_pi fun e => ?_
  exact (((h _).comp continuous_fst).mul ((continuous_apply e).comp continuous_snd)).mul
    ((h _).comp continuous_fst).inv

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] [Fintype P] in
/-- A gauge transformation at `X` changes the field term by at most `2 |h| m`. -/
private theorem abs_sum_sub_le (s : E → G → ℝ) (hs1 : ∀ e x, |s e x| ≤ 1) (g : X → G)
    (U : E → G) (h : ℝ) :
    |h * ∑ e, s e (gauge Λ.src Λ.tgt (extendGauge X g) U e) - h * ∑ e, s e (U e)|
      ≤ 2 * |h| * (edgesAt Λ X).card := by
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, mul_comm 2, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg h)
  have hzero : ∀ e, e ∉ edgesAt Λ X →
      s e (gauge Λ.src Λ.tgt (extendGauge X g) U e) - s e (U e) = 0 := fun e he => by
    simp only [edgesAt, Finset.mem_filter_univ, not_or] at he
    simp [gauge, extendGauge, he.1, he.2]
  rw [← Finset.sum_subset (Finset.subset_univ (edgesAt Λ X)) fun e _ => hzero e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ e ∈ edgesAt Λ X,
      |s e (gauge Λ.src Λ.tgt (extendGauge X g) U e) - s e (U e)| ≤ 2 := fun e _ => by
    refine (abs_sub _ _).trans ?_
    linarith [hs1 e (gauge Λ.src Λ.tgt (extendGauge X g) U e), hs1 e (U e)]
  simpa [mul_comm] using Finset.sum_le_sum h2

/-- **Elitzur's theorem**: in a symmetry breaking field `h`, an observable whose average over the
gauge transformations at `X` vanishes is at most of order `h`, uniformly in `β` and in the size
of the lattice. -/
theorem norm_sourceExpectation_le (hρ : Continuous ρ) (β h : ℝ) {s : E → G → ℝ}
    (hs : ∀ e, Continuous (s e)) (hs1 : ∀ e x, |s e x| ≤ 1) {f : (E → G) → F}
    (hf : Continuous f) {M : ℝ} (hM : ∀ U, ‖f U‖ ≤ M)
    (havg : ∀ U, ∫ g, f (gauge Λ.src Λ.tgt (extendGauge X g) U) ∂haarPi G X = 0) :
    ‖sourceExpectation ρ Λ β h s f‖ ≤ M * (exp (2 * |h| * (edgesAt Λ X).card) - 1) := by
  have hWc : Continuous fun U => weight ρ Λ β U * exp (h * ∑ e, s e (U e)) := by
    have := continuous_weight ρ Λ hρ β
    fun_prop
  have hWpos : ∀ U, 0 < weight ρ Λ β U * exp (h * ∑ e, s e (U e)) := fun U =>
    mul_pos (weight_pos ρ Λ β U) (exp_pos _)
  have hWint := hWc.integrable_of_hasCompactSupport (μ := haarPi G E) (.of_compactSpace _)
  have hZ : 0 < ∫ U, weight ρ Λ β U * exp (h * ∑ e, s e (U e)) ∂haarPi G E :=
    (integral_pos_iff_support_of_nonneg (fun U => (hWpos U).le) hWint).mpr (by
      have : Function.support (fun U => weight ρ Λ β U * exp (h * ∑ e, s e (U e))) = Set.univ :=
        Set.eq_univ_of_forall fun U => (hWpos U).ne'
      rw [this, measure_univ]
      exact one_pos)
  have hTc := continuous_gauge_extend_prod (G := G) (X := X) Λ.src Λ.tgt
  have hsec : ∀ U : E → G, Continuous fun g : X → G =>
      gauge Λ.src Λ.tgt (extendGauge X g) U := fun U => hTc.comp (Continuous.prodMk_left U)
  have hmain := norm_integral_smul_le_of_average_eq_zero (μ := haarPi G E) (ν := haarPi G X)
    (T := fun g U => gauge Λ.src Λ.tgt (extendGauge X g) U)
    (W := fun U => weight ρ Λ β U * exp (h * ∑ e, s e (U e)))
    (t := fun g U => h * ∑ e, s e (gauge Λ.src Λ.tgt (extendGauge X g) U e)
      - h * ∑ e, s e (U e))
    (fun g k => integral_gauge Λ.src Λ.tgt _ k) (fun U => (hWpos U).le) hWint hM
    (((hWc.comp hTc).smul (hf.comp hTc)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun U => (hf.comp (hsec U)).integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun U => ((hWc.comp (hsec U)).smul (hf.comp (hsec U))).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    havg
    (fun g U => by
      rw [weight_gauge, mul_assoc, ← exp_add]
      congr 2
      ring)
    (fun g U => abs_sum_sub_le Λ s hs1 g U h)
  rw [sourceExpectation, norm_smul, norm_inv, norm_of_nonneg hZ.le, inv_mul_le_iff₀ hZ]
  exact hmain

/-- Without the field the expectation value vanishes. -/
theorem expectation_eq_zero_of_average (hρ : Continuous ρ) (β : ℝ) {f : (E → G) → F}
    (hf : Continuous f)
    (havg : ∀ U, ∫ g, f (gauge Λ.src Λ.tgt (extendGauge X g) U) ∂haarPi G X = 0) :
    expectation ρ Λ β f = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_range hf.norm).bddAbove
  have h := norm_sourceExpectation_le Λ hρ β 0 (s := fun _ _ => 0) (fun _ => continuous_const)
    (by simp) hf (fun U => hM ⟨U, rfl⟩) havg
  rw [abs_zero, mul_zero, zero_mul, exp_zero, sub_self, mul_zero, norm_le_zero_iff] at h
  simpa [sourceExpectation, expectation, partition] using h

/-- **The limit `h → 0` is uniform in the volume**: for any family of lattices and observables
with a common bound `M` and a common number `m` of edges at `X`. -/
theorem tendstoUniformly_sourceExpectation {ι : Type*} {V E P : ι → Type*} [∀ i, Fintype (E i)]
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (V i)] (Λ : ∀ i, PlaquetteLattice (V i) (E i) (P i))
    (hρ : Continuous ρ) (β : ι → ℝ) {s : ∀ i, E i → G → ℝ} (hs : ∀ i e, Continuous (s i e))
    (hs1 : ∀ i e x, |s i e x| ≤ 1) {f : ∀ i, (E i → G) → F} (hf : ∀ i, Continuous (f i))
    {M : ℝ} (hM : ∀ i U, ‖f i U‖ ≤ M) {X : ∀ i, Finset (V i)} {m : ℕ}
    (hm : ∀ i, (edgesAt (Λ i) (X i)).card ≤ m)
    (havg : ∀ i U, ∫ g, f i (gauge (Λ i).src (Λ i).tgt (extendGauge (X i) g) U)
      ∂haarPi G (X i) = 0) :
    TendstoUniformly (fun h i => sourceExpectation ρ (Λ i) (β i) h (s i) (f i)) 0 (𝓝 0) := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hb : Tendsto (fun h : ℝ => M * (exp (2 * |h| * m) - 1)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun h : ℝ => M * (exp (2 * |h| * m) - 1) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hb.eventually (eventually_lt_nhds hε)] with h hh i
  rw [Pi.zero_apply, dist_zero_left]
  refine lt_of_le_of_lt ?_ hh
  refine (norm_sourceExpectation_le (Λ i) hρ (β i) h (hs i) (hs1 i) (hf i) (hM i)
    (havg i)).trans ?_
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM i 1)
  gcongr
  exact hm i

/-! ### A single link -/

omit [Fintype E] [Fintype P] in
/-- The average of a matrix element of the link `U_e` over the gauge transformations at its
initial vertex vanishes, if some element of the group acts as a phase different from one. -/
theorem average_link_eq_zero {e : E} (he : Λ.src e ≠ Λ.tgt e) {z : G} {ω : ℂ} (hω : ω ≠ 1)
    (hz : repMatrix ρ z = ω • 1) (i j : Fin N) (U : E → G) :
    ∫ g, repMatrix ρ (gauge Λ.src Λ.tgt (extendGauge {Λ.src e} g) U e) i j
      ∂haarPi G ({Λ.src e} : Finset V) = 0 := by
  set I := ∫ g, repMatrix ρ (gauge Λ.src Λ.tgt (extendGauge {Λ.src e} g) U e) i j
    ∂haarPi G ({Λ.src e} : Finset V) with hI
  have h : I = ω * I := by
    conv_lhs => rw [hI, ← integral_leftRight (fun _ => z) 1]
    rw [hI, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    have hg : gauge Λ.src Λ.tgt (extendGauge {Λ.src e} fun v => z * g v * 1) U e
        = z * gauge Λ.src Λ.tgt (extendGauge {Λ.src e} g) U e := by
      simp [gauge, extendGauge, he.symm, mul_assoc]
    simp only [Pi.one_apply, hg, repMatrix_mul, hz, smul_mul_assoc, one_mul,
      Matrix.smul_apply, smul_eq_mul]
  have h' : (1 - ω) * I = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hω.symm)

/-- A link variable is not an order parameter: in a symmetry breaking field its matrix elements
are at most `exp (2 |h| m) - 1`, with `m` the number of edges at its initial vertex. -/
theorem norm_sourceExpectation_link_le (hρ : Continuous ρ) (β h : ℝ) {s : E → G → ℝ}
    (hs : ∀ e, Continuous (s e)) (hs1 : ∀ e x, |s e x| ≤ 1) {e : E} (he : Λ.src e ≠ Λ.tgt e)
    {z : G} {ω : ℂ} (hω : ω ≠ 1) (hz : repMatrix ρ z = ω • 1) (i j : Fin N) :
    ‖sourceExpectation ρ Λ β h s (fun U => repMatrix ρ (U e) i j)‖
      ≤ exp (2 * |h| * (edgesAt Λ {Λ.src e}).card) - 1 := by
  have hf : Continuous fun U : E → G => repMatrix ρ (U e) i j :=
    ((continuous_repMatrix ρ hρ).comp (continuous_apply e)).matrix_elem i j
  have h := norm_sourceExpectation_le Λ hρ β h hs hs1 hf
    (fun U => entry_norm_bound_of_unitary (ρ (U e)).2 i j) (average_link_eq_zero Λ he hω hz i j)
  rwa [one_mul] at h

end PhysicsMath.GaugeTheory.Lattice
