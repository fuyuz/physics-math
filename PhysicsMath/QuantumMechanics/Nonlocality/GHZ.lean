module

public import PhysicsMath.QuantumMechanics.Nonlocality.BellTheorem
public import PhysicsMath.QuantumMechanics.Nonlocality.Fine

/-!
# The Greenberger–Horne–Zeilinger argument

Three qubits in the state `(↑↑↑ + ↓↓↓)/√2`. Each party measures `σx` (setting `0`) or `σy`
(setting `1`). For the settings `xxx` the product of the three outcomes is `+1` with certainty, and
for `xyy`, `yxy`, `yyx` it is `-1` with certainty. Values `a_x`, `b_y`, `c_z` fixed in advance
cannot satisfy all four: the product of the four left-hand sides is a square.

The three parts are composed by applying the composition postulate twice, as one part and a pair.

## Main results
- `ghz_eigen`: the four predictions hold with certainty
- `ghzBehaviour_eq_zero`: in terms of probabilities: the other outcomes never occur
- `no_ghz_values`: no predetermined values agree with them; no inequality is needed
- `IsTripartiteLocalModel.mermin_le_two`: **Mermin's inequality** for local models
- `not_isTripartiteLocalModel_ghz`: the GHZ probabilities, with `mermin = 4`, have no local model

## References
- D. M. Greenberger, M. A. Horne, A. Zeilinger, in *Bell's Theorem, Quantum Theory and
  Conceptions of the Universe*, Kluwer (1989), p. 69
- N. D. Mermin, *Quantum mysteries revisited*, Am. J. Phys. 58, 731 (1990); *Extreme quantum
  entanglement in a superposition of macroscopically distinct states*, Phys. Rev. Lett. 65, 1838
  (1990)
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct
open MeasureTheory

namespace PhysicsMath.QuantumMechanics.Nonlocality

open Foundations Foundations.SpinHalf Composite MixedStates MixedStates.DensityOperator

/-- The operator of `σy`. -/
noncomputable abbrev sY : Spinor →L[ℂ] Spinor := (pauliY : Spinor →L[ℂ] Spinor)

/-- `σy² = 1`. -/
theorem sY_mul_sY : sY * sY = 1 :=
  spinor_clm_ext fun a b => by
    simp [pauliY_apply, ← mul_assoc, Complex.I_mul_I]

/-- The spin up vector. -/
noncomputable abbrev up : Spinor := !₂[1, 0]

/-- The spin down vector. -/
noncomputable abbrev down : Spinor := !₂[0, 1]

/-- `σx ↑ = ↓`. -/
theorem sX_up : sX up = down := pauliX_apply _ _

/-- `σx ↓ = ↑`. -/
theorem sX_down : sX down = up := pauliX_apply _ _

/-- `σy ↑ = i ↓`. -/
theorem sY_up : sY up = Complex.I • down := by
  rw [sY, pauliY_apply]
  ext i
  fin_cases i <;> simp

/-- `σy ↓ = -i ↑`. -/
theorem sY_down : sY down = (-Complex.I) • up := by
  rw [sY, pauliY_apply]
  ext i
  fin_cases i <;> simp

/-- The Hilbert space of three qubits. -/
abbrev ThreeQubits := Spinor ⊗[ℂ] (Spinor ⊗[ℂ] Spinor)

/-- The vector `(↑↑↑ + ↓↓↓)/√2`. -/
noncomputable def ghzVec : ThreeQubits :=
  (√2 : ℂ)⁻¹ • (up ⊗ₜ[ℂ] (up ⊗ₜ[ℂ] up) + down ⊗ₜ[ℂ] (down ⊗ₜ[ℂ] down))

/-- The GHZ state. -/
noncomputable def ghz : State ThreeQubits :=
  ⟨ghzVec, by
    have h0 : ‖up‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have h1 : ‖down‖ = 1 := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    have horth : ⟪up ⊗ₜ[ℂ] (up ⊗ₜ[ℂ] up), down ⊗ₜ[ℂ] (down ⊗ₜ[ℂ] down)⟫_ℂ = 0 := by
      have h : ⟪up, down⟫_ℂ = 0 := by simp [inner_spinor]
      rw [TensorProduct.inner_tmul, h, zero_mul]
    -- instance search does not find this through the nested tensor product
    have : NormSMulClass ℂ ThreeQubits :=
      @NormedSpace.toNormSMulClass ℂ ThreeQubits _ _ InnerProductSpace.toNormedSpace
    have hsq : ‖ghzVec‖ ^ 2 = 1 := by
      rw [ghzVec, norm_smul, mul_pow]
      erw [norm_add_sq (𝕜 := ℂ) (E := ThreeQubits), horth]
      simp only [TensorProduct.norm_tmul, h0, h1, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, inv_pow, sq_abs, Real.sq_sqrt two_pos.le, map_zero]
      norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp hsq⟩

/-- The observable measured with the setting `0` (`σx`) or `1` (`σy`). -/
noncomputable def ghzObservable : Fin 2 → Spinor →L[ℂ] Spinor := ![sX, sY]

/-- The measurements of each of the three parties. -/
noncomputable def ghzMeasurement : Fin 2 → ProjectiveMeasurement Spinor (Fin 2) :=
  ![ofInvolution sX pauliX.2 sX_mul_sX, ofInvolution sY pauliY.2 sY_mul_sY]

/-- The measurement of the setting `x` has the observable `ghzObservable x`. -/
theorem signed_ghzMeasurement (x : Fin 2) : signed (ghzMeasurement x) = ghzObservable x := by
  fin_cases x
  · exact signed_ofInvolution sX pauliX.2 sX_mul_sX
  · exact signed_ofInvolution sY pauliY.2 sY_mul_sY

/-- The sign that quantum mechanics predicts with certainty for the settings `x`, `y`, `z`. -/
def ghzSign (x y z : Fin 2) : ℝ := if x = 0 ∧ y = 0 ∧ z = 0 then 1 else -1

/-- **The GHZ predictions**: for the settings `xxx`, `xyy`, `yxy`, `yyx` the GHZ state is an
eigenvector of the product of the three observables, with the eigenvalues `+1, -1, -1, -1`. -/
theorem ghz_eigen :
    TensorProduct.mapL sX (TensorProduct.mapL sX sX) ghzVec = ghzVec ∧
    TensorProduct.mapL sX (TensorProduct.mapL sY sY) ghzVec = -ghzVec ∧
    TensorProduct.mapL sY (TensorProduct.mapL sX sY) ghzVec = -ghzVec ∧
    TensorProduct.mapL sY (TensorProduct.mapL sY sX) ghzVec = -ghzVec := by
  have hI' : ∀ (c : ℂ) (u v w : Spinor), u ⊗ₜ[ℂ] ((c • v) ⊗ₜ[ℂ] (c • w))
      = (c * c) • u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w) := fun c u v w => by
    simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
  have h₁ : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h₂ : (-Complex.I) * (-Complex.I) = -1 := by rw [neg_mul_neg, h₁]
  have key : ∀ (S T U : Spinor →L[ℂ] Spinor) (s t : ℂ),
      TensorProduct.mapL S (TensorProduct.mapL T U) (up ⊗ₜ[ℂ] (up ⊗ₜ[ℂ] up))
        = s • down ⊗ₜ[ℂ] (down ⊗ₜ[ℂ] down) →
      TensorProduct.mapL S (TensorProduct.mapL T U) (down ⊗ₜ[ℂ] (down ⊗ₜ[ℂ] down))
        = t • up ⊗ₜ[ℂ] (up ⊗ₜ[ℂ] up) → s = t → t = -1 →
      TensorProduct.mapL S (TensorProduct.mapL T U) ghzVec = -ghzVec := by
    intro S T U s t hu hd hst ht
    rw [ghzVec, map_smul, map_add, hu, hd, hst, ht, neg_one_smul, neg_one_smul, ← neg_add,
      smul_neg, add_comm]
  have m : ∀ (S T U : Spinor →L[ℂ] Spinor) (u v w : Spinor),
      TensorProduct.mapL S (TensorProduct.mapL T U) (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w))
        = S u ⊗ₜ[ℂ] (T v ⊗ₜ[ℂ] U w) := fun _ _ _ _ _ _ => rfl
  have mixed : ∀ (c d : ℂ) (u v w : Spinor), (c • u) ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] (d • w))
      = (c * d) • u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w) := fun c d u v w => by
    simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
    rw [mul_comm]
  have mixed' : ∀ (c d : ℂ) (u v w : Spinor), (c • u) ⊗ₜ[ℂ] ((d • v) ⊗ₜ[ℂ] w)
      = (c * d) • u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w) := fun c d u v w => by
    simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul]
    rw [mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [ghzVec, map_smul, map_add, m, m, sX_up, sX_down, add_comm]
  · refine key _ _ _ (Complex.I * Complex.I) (-Complex.I * -Complex.I) ?_ ?_
      (by rw [h₁, h₂]) h₂
    · rw [m, sX_up, sY_up, hI']
    · rw [m, sX_down, sY_down, hI']
  · refine key _ _ _ (Complex.I * Complex.I) (-Complex.I * -Complex.I) ?_ ?_
      (by rw [h₁, h₂]) h₂
    · rw [m, sY_up, sX_up, mixed]
    · rw [m, sY_down, sX_down, mixed]
  · refine key _ _ _ (Complex.I * Complex.I) (-Complex.I * -Complex.I) ?_ ?_
      (by rw [h₁, h₂]) h₂
    · rw [m, sY_up, sX_up, mixed']
    · rw [m, sY_down, sX_down, mixed']

/-- **No predetermined values satisfy the GHZ predictions.** No inequality and no probability is
needed, and not even that the values are `±1`. -/
theorem no_ghz_values (a b c : Fin 2 → ℝ) (h₀ : a 0 * b 0 * c 0 = 1)
    (h₁ : a 0 * b 1 * c 1 = -1) (h₂ : a 1 * b 0 * c 1 = -1) (h₃ : a 1 * b 1 * c 0 = -1) :
    False := by
  have h : (a 0 * a 1 * b 0 * b 1 * c 0 * c 1) ^ 2 = -1 := by
    calc (a 0 * a 1 * b 0 * b 1 * c 0 * c 1) ^ 2
        = (a 0 * b 0 * c 0) * (a 0 * b 1 * c 1) * (a 1 * b 0 * c 1) * (a 1 * b 1 * c 0) := by
          ring
      _ = -1 := by rw [h₀, h₁, h₂, h₃]; norm_num
  linarith [sq_nonneg (a 0 * a 1 * b 0 * b 1 * c 0 * c 1)]

/-! ## Local models and the quantum probabilities -/

/-- The expectation value of the product of the three outcomes `±1`. -/
def correlator₃ (p : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) (x y z : Fin 2) : ℝ :=
  ∑ a, ∑ b, ∑ c, sign a * sign b * sign c * p a b c x y z

/-- Mermin's combination `E(000) - E(011) - E(101) - E(110)`. -/
def mermin (p : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ) : ℝ :=
  correlator₃ p 0 0 0 - correlator₃ p 0 1 1 - correlator₃ p 1 0 1 - correlator₃ p 1 1 0

/-- Mermin's inequality for numbers in `[-1, 1]`. -/
theorem mermin_pointwise (a₀ a₁ b₀ b₁ c₀ c₁ : ℝ) (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1)
    (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) (hc₀ : |c₀| ≤ 1) (hc₁ : |c₁| ≤ 1) :
    a₀ * b₀ * c₀ - a₀ * b₁ * c₁ - a₁ * b₀ * c₁ - a₁ * b₁ * c₀ ≤ 2 := by
  -- for `u = b₀ c₀ - b₁ c₁` and `v = b₀ c₁ + b₁ c₀` one has `|u| + |v| ≤ 2`
  have key : ∀ s t : ℝ, |s| = 1 → |t| = 1 →
      s * (b₀ * c₀ - b₁ * c₁) + t * (b₀ * c₁ + b₁ * c₀) ≤ 2 := by
    intro s t hs ht
    have h1 : b₀ * (s * c₀ + t * c₁) ≤ |s * c₀ + t * c₁| :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hb₀)
    have h2 : b₁ * (t * c₀ - s * c₁) ≤ |t * c₀ - s * c₁| :=
      (le_abs_self _).trans (by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hb₁)
    have h3 : |s * c₀ + t * c₁| + |t * c₀ - s * c₁| ≤ 2 := by
      have e0 := abs_le.mp hc₀
      have e1 := abs_le.mp hc₁
      rcases (abs_eq zero_le_one).mp hs with rfl | rfl <;>
        rcases (abs_eq zero_le_one).mp ht with rfl | rfl <;>
        refine abs_add_abs_le_two ?_ ?_ ?_ ?_ <;> linarith [e0.1, e0.2, e1.1, e1.2]
    linear_combination h1 + h2 + h3
  have hu : ∀ a u : ℝ, |a| ≤ 1 → a * u ≤ |u| := fun a u ha =>
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) ha)
  have hsign : ∀ u : ℝ, ∃ s : ℝ, |s| = 1 ∧ |u| = s * u := fun u => by
    rcases le_total 0 u with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h, neg_one_mul]⟩
  obtain ⟨s, hs, hs'⟩ := hsign (b₀ * c₀ - b₁ * c₁)
  obtain ⟨t, ht, ht'⟩ := hsign (b₀ * c₁ + b₁ * c₀)
  have h1 := hu a₀ (b₀ * c₀ - b₁ * c₁) ha₀
  have h2 := hu (-a₁) (b₀ * c₁ + b₁ * c₀) (by rwa [abs_neg])
  linear_combination h1 + h2 + key s t hs ht + hs' + ht'

/-- **Mermin's inequality**: every local model has `mermin p ≤ 2`. -/
theorem IsTripartiteLocalModel.mermin_le_two {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
    {PA PB PC : Fin 2 → Fin 2 → Λ → ℝ}
    {p : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ}
    (h : IsTripartiteLocalModel μ PA PB PC p) : mermin p ≤ 2 := by
  have := h.isProbability
  have le_one : ∀ (P : Fin 2 → Fin 2 → Λ → ℝ), (∀ a x l, 0 ≤ P a x l) →
      (∀ x l, ∑ a, P a x l = 1) → ∀ a x l, P a x l ≤ 1 := fun P h0 h1 a x l =>
    h1 x l ▸ Finset.single_le_sum (fun a' _ => h0 a' x l) (Finset.mem_univ a)
  have hA := le_one PA (fun a x l => (h.nonneg a x l).1) (fun x l => (h.sum x l).1)
  have hB := le_one PB (fun a x l => (h.nonneg a x l).2.1) (fun x l => (h.sum x l).2.1)
  have hC := le_one PC (fun a x l => (h.nonneg a x l).2.2) (fun x l => (h.sum x l).2.2)
  -- the expectation values of the single outcomes for given `l`
  let eA : Fin 2 → Λ → ℝ := fun x l => PA 0 x l - PA 1 x l
  let eB : Fin 2 → Λ → ℝ := fun x l => PB 0 x l - PB 1 x l
  let eC : Fin 2 → Λ → ℝ := fun x l => PC 0 x l - PC 1 x l
  have habs : ∀ (P : Fin 2 → Fin 2 → Λ → ℝ), (∀ a x l, 0 ≤ P a x l) → (∀ a x l, P a x l ≤ 1) →
      ∀ x l, |P 0 x l - P 1 x l| ≤ 1 := fun P h0 h1 x l =>
    abs_le.mpr ⟨by linarith [h0 0 x l, h1 1 x l], by linarith [h1 0 x l, h0 1 x l]⟩
  have hint : ∀ a b c x y z, Integrable (fun l => PA a x l * PB b y l * PC c z l) μ := by
    intro a b c x y z
    refine Integrable.of_bound (((h.measurable a x).1.mul (h.measurable b y).2.1).mul
      (h.measurable c z).2.2).aestronglyMeasurable 1 (ae_of_all _ fun l => ?_)
    have a0 := (h.nonneg a x l).1
    have b0 := (h.nonneg b y l).2.1
    have c0 := (h.nonneg c z l).2.2
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg a0 b0) c0)]
    exact (mul_le_of_le_one_left c0 ((mul_le_of_le_one_left b0 (hA a x l)).trans
      (hB b y l))).trans (hC c z l)
  have hcorr : ∀ x y z, Integrable (fun l => eA x l * eB y l * eC z l) μ ∧
      correlator₃ p x y z = ∫ l, eA x l * eB y l * eC z l ∂μ := by
    intro x y z
    have e : (fun l => eA x l * eB y l * eC z l) = fun l => ∑ a, ∑ b, ∑ c,
        sign a * sign b * sign c * (PA a x l * PB b y l * PC c z l) := by
      funext l
      simp only [eA, eB, eC, Fin.sum_univ_two, sign_zero, sign_one]
      ring
    have i1 : ∀ a b, Integrable (fun l => ∑ c,
        sign a * sign b * sign c * (PA a x l * PB b y l * PC c z l)) μ := fun a b =>
      integrable_finsetSum _ fun c _ => (hint a b c x y z).const_mul _
    have i2 : ∀ a, Integrable (fun l => ∑ b, ∑ c,
        sign a * sign b * sign c * (PA a x l * PB b y l * PC c z l)) μ := fun a =>
      integrable_finsetSum _ fun b _ => i1 a b
    rw [e]
    refine ⟨integrable_finsetSum _ fun a _ => i2 a, ?_⟩
    rw [correlator₃, integral_finsetSum _ fun a _ => i2 a]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => i1 a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_finsetSum _ fun c _ => (hint a b c x y z).const_mul _]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [integral_const_mul, h.eq_integral]
  have i000 := (hcorr 0 0 0).1
  have i011 := (hcorr 0 1 1).1
  have i101 := (hcorr 1 0 1).1
  have i110 := (hcorr 1 1 0).1
  have i1 := i000.sub i011
  have i2 := i1.sub i101
  have i3 := i2.sub i110
  rw [mermin, (hcorr 0 0 0).2, (hcorr 0 1 1).2, (hcorr 1 0 1).2, (hcorr 1 1 0).2,
    ← integral_sub i000 i011, ← integral_sub (by exact i1) i101,
    ← integral_sub (by exact i2) i110]
  refine (integral_mono (by exact i3) (integrable_const 2) fun l => ?_).trans (by simp)
  have a := habs PA (fun a x l => (h.nonneg a x l).1) hA
  have b := habs PB (fun a x l => (h.nonneg a x l).2.1) hB
  have c := habs PC (fun a x l => (h.nonneg a x l).2.2) hC
  exact mermin_pointwise _ _ _ _ _ _ (a 0 l) (a 1 l) (b 0 l) (b 1 l) (c 0 l) (c 1 l)

/-- The probabilities of the outcomes of the three local measurements in the GHZ state. -/
noncomputable def ghzBehaviour : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ :=
  fun a b c x y z => (DensityOperator.ofState ghz).expectation
    ((jointMeasurement (ghzMeasurement x)
      (jointMeasurement (ghzMeasurement y) (ghzMeasurement z))).proj (a, (b, c)))

/-- The correlator of the GHZ probabilities is the expectation value of the product of the three
observables. -/
theorem correlator₃_ghzBehaviour (x y z : Fin 2) :
    correlator₃ ghzBehaviour x y z = (⟪ghzVec, TensorProduct.mapL (ghzObservable x)
      (TensorProduct.mapL (ghzObservable y) (ghzObservable z)) ghzVec⟫_ℂ).re := by
  have key : TensorProduct.mapL (signed (ghzMeasurement x))
        (TensorProduct.mapL (signed (ghzMeasurement y)) (signed (ghzMeasurement z)))
      = ∑ a, ∑ b, ∑ c, ((sign a * sign b * sign c : ℝ) : ℂ)
          • TensorProduct.mapL ((ghzMeasurement x).proj a)
            (TensorProduct.mapL ((ghzMeasurement y).proj b) ((ghzMeasurement z).proj c)) := by
    simp only [signed, Fin.sum_univ_two, sign_zero, sign_one, sub_eq_add_neg,
      ← neg_one_smul ℂ ((ghzMeasurement x).proj 1), ← neg_one_smul ℂ ((ghzMeasurement y).proj 1),
      ← neg_one_smul ℂ ((ghzMeasurement z).proj 1), TensorProduct.mapL_add_left,
      TensorProduct.mapL_add_right, TensorProduct.mapL_smul_left,
      TensorProduct.mapL_smul_right]
    push_cast
    module
  have h : (DensityOperator.ofState ghz).expectation (TensorProduct.mapL
      (signed (ghzMeasurement x))
        (TensorProduct.mapL (signed (ghzMeasurement y)) (signed (ghzMeasurement z))))
      = correlator₃ ghzBehaviour x y z := by
    rw [key, correlator₃, expectation_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [expectation_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [expectation_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [expectation_smul]
    rfl
  rw [← h, DensityOperator.expectation_ofState, Foundations.expectation]
  simp only [signed_ghzMeasurement]
  rfl

/-- The four correlators of the GHZ predictions. -/
theorem mermin_ghzBehaviour_terms :
    correlator₃ ghzBehaviour 0 0 0 = 1 ∧ correlator₃ ghzBehaviour 0 1 1 = -1 ∧
      correlator₃ ghzBehaviour 1 0 1 = -1 ∧ correlator₃ ghzBehaviour 1 1 0 = -1 := by
  obtain ⟨h0, h1, h2, h3⟩ := ghz_eigen
  have hn : (⟪ghzVec, ghzVec⟫_ℂ).re = 1 := by
    have h : ⟪ghz.vec, ghz.vec⟫_ℂ = 1 :=
      (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := ThreeQubits) _).trans (by
        rw [ghz.norm_vec]
        simp)
    exact congrArg Complex.re h
  have hneg : (⟪ghzVec, -ghzVec⟫_ℂ).re = -1 := by
    rw [← hn, ← Complex.neg_re]
    exact congrArg Complex.re (inner_neg_right (𝕜 := ℂ) (E := ThreeQubits) _ _)
  simp only [correlator₃_ghzBehaviour, ghzObservable, Matrix.cons_val_zero,
    Matrix.cons_val_one, h0, h1, h2, h3, hn, hneg, and_self]

/-- The quantum value of Mermin's combination is `4`, its largest possible value. -/
theorem mermin_ghzBehaviour : mermin ghzBehaviour = 4 := by
  obtain ⟨h0, h1, h2, h3⟩ := mermin_ghzBehaviour_terms
  rw [mermin, h0, h1, h2, h3]
  norm_num

/-- **The GHZ predictions hold with certainty**: for the settings `xxx`, `xyy`, `yxy`, `yyx`,
outcomes whose product differs from the predicted sign have probability zero. -/
theorem ghzBehaviour_eq_zero (a b c x y z : Fin 2)
    (hxyz : (x, y, z) ∈ [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)])
    (habc : sign a * sign b * sign c ≠ ghzSign x y z) : ghzBehaviour a b c x y z = 0 := by
  have hE : correlator₃ ghzBehaviour x y z = ghzSign x y z := by
    have hm := mermin_ghzBehaviour_terms
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hxyz
    rcases hxyz with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    exacts [hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  have h0 : ∀ a b c, 0 ≤ ghzBehaviour a b c x y z := fun a b c =>
    expectation_nonneg _ (ProjectiveMeasurement.isStarProjection _ _).nonneg
  have h1 : ∑ a, ∑ b, ∑ c, ghzBehaviour a b c x y z = 1 := by
    have h := congrArg (DensityOperator.ofState ghz).expectation
      (jointMeasurement (ghzMeasurement x)
        (jointMeasurement (ghzMeasurement y) (ghzMeasurement z))).sum_proj
    rw [expectation_sum, expectation_one, Fintype.sum_prod_type] at h
    simp only [Fintype.sum_prod_type] at h
    exact h
  have hs : ghzSign x y z = 1 ∨ ghzSign x y z = -1 := by
    unfold ghzSign
    split <;> simp
  have hsign : ∀ a : Fin 2, sign a = 1 ∨ sign a = -1 := fun a => by fin_cases a <;> simp
  have hterm : ∀ a b c, 0 ≤ (1 - ghzSign x y z * (sign a * sign b * sign c))
      * ghzBehaviour a b c x y z := fun a b c => by
    refine mul_nonneg ?_ (h0 a b c)
    rcases hs with hs | hs <;> rcases hsign a with ha | ha <;> rcases hsign b with hb | hb <;>
      rcases hsign c with hc | hc <;> rw [hs, ha, hb, hc] <;> norm_num
  have hsum : ∑ a, ∑ b, ∑ c, (1 - ghzSign x y z * (sign a * sign b * sign c))
      * ghzBehaviour a b c x y z = 0 := by
    have hsq : ghzSign x y z * ghzSign x y z = 1 := by
      rcases hs with hs | hs <;> rw [hs] <;> norm_num
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc (ghzSign x y z),
      ← Finset.mul_sum]
    rw [h1, ← correlator₃, hE, hsq, sub_self]
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => hterm a b c).mp hsum a (Finset.mem_univ _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    Finset.sum_nonneg fun c _ => hterm a b c).mp h b (Finset.mem_univ _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun c _ => hterm a b c).mp h c (Finset.mem_univ _)
  refine (mul_eq_zero.mp h).resolve_left fun hc => habc ?_
  rcases hs with hs | hs <;> rw [hs] at hc ⊢ <;> linarith

/-- **The GHZ probabilities have no local hidden variable model.** -/
theorem not_isTripartiteLocalModel_ghz {Λ : Type*} [MeasurableSpace Λ] (μ : Measure Λ)
    (PA PB PC : Fin 2 → Fin 2 → Λ → ℝ) : ¬ IsTripartiteLocalModel μ PA PB PC ghzBehaviour := by
  intro h
  have := h.mermin_le_two
  rw [mermin_ghzBehaviour] at this
  linarith

end PhysicsMath.QuantumMechanics.Nonlocality
