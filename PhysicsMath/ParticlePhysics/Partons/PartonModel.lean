module

public import PhysicsMath.ParticlePhysics.Partons.PartonScattering

/-!
# The parton model

In a collision of large `Q²` the proton acts like a collection of free particles without mass,
`f_i(x) dx` of the kind `i` with a momentum in `[x, x + dx] p`, which scatter independently. This
gives

`d²σ/dx dQ² = ∑ f_i(x) dσ_i/dQ²` at the squared energy `x s`
`= (4πα²/(x Q⁴)) (x y² F₁ + (1 - y) F₂)`, `y = Q²/(x s)`,

with `F₂(x) = x ∑ e_i² f_i(x)` and `F₁(x) = ½ ∑' e_i² f_i(x)`, the second sum over the partons of
spin ½. So the structure functions do not depend on `Q²` (**Bjorken scaling**), `F₂ = 2x F₁` if
all charged partons have spin ½ (**Callan and Gross**) and `F₁ = 0` if all have spin 0, and the
distribution in `y` at fixed `x` decides which.

## Physical assumptions
The parton model itself (input), in the form of `disCrossSection`; the elastic cross sections of
`PartonScattering.lean`; `p² = 0` for the target.

## Main definitions
- `IsPartonDensity f`: `f ≥ 0` measurable with `x f` integrable on `(0, 1)`
- `partonRate`, `disCrossSection`: the cross section of the model
- `partonF₁`, `partonF₂`, `structureRate`: the structure functions and the general formula

## Main results
- `fraction_iff`: the electron alone measures the fraction, `ξ = x = Q²/(2 p·q)`
- `fraction_mem_Ioc`: `0 < x ≤ 1`
- `disCrossSection_eq_structureRate`: the cross section has the form of the structure functions
- `eq_of_structureRate_eq`: **Bjorken scaling**, the structure functions extracted from the cross
  section are those of the partons, for every `Q²`
- `callanGross`, `partonF₁_eq_zero`
- `disCrossSection_dirac`, `disCrossSection_scalar`, `not_proportional_shapes`

## Not covered
The derivation of the model from field theory (factorization, light cone), masses, transverse
momenta, higher orders.

## References
- J. D. Bjorken, *Asymptotic Sum Rules at Infinite Momentum*, Phys. Rev. 179, 1547 (1969)
- R. P. Feynman, *Very High-Energy Collisions of Hadrons*, Phys. Rev. Lett. 23, 1415 (1969)
- J. D. Bjorken, E. A. Paschos, *Inelastic Electron-Proton and γ-Proton Scattering and the
  Structure of the Nucleon*, Phys. Rev. 185, 1975 (1969)
- C. G. Callan, D. J. Gross, *High-Energy Electroproduction and the Constitution of the Electric
  Current*, Phys. Rev. Lett. 22, 156 (1969)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set Real PhysicsMath.SpaceTime.Minkowski

/-- The density of a kind of parton: `f ≥ 0` measurable, with a finite momentum `∫ x f`. The
number `∫ f` of the partons may be infinite. -/
structure IsPartonDensity (f : ℝ → ℝ) : Prop where
  /-- The density is measurable. -/
  measurable : Measurable f
  /-- The density is not negative. -/
  nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x
  /-- The partons carry a finite momentum. -/
  integrable_mul : IntegrableOn (fun x => x * f x) (Ioo 0 1)

/-! ### The fraction of the momentum -/

/-- **The fraction is measured by the electron alone**: a parton of momentum `ξp`, `p² = 0`, that
absorbs the momentum `q` stays without mass exactly for `ξ = -q²/(2 p·q) = Q²/(2 p·q)`. -/
theorem fraction_iff {p q : FourVector} (hp : minkowski p p = 0) (hpq : minkowski p q ≠ 0)
    (ξ : ℝ) : minkowski (ξ • p + q) (ξ • p + q) = 0
      ↔ ξ = -minkowski q q / (2 * minkowski p q) := by
  have e : minkowski (ξ • p + q) (ξ • p + q) = 2 * minkowski p q * ξ + minkowski q q := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hp,
      minkowski_comm q p]
    ring
  rw [e, eq_div_iff (mul_ne_zero two_ne_zero hpq)]
  constructor <;> intro h <;> linear_combination h

/-- **`0 < x ≤ 1`**: for spacelike `q` and a final state of nonnegative square mass,
`(p + q)² ≥ 0`. Then also `p·q > 0`. -/
theorem fraction_mem_Ioc {p q : FourVector} (hp : minkowski p p = 0) (hq : minkowski q q < 0)
    (hfin : 0 ≤ minkowski (p + q) (p + q)) :
    -minkowski q q / (2 * minkowski p q) ∈ Ioc (0 : ℝ) 1 := by
  have e : minkowski (p + q) (p + q) = 2 * minkowski p q + minkowski q q := by
    simp only [map_add, LinearMap.add_apply, hp, minkowski_comm q p]
    ring
  rw [e] at hfin
  have h : 0 < 2 * minkowski p q := by linarith
  exact ⟨div_pos (neg_pos.2 hq) h, (div_le_one h).2 (by linarith)⟩

/-! ### The cross section -/

variable {ι : Type*} [Fintype ι]

/-- `dσ/dQ²` of an electron on a parton of charge `eq` at the squared energy `s`: of spin ½ if
`half`, of spin 0 otherwise. -/
noncomputable def partonRate (α : ℝ) (half : Bool) (eq s Q2 : ℝ) : ℝ :=
  if half then diracPartonRate α eq s Q2 else scalarPartonRate α eq s Q2

/-- **The cross section of the parton model**, `d²σ/dx dQ²` of an electron on a target with the
densities `f i` of partons of charges `e i`: they scatter independently, the parton of fraction `x`
at the squared energy `x s`. -/
noncomputable def disCrossSection (α : ℝ) (half : ι → Bool) (e : ι → ℝ) (f : ι → ℝ → ℝ)
    (s x Q2 : ℝ) : ℝ :=
  ∑ i, f i x * partonRate α (half i) (e i) (x * s) Q2

/-- `F₁(x) = ½ ∑ e_i² f_i(x)` over the partons of spin ½. -/
noncomputable def partonF₁ (half : ι → Bool) (e : ι → ℝ) (f : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  2⁻¹ * ∑ i, if half i then e i ^ 2 * f i x else 0

/-- `F₂(x) = x ∑ e_i² f_i(x)`. -/
noncomputable def partonF₂ (e : ι → ℝ) (f : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  x * ∑ i, e i ^ 2 * f i x

/-- The cross section of one photon exchange through the two structure functions, for a target
without mass: `(4πα²/(x Q⁴)) (x y² F₁ + (1 - y) F₂)` with `y = Q²/(x s)`. -/
noncomputable def structureRate (α s x Q2 F1 F2 : ℝ) : ℝ :=
  4 * π * α ^ 2 / (x * Q2 ^ 2)
    * (x * (Q2 / (x * s)) ^ 2 * F1 + (1 - Q2 / (x * s)) * F2)

/-- **The cross section of the model has the form of the structure functions**. -/
theorem disCrossSection_eq_structureRate (α : ℝ) (half : ι → Bool) (e : ι → ℝ)
    (f : ι → ℝ → ℝ) (s Q2 : ℝ) {x : ℝ} (hx : x ≠ 0) :
    disCrossSection α half e f s x Q2
      = structureRate α s x Q2 (partonF₁ half e f x) (partonF₂ e f x) := by
  unfold disCrossSection structureRate partonF₁ partonF₂
  set y := Q2 / (x * s)
  have key : ∀ i, f i x * partonRate α (half i) (e i) (x * s) Q2
      = 4 * π * α ^ 2 / (x * Q2 ^ 2)
        * (x * y ^ 2 * (2⁻¹ * if half i then e i ^ 2 * f i x else 0)
          + (1 - y) * (x * (e i ^ 2 * f i x))) := by
    intro i
    cases half i
    · simp only [partonRate, scalarPartonRate, Bool.false_eq_true, ite_false, y]
      field_simp
      ring
    · simp only [partonRate, diracPartonRate, ite_true, y]
      field_simp
      ring
  simp only [key, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- **Bjorken scaling**: if the cross section at fixed `x` and `Q²` has the form of the structure
functions `G₁`, `G₂` for all energies `s` with `0 < y < 1`, then these are the sums over the
partons, whatever `Q²`. -/
theorem eq_of_structureRate_eq {α : ℝ} (hα : α ≠ 0) {half : ι → Bool} {e : ι → ℝ}
    {f : ι → ℝ → ℝ} {x Q2 G1 G2 : ℝ} (hx : 0 < x) (hQ : 0 < Q2)
    (h : ∀ s, Q2 < x * s → disCrossSection α half e f s x Q2 = structureRate α s x Q2 G1 G2) :
    G1 = partonF₁ half e f x ∧ G2 = partonF₂ e f x := by
  have key : ∀ y : ℝ, 0 < y → y < 1 →
      x * y ^ 2 * G1 + (1 - y) * G2
        = x * y ^ 2 * partonF₁ half e f x + (1 - y) * partonF₂ e f x := by
    intro y hy hy1
    set s : ℝ := Q2 / (x * y) with hs
    have hxs : x * s = Q2 / y := by
      rw [hs]
      field_simp
    have hys : Q2 / (x * s) = y := by
      rw [hxs, div_div_cancel₀ hQ.ne']
    have h1 := h s (by
      rw [hxs, lt_div_iff₀ hy]
      exact mul_lt_of_lt_one_right hQ hy1)
    rw [disCrossSection_eq_structureRate α half e f s Q2 hx.ne'] at h1
    unfold structureRate at h1
    rw [hys] at h1
    have hc : 4 * π * α ^ 2 / (x * Q2 ^ 2) ≠ 0 := by
      have := pi_ne_zero
      have := hx.ne'
      have := hQ.ne'
      positivity
    exact (mul_left_cancel₀ hc h1).symm
  have h1 := key (1 / 2) (by norm_num) (by norm_num)
  have h2 := key (1 / 4) (by norm_num) (by norm_num)
  have e1 : x * G1 = x * partonF₁ half e f x := by linear_combination (24 / 5) * h1 - (16 / 5) * h2
  have e1' := mul_left_cancel₀ hx.ne' e1
  refine ⟨e1', ?_⟩
  rw [e1'] at h1
  linear_combination 2 * h1

/-- **Callan and Gross**: `F₂ = 2x F₁` if all charged partons have spin ½. -/
theorem callanGross {half : ι → Bool} {e : ι → ℝ} (h : ∀ i, e i ≠ 0 → half i = true)
    (f : ι → ℝ → ℝ) (x : ℝ) : partonF₂ e f x = 2 * x * partonF₁ half e f x := by
  have e1 : ∀ i, (if half i then e i ^ 2 * f i x else 0) = e i ^ 2 * f i x := by
    intro i
    rcases eq_or_ne (e i) 0 with h0 | h0
    · simp [h0]
    · rw [h i h0, ite_eq_left rfl]
  simp only [partonF₁, partonF₂, e1]
  ring

/-- `F₁ = 0` if all charged partons have spin 0. -/
theorem partonF₁_eq_zero {half : ι → Bool} {e : ι → ℝ} (h : ∀ i, e i ≠ 0 → half i = false)
    (f : ι → ℝ → ℝ) (x : ℝ) : partonF₁ half e f x = 0 := by
  have e1 : ∀ i, (if half i then e i ^ 2 * f i x else 0) = 0 := by
    intro i
    rcases eq_or_ne (e i) 0 with h0 | h0
    · simp [h0]
    · rw [h i h0, ite_eq_right Bool.false_ne_true]
  simp only [partonF₁, e1, Finset.sum_const_zero, mul_zero]

/-- **Spin ½**: at fixed `x` and `Q²` the distribution in `y` is `1 + (1 - y)²`. -/
theorem disCrossSection_dirac (α : ℝ) (e : ι → ℝ) (f : ι → ℝ → ℝ) (s x Q2 : ℝ) :
    disCrossSection α (fun _ => true) e f s x Q2
      = 2 * π * α ^ 2 * (∑ i, e i ^ 2 * f i x) / Q2 ^ 2 * (1 + (1 - Q2 / (x * s)) ^ 2) := by
  simp only [disCrossSection, partonRate, ite_true, diracPartonRate, Finset.mul_sum,
    Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **Spin 0**: at fixed `x` and `Q²` the distribution in `y` is `1 - y`. -/
theorem disCrossSection_scalar (α : ℝ) (e : ι → ℝ) (f : ι → ℝ → ℝ) (s x Q2 : ℝ) :
    disCrossSection α (fun _ => false) e f s x Q2
      = 4 * π * α ^ 2 * (∑ i, e i ^ 2 * f i x) / Q2 ^ 2 * (1 - Q2 / (x * s)) := by
  simp only [disCrossSection, partonRate, Bool.false_eq_true, ite_false, scalarPartonRate,
    Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The two distributions are not proportional, so a measurement decides the spin. -/
theorem not_proportional_shapes (c : ℝ) :
    ¬∀ y ∈ Ioo (0 : ℝ) 1, 1 + (1 - y) ^ 2 = c * (1 - y) := by
  intro h
  have h1 := h (1 / 2) ⟨by norm_num, by norm_num⟩
  have h2 := h (1 / 4) ⟨by norm_num, by norm_num⟩
  norm_num at h1 h2
  linarith

end PhysicsMath.ParticlePhysics.Partons
