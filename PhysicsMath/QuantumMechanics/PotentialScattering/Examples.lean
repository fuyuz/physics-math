module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.NuclearPhysics.Deuteron
public import PhysicsMath.QuantumMechanics.PotentialScattering.EffectiveRange

/-!
# Hard sphere, square well and square barrier

The hard sphere of radius `a` has `δ = -ka`, so `a_s = a` and `σ → 4πa²`, four times the
geometric cross section. For the square well of depth `γ²/a²` (in units of `ħ²/2m`) the phase
shift obeys `tan(ka + δ) = (k/K) tan Ka` with `K² = k² + γ²/a²`, and the scattering length is
`a (1 - tan γ/γ)`: negative for weak attraction, infinite at `γ = π/2`, where the first bound
state appears. If `tan γ = γ`, the cross section of the well vanishes at low energy although the
well attracts (Ramsauer and Townsend). The square barrier has `a_s = a (1 - tanh γ/γ)`.

## Physical assumptions
Those of `RegularSolution.lean`. The hard sphere is described by the boundary condition
`u(a) = 0`, which is not a potential of the class `ShortRangePotential`.

## Main definitions
- `constantPotential c a`, `squareWell γ a`, `squareBarrier γ a`

## Main results
- `hardSphere_wave`, `hardSphere_scatteringLength`, `hardSphere_tendsto_crossSection`
- `squareWell_phase`, `squareWell_tan_phase`, `squareWell_isScatteringLength`,
  `squareWell_resonance_iff`
- `tendsto_squareWell_length`: the scattering length diverges at `γ = π/2`
- `squareWell_boundState_threshold`: comparison with the bound states of
  `NuclearPhysics/Deuteron.lean`
- `squareWell_ramsauer`, `exists_tan_eq_self`
- `squareBarrier_isScatteringLength`

## References
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §132 and §133
- H. Faxén, J. Holtsmark, *Beitrag zur Theorie des Durchganges langsamer Elektronen durch Gase*,
  Z. Phys. **45**, 307 (1927)
-/

@[expose] public section

open Set Real Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.PotentialScattering

open Mathematics ShortRangePotential

/-! ### The hard sphere -/

/-- **The hard sphere**: the solution of the free equation that vanishes on the sphere is
`sin(kr - ka)/k`, so the phase shift is `-ka`. -/
theorem hardSphere_wave {k a : ℝ} (hk : k ≠ 0) {u v : ℝ → ℝ}
    (h : IsSecondOrderSolution (fun _ => -k ^ 2) u v) (h0 : u a = 0) (h1 : v a = 1) :
    ∀ r, u r = k⁻¹ * sin (k * r + -(k * a)) := by
  intro r
  have E := (h.ext (isSecondOrderSolution_real_cos a 0 1 hk)
    (isRegularCoefficient_of_continuous continuous_const) (x₀ := a) (by simp [h0])
    (by simp [h1])).1
  simp only [E, zero_mul, zero_add, one_mul, mul_sub, ← sub_eq_add_neg]
  ring

/-- At zero energy the wave of the hard sphere is `r - a`: the scattering length is the
radius. -/
theorem hardSphere_scatteringLength {a : ℝ} {u v : ℝ → ℝ}
    (h : IsSecondOrderSolution (fun _ => (0 : ℝ)) u v) (h0 : u a = 0) (h1 : v a = 1) :
    ∀ r, u r = r - a := by
  intro r
  have E := (h.ext (isSecondOrderSolution_real_affine a 0 1)
    (isRegularCoefficient_of_continuous continuous_const) (x₀ := a) (by simp [h0])
    (by simp [h1])).1
  simp only [E, zero_add, one_mul]

/-- With the phase `-ka` the cross section tends to `4π a²`. -/
theorem hardSphere_tendsto_crossSection (a : ℝ) :
    Tendsto (fun k => sWaveCrossSection k (-(k * a))) (𝓝[≠] 0) (𝓝 (4 * π * a ^ 2)) := by
  have h : Tendsto (fun k => 4 * π * (a * sinc (k * a)) ^ 2) (𝓝 0) (𝓝 (4 * π * a ^ 2)) :=
    (show Continuous fun k => 4 * π * (a * sinc (k * a)) ^ 2 by fun_prop).tendsto' _ _ (by simp)
  refine (h.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  rw [sWaveCrossSection, sin_neg, neg_sq]
  by_cases ha : a = 0
  · simp [ha]
  rw [sinc_of_ne_zero (mul_ne_zero hk ha)]
  field_simp

/-! ### A constant potential -/

/-- The potential with the constant value `c` (in units of `ħ²/2m`) inside the radius `a`. -/
noncomputable def constantPotential (c a : ℝ) (ha : 0 < a) : ShortRangePotential where
  U := (Iic a).indicator fun _ => c
  range := a
  range_pos := ha
  continuousOn := continuousOn_const.congr fun _ hr => indicator_of_mem hr _
  eq_zero _ hr := indicator_of_notMem (notMem_Iic.2 hr) _

/-- **The square well** of depth `γ²/a²`. -/
noncomputable def squareWell (γ a : ℝ) (ha : 0 < a) : ShortRangePotential :=
  constantPotential (-(γ / a) ^ 2) a ha

/-- **The square barrier** of height `γ²/a²`. -/
noncomputable def squareBarrier (γ a : ℝ) (ha : 0 < a) : ShortRangePotential :=
  constantPotential ((γ / a) ^ 2) a ha

theorem constantPotential_U_of_le {c a r : ℝ} (ha : 0 < a) (hr : r ≤ a) :
    (constantPotential c a ha).U r = c := indicator_of_mem (mem_Iic.2 hr) fun _ => c

/-- Inside a constant potential below the energy the solution is `sin Kr/K`. -/
theorem constantPotential_oscillating {c a e K : ℝ} (ha : 0 < a) (hK : K ≠ 0)
    (h : e - c = K ^ 2) :
    (constantPotential c a ha).u e a = sin (K * a) / K
      ∧ (constantPotential c a ha).du e a = cos (K * a) := by
  have E := ((constantPotential c a ha).isRegular e).solution.eqOn_Icc_of_eq_left
    (isSecondOrderSolution_real_cos 0 0 1 hK)
    ((constantPotential c a ha).isRegularCoefficient e) (b := 0) (c := a)
    (fun x hx => by
      simp only [constantPotential_U_of_le ha hx.2.le]
      linear_combination -h)
    (by simp) (by simp) a ⟨ha.le, le_rfl⟩
  simpa using E

/-- Inside a constant potential above the energy the solution is `sinh κr/κ`. -/
theorem constantPotential_growing {c a e κ : ℝ} (ha : 0 < a) (hκ : κ ≠ 0) (h : c - e = κ ^ 2) :
    (constantPotential c a ha).u e a = sinh (κ * a) / κ
      ∧ (constantPotential c a ha).du e a = cosh (κ * a) := by
  have E := ((constantPotential c a ha).isRegular e).solution.eqOn_Icc_of_eq_left
    (isSecondOrderSolution_real_cosh 0 0 1 hκ)
    ((constantPotential c a ha).isRegularCoefficient e) (b := 0) (c := a)
    (fun x hx => by
      simp only [constantPotential_U_of_le ha hx.2.le]
      exact h)
    (by simp) (by simp) a ⟨ha.le, le_rfl⟩
  simpa using E

/-! ### The square well -/

variable {γ a : ℝ} (ha : 0 < a)

/-- **The phase shift of the square well**: `k sin Ka cos(ka + δ) = K cos Ka sin(ka + δ)`. -/
theorem squareWell_phase {k δ K : ℝ} (hK : 0 < K) (e : K ^ 2 = k ^ 2 + (γ / a) ^ 2)
    (h : (squareWell γ a ha).IsPhaseShift k δ) :
    k * sin (K * a) * cos (k * a + δ) = K * cos (K * a) * sin (k * a + δ) := by
  obtain ⟨A, -, hA⟩ := h
  have h1 : (squareWell γ a ha).u (k ^ 2) a = A * sin (k * a + δ) := hA a le_rfl
  have h2 : (squareWell γ a ha).du (k ^ 2) a = A * k * cos (k * a + δ) := du_of_phase hA le_rfl
  have E := constantPotential_oscillating (c := -(γ / a) ^ 2) (e := k ^ 2) ha hK.ne'
    (by rw [e, sub_neg_eq_add])
  rw [← squareWell, h1, h2, eq_div_iff hK.ne'] at E
  linear_combination -k * cos (k * a + δ) * E.1 + sin (k * a + δ) * K * E.2

/-- `tan(ka + δ) = (k/K) tan Ka`. -/
theorem squareWell_tan_phase {k δ K : ℝ} (hK : 0 < K)
    (e : K ^ 2 = k ^ 2 + (γ / a) ^ 2) (h : (squareWell γ a ha).IsPhaseShift k δ)
    (h1 : cos (K * a) ≠ 0) (h2 : cos (k * a + δ) ≠ 0) :
    tan (k * a + δ) = k / K * tan (K * a) := by
  rw [tan_eq_sin_div_cos, tan_eq_sin_div_cos, div_mul_div_comm,
    div_eq_div_iff h2 (mul_ne_zero hK.ne' h1)]
  linear_combination -squareWell_phase ha hK e h

private theorem squareWell_zero (hγ : 0 < γ) :
    (squareWell γ a ha).u 0 a = sin γ / (γ / a) ∧ (squareWell γ a ha).du 0 a = cos γ := by
  have E := constantPotential_oscillating (c := -(γ / a) ^ 2) (e := 0) (K := γ / a) ha
    (div_pos hγ ha).ne' (by ring)
  rwa [div_mul_cancel₀ _ ha.ne'] at E

/-- The well has a resonance at zero energy exactly if `cos γ = 0`. -/
theorem squareWell_resonance_iff (hγ : 0 < γ) :
    (squareWell γ a ha).IsZeroEnergyResonance ↔ cos γ = 0 := by
  rw [IsZeroEnergyResonance, ← (squareWell_zero ha hγ).2]
  rfl

/-- **The scattering length of the square well**: `a_s = a (1 - tan γ/γ)`. -/
theorem squareWell_isScatteringLength (hγ : 0 < γ) (hc : cos γ ≠ 0) :
    (squareWell γ a ha).IsScatteringLength (a * (1 - tan γ / γ)) := by
  have E := squareWell_zero ha hγ
  refine (isScatteringLength_iff _).2 ⟨?_, ?_⟩
  · rw [show (squareWell γ a ha).range = a from rfl, E.2]
    exact hc
  · rw [show (squareWell γ a ha).range = a from rfl, E.1, E.2, tan_eq_sin_div_cos]
    field_simp

/-- A weakly attracting well has a negative scattering length. -/
theorem squareWell_length_neg (ha : 0 < a) (hγ : 0 < γ) (h : γ < π / 2) :
    a * (1 - tan γ / γ) < 0 :=
  mul_neg_of_pos_of_neg ha (sub_neg.2 ((one_lt_div hγ).2 (lt_tan hγ h)))

/-- **The scattering length diverges** when the well approaches the strength of its first bound
state. -/
theorem tendsto_squareWell_length (ha : 0 < a) :
    Tendsto (fun γ => a * (1 - tan γ / γ)) (𝓝[<] (π / 2)) atBot := by
  have h : Tendsto (fun γ : ℝ => tan γ / γ) (𝓝[<] (π / 2)) atTop := by
    refine Tendsto.atTop_mul_pos (C := (π / 2)⁻¹) (by positivity) tendsto_tan_pi_div_two ?_
    exact (tendsto_inv₀ (by positivity)).mono_left nhdsWithin_le_nhds
  refine Tendsto.const_mul_atBot ha ?_
  exact tendsto_atBot_add_const_left _ 1 (tendsto_neg_atTop_atBot.comp h)

/-- **Where the first bound state appears**: the well of `NuclearPhysics/Deuteron.lean` of
depth `V₀` has a bound state exactly if `γ = √(2mV₀) R/ħ` exceeds `π/2`, and at `γ = π/2` the
scattering has a zero-energy resonance. -/
theorem squareWell_boundState_threshold {m V₀ R ħ : ℝ} (hm : 0 < m) (hV : 0 < V₀) (hR : 0 < R)
    (hħ : 0 < ħ) :
    ((∃ E, NuclearPhysics.IsRadialBoundEnergy m hm V₀ R hR ħ E) ↔ π / 2 < √(2 * m * V₀) / ħ * R)
      ∧ (squareWell (π / 2) R hR).IsZeroEnergyResonance :=
  ⟨NuclearPhysics.exists_isRadialBoundEnergy_iff hV hħ,
    (squareWell_resonance_iff hR (by positivity)).2 cos_pi_div_two⟩

/-- **The effect of Ramsauer and Townsend**: if `tan γ = γ`, the cross section of the
attracting well vanishes at low energy. -/
theorem squareWell_ramsauer (hγ : 0 < γ) (h : tan γ = γ) {δ : ℝ → ℝ}
    (hδ : ∀ k > 0, (squareWell γ a ha).IsPhaseShift k (δ k)) :
    Tendsto (fun k => sWaveCrossSection k (δ k)) (𝓝[>] 0) (𝓝 0) := by
  have hc : cos γ ≠ 0 := fun h0 => by
    rw [tan_eq_sin_div_cos, h0, div_zero] at h
    exact hγ.ne h
  have := tendsto_sWaveCrossSection _ (squareWell_isScatteringLength ha hγ hc) hδ
  rwa [h, div_self hγ.ne', sub_self, mul_zero, zero_pow two_ne_zero, mul_zero] at this

/-- There is such a well, with `π < γ < 3π/2`. -/
theorem exists_tan_eq_self : ∃ γ ∈ Ioo π (3 * π / 2), tan γ = γ := by
  have hπ := pi_pos
  have h1 : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  have h2 : cos (3 * π / 2) = 0 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, cos_add_pi, cos_pi_div_two, neg_zero]
  obtain ⟨γ, hγ, h0⟩ := intermediate_value_Ioo' (f := fun x => sin x - x * cos x)
    (show π ≤ 3 * π / 2 by linarith) (by fun_prop) (show (0 : ℝ) ∈ Ioo _ _ by
      simp only [h1, h2, sin_pi, cos_pi]
      constructor <;> linarith)
  have hs : sin γ = γ * cos γ := sub_eq_zero.1 h0
  have hc : cos γ ≠ 0 := fun hc => by
    have := sin_sq_add_cos_sq γ
    rw [hs, hc] at this
    norm_num at this
  exact ⟨γ, hγ, by rw [tan_eq_sin_div_cos, hs, mul_div_cancel_right₀ _ hc]⟩

/-! ### The square barrier -/

/-- **The scattering length of the square barrier**: `a_s = a (1 - tanh γ/γ)`. -/
theorem squareBarrier_isScatteringLength (hγ : 0 < γ) :
    (squareBarrier γ a ha).IsScatteringLength (a * (1 - tanh γ / γ)) := by
  have E := constantPotential_growing (c := (γ / a) ^ 2) (e := 0) (κ := γ / a) ha
    (div_pos hγ ha).ne' (by ring)
  rw [div_mul_cancel₀ _ ha.ne', ← squareBarrier] at E
  refine (isScatteringLength_iff _).2 ⟨?_, ?_⟩
  · rw [show (squareBarrier γ a ha).range = a from rfl, E.2]
    exact (cosh_pos _).ne'
  · rw [show (squareBarrier γ a ha).range = a from rfl, E.1, E.2, tanh_eq_sinh_div_cosh]
    have := (cosh_pos γ).ne'
    field_simp

end PhysicsMath.QuantumMechanics.PotentialScattering
