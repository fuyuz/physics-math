module

public import PhysicsMath.Mathematics.LinearDifferentialInequality
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.ConservedExistence
public import PhysicsMath.StatisticalMechanics.EnzymeKinetics.MichaelisMenten
public import PhysicsMath.StatisticalMechanics.SelfOrganization.ReactionNetworks.Kinetics

/-!
# Michaelis and Menten from mass action

The closed reaction network `E + S ⇌ C → E + P` of enzyme, substrate, complex and product, started
with the enzyme `e₀`, the substrate `s₀` and nothing else. The substrate is used up, so there is no
stationary state. But the complex is soon near the value `e₀ s/(K_M + s)` that belongs to the
**present** concentration `s` of substrate, if there is little enzyme:

`|c - e₀ s/(K_M + s)| ≤ e₀ e^{-λt} + e₀²/K_M`, `λ = k₋₁ + k₂`,

and the rate `k₂ c` of product is that of Michaelis and Menten.

## Physical assumptions
The law of mass action (`SelfOrganization/ReactionNetworks/Postulates.lean`). The network and the
initial concentrations are inputs that describe the system.

## Main definitions
- `enzymeNetwork k₁ km k₂`: the reactions; the species are `0 = E`, `1 = S`, `2 = C`, `3 = P`

## Main results
- `complex_sub_le`: **the bound**
- `rate_product_sub_le`: the same for the rate of product
- `exists_enzymeNetwork_solution`: the equations have a solution

Not covered: the correction of the second order in `e₀`, reverse reaction of the product.

## References
- K. A. Johnson, R. S. Goody, *The Original Michaelis Constant: Translation of the 1913
  Michaelis–Menten Paper*, Biochemistry **50**, 8264 (2011), doi 10.1021/bi201284u
-/

@[expose] public section

open Set Real

namespace PhysicsMath.StatisticalMechanics.EnzymeKinetics

open SelfOrganization Mathematics

variable {k₁ km k₂ e₀ s₀ : ℝ}

/-- **The network** `E + S → C`, `C → E + S`, `C → E + P` with the rate constants `k₁`, `km`,
`k₂`. -/
def enzymeNetwork (k₁ km k₂ : ℝ) (hk₁ : 0 < k₁) (hkm : 0 < km) (hk₂ : 0 < k₂) :
    Network (Fin 4) (Fin 3) where
  reactant := ![![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0]]
  product := ![![0, 0, 1, 0], ![1, 1, 0, 0], ![1, 0, 0, 1]]
  rate := ![k₁, km, k₂]
  rate_pos r := by fin_cases r <;> assumption

/-- The initial concentrations: enzyme and substrate only. -/
def enzymeStart (e₀ s₀ : ℝ) : Fin 4 → ℝ := ![e₀, s₀, 0, 0]

variable {hk₁ : 0 < k₁} {hkm : 0 < km} {hk₂ : 0 < k₂} {c : ℝ → Fin 4 → ℝ}

private theorem massActionField_substrate (x : Fin 4 → ℝ) :
    (enzymeNetwork k₁ km k₂ hk₁ hkm hk₂).massActionField x 1
      = -(k₁ * x 0 * x 1) + km * x 2 := by
  simp [Network.massActionField, Network.massActionRate, Network.reactionVector, enzymeNetwork,
    Fin.sum_univ_three, Fin.prod_univ_four]
  ring

private theorem massActionField_complex (x : Fin 4 → ℝ) :
    (enzymeNetwork k₁ km k₂ hk₁ hkm hk₂).massActionField x 2
      = k₁ * x 0 * x 1 - (km + k₂) * x 2 := by
  simp [Network.massActionField, Network.massActionRate, Network.reactionVector, enzymeNetwork,
    Fin.sum_univ_three, Fin.prod_univ_four]
  ring

private theorem massActionField_product (x : Fin 4 → ℝ) :
    (enzymeNetwork k₁ km k₂ hk₁ hkm hk₂).massActionField x 3 = k₂ * x 2 := by
  simp [Network.massActionField, Network.massActionRate, Network.reactionVector, enzymeNetwork,
    Fin.sum_univ_three, Fin.prod_univ_four]

/-- The equations of the network have a solution for all times. -/
theorem exists_enzymeNetwork_solution (hk₁ : 0 < k₁) (hkm : 0 < km) (hk₂ : 0 < k₂)
    (he : 0 ≤ e₀) (hs : 0 ≤ s₀) :
    ∃ c : ℝ → Fin 4 → ℝ, c 0 = enzymeStart e₀ s₀
      ∧ (enzymeNetwork k₁ km k₂ hk₁ hkm hk₂).ObeysMassAction c :=
  exists_obeysMassAction_of_conservationLaw _ (w := ![1, 1, 2, 1])
    (fun s => by fin_cases s <;> norm_num)
    (fun r => by
      fin_cases r <;> simp [Network.reactionVector, enzymeNetwork, Fin.sum_univ_four] <;> norm_num)
    (fun s => by fin_cases s <;> simp [enzymeStart, he, hs])

/-- The enzyme is conserved: `E + C = e₀`. -/
theorem enzyme_conserved (hc : (enzymeNetwork k₁ km k₂ hk₁ hkm hk₂).ObeysMassAction c)
    (h0 : c 0 = enzymeStart e₀ s₀) {t : ℝ} (ht : 0 ≤ t) : c t 0 + c t 2 = e₀ := by
  have h := hc.conservation_law (w := ![1, 0, 1, 0])
    (fun r => by
      fin_cases r <;> simp [Network.reactionVector, enzymeNetwork, Fin.sum_univ_four]) ht
  simpa [Fin.sum_univ_four, h0, enzymeStart] using h

/-- The bound `k₁ e₀²` on the term that drives the complex away from its quasi-stationary value,
for a rate `g` of change of the substrate with `-k₁ e₀ s ≤ g ≤ k₋₁ e₀`. -/
private theorem abs_forcing_le {k₁ km K e₀ s g : ℝ} (hk₁ : 0 < k₁) (hK0 : 0 < K)
    (hkmK : km ≤ k₁ * K) (he : 0 ≤ e₀) (hs : 0 ≤ s) (hup : g ≤ km * e₀)
    (hlo : -(k₁ * e₀ * s) ≤ g) : |(-(e₀ * K * g / (K + s) ^ 2))| ≤ k₁ * e₀ ^ 2 := by
  have hD : 0 < (K + s) ^ 2 := by positivity
  have hb1 : K * (km * e₀) ≤ k₁ * e₀ * (K + s) ^ 2 := by
    have h1 : K * (km * e₀) ≤ K * (k₁ * K * e₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkmK he) hK0.le
    have h2 : K ^ 2 ≤ (K + s) ^ 2 := pow_le_pow_left₀ hK0.le (le_add_of_nonneg_right hs) 2
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hk₁.le he)
    linear_combination h1 + h3
  have hb2 : K * (k₁ * e₀ * s) ≤ k₁ * e₀ * (K + s) ^ 2 := by
    have h1 : K * s ≤ (K + s) ^ 2 := by
      have h2 : 0 ≤ K * s := mul_nonneg hK0.le hs
      linear_combination h2 + sq_nonneg K + sq_nonneg s
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hk₁.le he)
    linear_combination h3
  have habs : K * |g| ≤ k₁ * e₀ * (K + s) ^ 2 := by
    rcases abs_cases g with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]
      exact (mul_le_mul_of_nonneg_left hup hK0.le).trans hb1
    · rw [h]
      exact (mul_le_mul_of_nonneg_left (neg_le.1 hlo) hK0.le).trans hb2
  rw [abs_neg, abs_div, abs_of_pos hD, abs_mul, abs_mul, abs_of_nonneg he, abs_of_pos hK0,
    div_le_iff₀ hD]
  have h := mul_le_mul_of_nonneg_left habs he
  linear_combination h

/-- **The complex stays near its quasi-stationary value**: for all `t ≥ 0`,
`|c - e₀ s/(K_M + s)| ≤ e₀ e^{-(k₋₁ + k₂) t} + e₀²/K_M`, where `s` is the concentration of
substrate at the time `t`. -/
theorem complex_sub_le (hc : (enzymeNetwork k₁ km k₂ hk₁ hkm hk₂).ObeysMassAction c)
    (h0 : c 0 = enzymeStart e₀ s₀) (he : 0 ≤ e₀) (hs : 0 ≤ s₀) {t : ℝ} (ht : 0 ≤ t) :
    |c t 2 - e₀ * c t 1 / (michaelisConstant k₁ km k₂ + c t 1)|
      ≤ e₀ * exp (-(km + k₂) * t) + e₀ ^ 2 / michaelisConstant k₁ km k₂ := by
  set K := michaelisConstant k₁ km k₂ with hK
  have hK0 : 0 < K := div_pos (add_pos hkm hk₂) hk₁
  have hkK : k₁ * K = km + k₂ := by
    rw [hK, michaelisConstant]
    field_simp
  have hnn : ∀ u, 0 ≤ u → ∀ i, 0 ≤ c u i := fun u hu i =>
    hc.nonneg (fun j => by fin_cases j <;> simp [h0, enzymeStart, he, hs]) hu i
  -- the substrate changes at the rate `g`, the distance `z` from the quasi-stationary value obeys
  -- `z' = -k₁ (K + s) z - e₀ K g/(K + s)²`
  set g : ℝ → ℝ := fun u => -(k₁ * c u 0 * c u 1) + km * c u 2 with hg
  set z : ℝ → ℝ := fun u => c u 2 - e₀ * c u 1 / (K + c u 1) with hz
  have hcomp : ∀ u ∈ Ici (0 : ℝ), ∀ i,
      HasDerivWithinAt (fun u => c u i)
        ((enzymeNetwork k₁ km k₂ hk₁ hkm hk₂).massActionField (c u) i) (Ici 0) u :=
    fun u hu i => hasDerivWithinAt_pi.1 (hc u hu) i
  have hzd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt z
      (-(k₁ * (K + c u 1)) * z u + -(e₀ * K * g u / (K + c u 1) ^ 2)) (Ici 0) u := by
    intro u hu
    have h1 := hcomp u hu 1
    have h2 := hcomp u hu 2
    rw [massActionField_substrate] at h1
    rw [massActionField_complex] at h2
    have hne : K + c u 1 ≠ 0 := (add_pos_of_pos_of_nonneg hK0 (hnn u hu 1)).ne'
    refine (h2.sub ((h1.const_mul e₀).fun_div (h1.const_add K) hne)).congr_deriv ?_
    have hE : c u 0 = e₀ - c u 2 := by
      have := enzyme_conserved hc h0 hu
      linarith
    have hm : km + k₂ = k₁ * K := hkK.symm
    simp only [hz, hg, hm, hE]
    field_simp
    ring
  have hforce : ∀ u ∈ Ici (0 : ℝ), |(-(e₀ * K * g u / (K + c u 1) ^ 2))| ≤ k₁ * e₀ ^ 2 := by
    intro u hu
    have hcons := enzyme_conserved hc h0 hu
    have hC := hnn u hu 2
    refine abs_forcing_le (km := km) hk₁ hK0 (by linarith) he (hnn u hu 1) ?_ ?_
    · have h1 : 0 ≤ k₁ * c u 0 * c u 1 := by
        have := hnn u hu 0
        have := hnn u hu 1
        positivity
      have h2 : km * c u 2 ≤ km * e₀ :=
        mul_le_mul_of_nonneg_left (by linarith [hnn u hu 0]) hkm.le
      simp only [hg]
      linarith
    · have h1 : k₁ * c u 0 * c u 1 ≤ k₁ * e₀ * c u 1 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hk₁.le) (hnn u hu 1)
      have h2 : 0 ≤ km * c u 2 := mul_nonneg hkm.le hC
      simp only [hg]
      linarith
  have h := abs_le_of_hasDerivWithinAt_neg_mul_add (y := z) (lam := km + k₂)
    (add_pos hkm hk₂) hzd (fun u hu => by
      rw [mul_add, hkK]
      exact le_add_of_nonneg_right (mul_nonneg hk₁.le (hnn u hu 1))) hforce ht
  refine h.trans (add_le_add ?_ ?_)
  · have hz0 : |z 0| ≤ e₀ := by
      have h1 : z 0 = -(e₀ * (s₀ / (K + s₀))) := by
        simp [hz, h0, enzymeStart, mul_div_assoc]
      have h2 : 0 ≤ s₀ / (K + s₀) := div_nonneg hs (by positivity)
      have h3 : s₀ / (K + s₀) ≤ 1 :=
        (div_le_one (add_pos_of_pos_of_nonneg hK0 hs)).2 (le_add_of_nonneg_left hK0.le)
      rw [h1, abs_neg, abs_of_nonneg (mul_nonneg he h2)]
      exact mul_le_of_le_one_right he h3
    exact mul_le_mul_of_nonneg_right hz0 (exp_pos _).le
  · have h1 : k₁ * e₀ ^ 2 / (km + k₂) = e₀ ^ 2 / K := by
      rw [← hkK]
      field_simp
    rw [h1]
    exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (exp_pos _).le)

/-- **The rate of product is that of Michaelis and Menten** up to the same error times `k₂`. -/
theorem rate_product_sub_le (hc : (enzymeNetwork k₁ km k₂ hk₁ hkm hk₂).ObeysMassAction c)
    (h0 : c 0 = enzymeStart e₀ s₀) (he : 0 ≤ e₀) (hs : 0 ≤ s₀) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun u => c u 3) (k₂ * c t 2) (Ici 0) t ∧
      |k₂ * c t 2 - k₂ * e₀ * c t 1 / (michaelisConstant k₁ km k₂ + c t 1)|
        ≤ k₂ * (e₀ * exp (-(km + k₂) * t) + e₀ ^ 2 / michaelisConstant k₁ km k₂) := by
  have hd := hasDerivWithinAt_pi.1 (hc t ht) 3
  rw [massActionField_product] at hd
  refine ⟨hd, ?_⟩
  have h : k₂ * c t 2 - k₂ * e₀ * c t 1 / (michaelisConstant k₁ km k₂ + c t 1)
      = k₂ * (c t 2 - e₀ * c t 1 / (michaelisConstant k₁ km k₂ + c t 1)) := by ring
  rw [h, abs_mul, abs_of_pos hk₂]
  exact mul_le_mul_of_nonneg_left (complex_sub_le hc h0 he hs ht) hk₂.le

end PhysicsMath.StatisticalMechanics.EnzymeKinetics
