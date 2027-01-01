module

public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
public import PhysicsMath.CondensedMatter.ElectronTransport.Boltzmann

/-!
# A spin splitter with elliptical Fermi lines

The simplest d-wave altermagnet near `Γ`: the two spins have the bands
`E_s(k) = (ħ²/2m) ((1 + sα) k_x² + (1 - sα) k_y²)`, `s = ±1`, `|α| < 1`, that is
`ħ²k²/2m (1 + sα cos 2φ)`. Each has an elliptical Fermi line, the two ellipses are turned by
`π/2` against each other, and both hold the same density `n`. In the stationary solution of the
Boltzmann equation with the relaxation time `τ` the currents are

`j↑ + j↓ = (2ne²τ/m) E`, `j↑ - j↓ = (2ne²τ/m) α (E_x, -E_y)`,

so the ratio of the spin conductivity to the charge conductivity is exactly `α`, and a field along
the diagonal drives a spin current perpendicular to it.

## Physical assumptions
Inputs that describe the model: the two bands, `ħk̇ = -eE`, and the Boltzmann equation with one
relaxation time for both spins and no spin flips. The equilibrium distribution `f₀ = F(E_s)` is
given by a bounded measurable function `F` that vanishes above some energy (a Fermi sea).

## Main definitions
- `ellipticBand ħ m α s`
- `spinCarrierDensity`, `oneSpinCurrent`: density and current of one spin

## Main results
- `spinCarrierDensity_eq`: **equal densities** of the two spins
- `oneSpinCurrent_eq`: `j_i = n e²τ (1 ± α) E_i/m`
- `elliptic_spin_splitter`: **`σˢ/σ = α`**

## References
- R. González-Hernández et al., *Efficient electrical spin splitter based on nonrelativistic
  collinear antiferromagnetism*, Phys. Rev. Lett. **126**, 127701 (2021)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Altermagnets

open MeasureTheory Set Real
open PhysicsMath.CondensedMatter.ElectronTransport

variable {ħ m α τ e : ℝ} {F : ℝ → ℝ}

/-- The band `(ħ²/2m) ((1 + sα) k_x² + (1 - sα) k_y²)`; `s = 1` is spin up, `s = -1` spin down. -/
noncomputable def ellipticBand (ħ m α s : ℝ) (k : Fin 2 → ℝ) : ℝ :=
  ħ ^ 2 / (2 * m) * ((1 + s * α) * k 0 ^ 2 + (1 - s * α) * k 1 ^ 2)

/-- The number of electrons of one spin per area. -/
noncomputable def spinCarrierDensity (ħ m α s : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ k, F (ellipticBand ħ m α s k) ∂stateMeasure (Fin 2 → ℝ) 2

/-- The velocity `∂E_s/∂k / ħ`. -/
noncomputable def ellipticVelocity (ħ m α s : ℝ) (k : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![ħ / m * (1 + s * α) * k 0, ħ / m * (1 - s * α) * k 1]

/-- `ellipticVelocity` is the velocity `∂E_s/∂k_i / ħ` of the band. -/
theorem ellipticVelocity_eq (hħ : ħ ≠ 0) (s : ℝ) (k : Fin 2 → ℝ) (i : Fin 2) :
    ellipticVelocity ħ m α s k i
      = fderiv ℝ (ellipticBand ħ m α s) k (Pi.single i 1) / ħ := by
  have h0 := (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) k).pow 2
  have h1 := (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) k).pow 2
  have h : HasFDerivAt (ellipticBand ħ m α s) _ k :=
    ((h0.const_mul (1 + s * α)).add (h1.const_mul (1 - s * α))).const_mul (ħ ^ 2 / (2 * m))
  rw [h.fderiv]
  fin_cases i <;> simp [ellipticVelocity] <;> field_simp

/-- The **current density** of the electrons of one spin, of charge `-e`, in Chambers' solution
of the Boltzmann equation in the field `E`. -/
noncomputable def oneSpinCurrent (e ħ m α s τ : ℝ) (F : ℝ → ℝ) (E : Fin 2 → ℝ) : Fin 2 → ℝ :=
  -e • ∫ k, chambers τ (driftFlow (-((e / ħ) • E))) (F ∘ ellipticBand ħ m α s) k
    • ellipticVelocity ħ m α s k ∂stateMeasure (Fin 2 → ℝ) 2

/-- The two bands are mirror images in the diagonal. -/
theorem ellipticBand_neg_spin (s : ℝ) (k : Fin 2 → ℝ) :
    ellipticBand ħ m α (-s) k = ellipticBand ħ m α s (k ∘ Equiv.swap 0 1) := by
  simp [ellipticBand, add_comm, sub_eq_add_neg]

/-- **The two spins have equal densities.** -/
theorem spinCarrierDensity_eq (s : ℝ) :
    spinCarrierDensity ħ m α (-s) F = spinCarrierDensity ħ m α s F := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin 2 => ℝ)
    (Equiv.swap 0 1)).integral_comp' fun k => F (ellipticBand ħ m α s k)
  have e : ∀ k : Fin 2 → ℝ, MeasurableEquiv.piCongrLeft (fun _ : Fin 2 => ℝ) (Equiv.swap 0 1) k
      = k ∘ Equiv.swap 0 1 := by
    intro k
    funext j
    have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin 2 => ℝ) (Equiv.swap 0 1) k
      (Equiv.swap 0 1 j)
    rw [Equiv.swap_apply_self] at h
    exact h
  simp only [e, ← ellipticBand_neg_spin] at h
  rw [spinCarrierDensity, spinCarrierDensity, stateMeasure, integral_smul_measure,
    integral_smul_measure, h]

/-- The Fermi sea and its first moment are integrable: it is bounded. -/
private theorem integrable_fermiSea (hħ : ħ ≠ 0) (hm : 0 < m) {s : ℝ} (hs : |s * α| < 1)
    (hF : Measurable F) {M Emax : ℝ} (hM : ∀ x, |F x| ≤ M) (hE : ∀ x, Emax < x → F x = 0)
    (j : Fin 2) :
    Integrable (fun k => F (ellipticBand ħ m α s k)) (stateMeasure (Fin 2 → ℝ) 2) ∧
      Integrable (fun k => F (ellipticBand ħ m α s k) * k j) (stateMeasure (Fin 2 → ℝ) 2) := by
  set c := ħ ^ 2 / (2 * m) * (1 - |s * α|) with hc
  have hc0 : 0 < c := mul_pos (by positivity) (sub_pos.2 hs)
  set R := √(Emax / c)
  set B := Metric.closedBall (0 : Fin 2 → ℝ) R
  have supp : ∀ k, k ∉ B → F (ellipticBand ħ m α s k) = 0 := by
    intro k hk
    refine hE _ (lt_of_not_ge fun h => hk ?_)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (sqrt_nonneg _)]
    intro i
    refine le_sqrt_of_sq_le ?_
    rw [norm_eq_abs, sq_abs, le_div_iff₀ hc0]
    have low : c * (k 0 ^ 2 + k 1 ^ 2) ≤ ellipticBand ħ m α s k := by
      rw [hc, ellipticBand, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [mul_add]
      refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
        (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      · linarith [neg_abs_le (s * α)]
      · linarith [le_abs_self (s * α)]
    refine le_trans ?_ (low.trans h)
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hc0.le
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have meas : Measurable fun k => F (ellipticBand ħ m α s k) :=
    hF.comp (by unfold ellipticBand; fun_prop)
  have fin : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have key : ∀ f : (Fin 2 → ℝ) → ℝ, Measurable f → (∀ k, k ∉ B → f k = 0) → ∀ C : ℝ,
      (∀ k ∈ B, ‖f k‖ ≤ C) → Integrable f (stateMeasure (Fin 2 → ℝ) 2) := by
    intro f hf h0 C hC
    have on : IntegrableOn f B :=
      IntegrableOn.of_bound fin.lt_top hf.aestronglyMeasurable C
        ((ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ hC))
    exact (on.integrable_of_forall_notMem_eq_zero h0).smul_measure ENNReal.ofReal_ne_top
  refine ⟨key _ meas supp M fun k _ => hM _,
    key _ (meas.mul (measurable_pi_apply j)) (fun k hk => by rw [supp k hk, zero_mul])
      (M * R) fun k hk => ?_⟩
  rw [norm_mul]
  refine mul_le_mul (hM _) ((norm_le_pi_norm k j).trans (mem_closedBall_zero_iff.1 hk))
    (norm_nonneg _) ((abs_nonneg _).trans (hM 0))

private theorem ellipticVelocity_add (s t : ℝ) (k a : Fin 2 → ℝ) :
    ellipticVelocity ħ m α s (k + t • a)
      = ellipticVelocity ħ m α s k + t • ellipticVelocity ħ m α s a := by
  funext j
  fin_cases j <;> simp [ellipticVelocity] <;> ring

/-- The current of the Fermi sea shifted by `t a`: the sea itself carries none. -/
private theorem integral_fermiSea_smul_velocity_shift {s : ℝ}
    (i0 : Integrable (F ∘ ellipticBand ħ m α s) (stateMeasure (Fin 2 → ℝ) 2))
    (i1 : Integrable (fun k => F (ellipticBand ħ m α s k) • ellipticVelocity ħ m α s k)
      (stateMeasure (Fin 2 → ℝ) 2))
    (a : Fin 2 → ℝ) (t : ℝ) :
    ∫ k, F (ellipticBand ħ m α s k) • ellipticVelocity ħ m α s (driftFlow a t k)
        ∂stateMeasure (Fin 2 → ℝ) 2
      = (t * spinCarrierDensity ħ m α s F) • ellipticVelocity ħ m α s a := by
  set μ := stateMeasure (Fin 2 → ℝ) 2 with hμ
  set f₀ : (Fin 2 → ℝ) → ℝ := F ∘ ellipticBand ħ m α s with hf₀
  set v := ellipticVelocity ħ m α s with hv
  change ∫ k, f₀ k • v (k + t • a) ∂μ = _
  change Integrable (fun k => f₀ k • v k) μ at i1
  have odd : ∫ k, f₀ k • v k ∂μ = 0 := by
    have h : ∀ k, f₀ (-k) • v (-k) = -(f₀ k • v k) := by
      intro k
      have e1 : f₀ (-k) = f₀ k := by simp [hf₀, ellipticBand]
      have e2 : v (-k) = -v k := by
        funext j
        fin_cases j <;> simp [hv, ellipticVelocity]
      rw [e1, e2, smul_neg]
    have i := integral_neg_eq_self (fun k => f₀ k • v k) (volume : Measure (Fin 2 → ℝ))
    simp only [h, integral_neg] at i
    rw [hμ, stateMeasure, integral_smul_measure, self_eq_neg.1 i.symm, smul_zero]
  have e1 : (fun k => f₀ k • v (k + t • a)) = fun k => f₀ k • v k + f₀ k • t • v a := by
    funext k
    rw [hv, ellipticVelocity_add, smul_add]
  rw [e1, integral_add i1 (i0.smul_const _), odd, zero_add, integral_smul_const, smul_smul,
    mul_comm]
  simp only [spinCarrierDensity, hf₀, hμ, Function.comp_def]

/-- **The current of one spin**: `j_x = n e²τ (1 + sα) E_x/m`, `j_y = n e²τ (1 - sα) E_y/m`. -/
theorem oneSpinCurrent_eq (hħ : ħ ≠ 0) (hm : 0 < m) (hτ : 0 < τ) {s : ℝ} (hs : |s * α| < 1)
    (hF : Measurable F) {M Emax : ℝ} (hM : ∀ x, |F x| ≤ M) (hE : ∀ x, Emax < x → F x = 0)
    (E : Fin 2 → ℝ) :
    oneSpinCurrent e ħ m α s τ F E
      = (spinCarrierDensity ħ m α s F * e ^ 2 * τ / m)
        • ![(1 + s * α) * E 0, (1 - s * α) * E 1] := by
  set a : Fin 2 → ℝ := -((e / ħ) • E) with ha
  set μ := stateMeasure (Fin 2 → ℝ) 2 with hμ
  set f₀ : (Fin 2 → ℝ) → ℝ := F ∘ ellipticBand ħ m α s with hf₀
  set v := ellipticVelocity ħ m α s with hv
  have : SFinite μ := by
    rw [hμ, stateMeasure]
    infer_instance
  have i0 : Integrable f₀ μ := (integrable_fermiSea hħ hm hs hF hM hE 0).1
  have i1 : Integrable (fun k => f₀ k • v k) μ := by
    refine Integrable.of_eval fun j => ?_
    fin_cases j
    · refine ((integrable_fermiSea hħ hm hs hF hM hE 0).2.const_mul
        (ħ / m * (1 + s * α))).congr (ae_of_all _ fun k => ?_)
      simp [hf₀, hv, ellipticVelocity]
      ring
    · refine ((integrable_fermiSea hħ hm hs hF hM hE 1).2.const_mul
        (ħ / m * (1 - s * α))).congr (ae_of_all _ fun k => ?_)
      simp [hf₀, hv, ellipticVelocity]
      ring
  have add : ∀ (t : ℝ) (k : Fin 2 → ℝ), v (driftFlow a t k) = v k + t • v a := fun t k =>
    ellipticVelocity_add s t k a
  have pres : ∀ t, MeasurePreserving (driftFlow a t) μ μ := fun t => by
    rw [hμ, stateMeasure]
    exact (measurePreserving_add_right volume (t • a)).smul_measure _
  have split : ∀ p : ℝ × (Fin 2 → ℝ),
      (exp (-p.1 / τ) / τ * f₀ p.2) • v (driftFlow a p.1 p.2)
        = (exp (-p.1 / τ) / τ) • (f₀ p.2 • v p.2)
          + (p.1 * (exp (-p.1 / τ) / τ) * f₀ p.2) • v a := by
    intro p
    rw [add, smul_add, mul_smul, smul_smul _ p.1]
    ring_nf
  have int : Integrable (fun p : ℝ × (Fin 2 → ℝ) =>
      (exp (-p.1 / τ) / τ * f₀ p.2) • v (driftFlow a p.1 p.2))
      ((volume.restrict (Ioi 0)).prod μ) := by
    simp only [split]
    exact ((integrableOn_exp_div hτ).smul_prod i1).add
      (((integrableOn_mul_exp_div hτ).mul_prod i0).smul_const (v a))
  have inner : ∀ t : ℝ, ∫ k, f₀ k • v (driftFlow a t k) ∂μ
      = (t * spinCarrierDensity ħ m α s F) • v a :=
    integral_fermiSea_smul_velocity_shift i0 i1 a
  have cur : ∫ k, chambers τ (driftFlow a) f₀ k • v k ∂μ
      = (τ * spinCarrierDensity ħ m α s F) • v a := by
    rw [integral_chambers_smul pres int]
    have e1 : ∀ t : ℝ, (exp (-t / τ) / τ) • ∫ k, f₀ k • v (driftFlow a t k) ∂μ
        = (t * (exp (-t / τ) / τ)) • (spinCarrierDensity ħ m α s F • v a) := by
      intro t
      rw [inner, smul_smul, smul_smul]
      ring_nf
    simp only [e1]
    rw [integral_smul_const, integral_mul_exp_div hτ, smul_smul]
  rw [oneSpinCurrent, cur]
  funext j
  fin_cases j <;> simp [hv, ha, ellipticVelocity] <;> field_simp

/-- **Spin current over charge current is `α`**: the charge current is isotropic,
`j↑ + j↓ = (2ne²τ/m) E`, and the spin current is `j↑ - j↓ = (2ne²τ/m) α (E_x, -E_y)`. -/
theorem elliptic_spin_splitter (hħ : ħ ≠ 0) (hm : 0 < m) (hτ : 0 < τ) (hα : |α| < 1)
    (hF : Measurable F) {M Emax : ℝ} (hM : ∀ x, |F x| ≤ M) (hE : ∀ x, Emax < x → F x = 0)
    (E : Fin 2 → ℝ) :
    let σ := 2 * spinCarrierDensity ħ m α 1 F * e ^ 2 * τ / m
    oneSpinCurrent e ħ m α 1 τ F E + oneSpinCurrent e ħ m α (-1) τ F E = σ • E
      ∧ oneSpinCurrent e ħ m α 1 τ F E - oneSpinCurrent e ħ m α (-1) τ F E
        = (α * σ) • ![E 0, -E 1] := by
  intro σ
  have h1 : |1 * α| < 1 := by rwa [one_mul]
  have h2 : |(-1) * α| < 1 := by rwa [neg_one_mul, abs_neg]
  rw [oneSpinCurrent_eq hħ hm hτ h1 hF hM hE, oneSpinCurrent_eq hħ hm hτ h2 hF hM hE,
    spinCarrierDensity_eq]
  constructor <;> funext j <;> fin_cases j <;> simp [σ] <;> ring

end PhysicsMath.CondensedMatter.Altermagnets
