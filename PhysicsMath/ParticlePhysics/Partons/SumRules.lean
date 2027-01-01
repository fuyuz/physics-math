module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import PhysicsMath.ParticlePhysics.Partons.PartonModel
public import PhysicsMath.ParticlePhysics.QuarkModel.Quarks

/-!
# What the densities of the proton have to add up to

The proton has the densities `u, ū, d, d̄, s, s̄` of the light quarks and antiquarks and `g` of
the neutral constituents. The quark model fixes the net numbers `∫(u - ū) = 2`,
`∫(d - d̄) = 1`, `∫(s - s̄) = 0`, and all constituents together carry the whole momentum. It
follows that the proton has the charge and the baryon number `1`. With the symmetry of isospin,
which gives the densities of the neutron, `¼ ≤ F₂ⁿ/F₂ᵖ ≤ 4` (Nachtmann) and
`∫(F₂ᵖ - F₂ⁿ)/x = ⅓ + ⅔ ∫(ū - d̄)` (Gottfried). The momentum of the quarks is
`(9/5) ∫(F₂ᵖ + F₂ⁿ) + (3/5) S`, `S` the momentum of the strange quarks. For example, the
integrals `0.18` and `0.12` (rounded values of the size that experiments find) give `0.54 + 0.6 S`,
so that the rest, `0.46 - 0.6 S`, is carried by particles without charge, the gluons.

## Physical assumptions
The parton model (`PartonModel.lean`). The net numbers of the quarks, a structure taken from the
quark model, and the momentum sum are the conditions `IsProton`. The symmetry of isospin, in the
form of `PartonDensities.neutron`. The values of the integrals of `F₂` are measured (input,
rounded).

## Main definitions
- `PartonDensities`, `IsProton`, `PartonDensities.neutron`
- `protonF₂`: `F₂` of the densities

## Main results
- `IsProton.charge_eq_one`, `IsProton.baryonNumber_eq_one`
- `nachtmann`, `four_mul_neutron_eq_iff`
- `IsProton.gottfried`
- `IsProton.quarkMomentum_eq`, `IsProton.gluonMomentum_eq_of_integral_F₂`

## Not covered
Heavy quarks, the dependence on `Q²` (see `Splitting.lean`).

## References
- R. P. Feynman, *Very High-Energy Collisions of Hadrons*, Phys. Rev. Lett. 23, 1415 (1969)
- J. D. Bjorken, E. A. Paschos, *Inelastic Electron-Proton and γ-Proton Scattering and the
  Structure of the Nucleon*, Phys. Rev. 185, 1975 (1969)
- O. Nachtmann, *Inequalities for structure functions of deep inelastic lepton-nucleon
  scattering*, Nucl. Phys. B 38, 397 (1972)
- K. Gottfried, *Sum Rule for High-Energy Electron-Proton Scattering*, Phys. Rev. Lett. 18, 1174
  (1967)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open MeasureTheory Set PhysicsMath.ParticlePhysics.QuarkModel

/-- The densities of the light quarks and antiquarks and of the neutral constituents `g`. -/
structure PartonDensities where
  /-- Up quarks. -/
  u : ℝ → ℝ
  /-- Up antiquarks. -/
  ubar : ℝ → ℝ
  /-- Down quarks. -/
  d : ℝ → ℝ
  /-- Down antiquarks. -/
  dbar : ℝ → ℝ
  /-- Strange quarks. -/
  s : ℝ → ℝ
  /-- Strange antiquarks. -/
  sbar : ℝ → ℝ
  /-- Neutral constituents (gluons). -/
  g : ℝ → ℝ

/-- **The densities of a proton**: parton densities with the net numbers of the quark model, whose
momenta add up to that of the proton. -/
structure IsProton (P : PartonDensities) : Prop where
  /-- Each is a parton density. -/
  u : IsPartonDensity P.u
  /-- Each is a parton density. -/
  ubar : IsPartonDensity P.ubar
  /-- Each is a parton density. -/
  d : IsPartonDensity P.d
  /-- Each is a parton density. -/
  dbar : IsPartonDensity P.dbar
  /-- Each is a parton density. -/
  s : IsPartonDensity P.s
  /-- Each is a parton density. -/
  sbar : IsPartonDensity P.sbar
  /-- Each is a parton density. -/
  g : IsPartonDensity P.g
  /-- The net number of up quarks is finite … -/
  integrable_u : IntegrableOn (fun x => P.u x - P.ubar x) (Ioo 0 1)
  /-- … and so is that of down quarks … -/
  integrable_d : IntegrableOn (fun x => P.d x - P.dbar x) (Ioo 0 1)
  /-- … and of strange quarks. -/
  integrable_s : IntegrableOn (fun x => P.s x - P.sbar x) (Ioo 0 1)
  /-- Two more up quarks than up antiquarks. -/
  number_u : ∫ x in Ioo (0 : ℝ) 1, (P.u x - P.ubar x) = 2
  /-- One more down quark than down antiquarks. -/
  number_d : ∫ x in Ioo (0 : ℝ) 1, (P.d x - P.dbar x) = 1
  /-- As many strange quarks as antiquarks. -/
  number_s : ∫ x in Ioo (0 : ℝ) 1, (P.s x - P.sbar x) = 0
  /-- The constituents carry the whole momentum. -/
  momentum : (∫ x in Ioo (0 : ℝ) 1, x * (P.u x + P.ubar x + P.d x + P.dbar x + P.s x + P.sbar x))
    + ∫ x in Ioo (0 : ℝ) 1, x * P.g x = 1

/-- The net numbers of the quarks `u`, `d`, `s`. -/
noncomputable def PartonDensities.netNumber (P : PartonDensities) : Fin 3 → ℝ :=
  ![∫ x in Ioo (0 : ℝ) 1, (P.u x - P.ubar x), ∫ x in Ioo (0 : ℝ) 1, (P.d x - P.dbar x),
    ∫ x in Ioo (0 : ℝ) 1, (P.s x - P.sbar x)]

/-- **The charge of the proton is `1`.** -/
theorem IsProton.charge_eq_one {P : PartonDensities} (h : IsProton P) :
    ∑ i, quarkCharge i * P.netNumber i = 1 := by
  simp only [PartonDensities.netNumber, quarkCharge, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, h.number_u, h.number_d, h.number_s]
  norm_num

/-- **The baryon number of the proton is `1`.** -/
theorem IsProton.baryonNumber_eq_one {P : PartonDensities} (h : IsProton P) :
    ∑ i, (1 / 3 : ℝ) * P.netNumber i = 1 := by
  simp only [PartonDensities.netNumber, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, h.number_u, h.number_d, h.number_s]
  norm_num

/-! ### The structure function and isospin -/

/-- The charges of `u, ū, d, d̄, s, s̄`. -/
noncomputable def flavourCharge : Fin 6 → ℝ :=
  ![quarkCharge 0, -quarkCharge 0, quarkCharge 1, -quarkCharge 1, quarkCharge 2,
    -quarkCharge 2]

/-- **`F₂` of the densities**, that of the parton model for the six kinds of quarks. -/
noncomputable def protonF₂ (P : PartonDensities) : ℝ → ℝ :=
  partonF₂ flavourCharge ![P.u, P.ubar, P.d, P.dbar, P.s, P.sbar]

theorem protonF₂_eq (P : PartonDensities) (x : ℝ) :
    protonF₂ P x = x * (4 / 9 * (P.u x + P.ubar x) + 1 / 9 * (P.d x + P.dbar x)
      + 1 / 9 * (P.s x + P.sbar x)) := by
  simp only [protonF₂, partonF₂, flavourCharge, quarkCharge, Fin.sum_univ_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- **Isospin**: the densities of the neutron are those of the proton with up and down
exchanged. -/
def PartonDensities.neutron (P : PartonDensities) : PartonDensities :=
  ⟨P.d, P.dbar, P.u, P.ubar, P.s, P.sbar, P.g⟩

/-- **Nachtmann's inequalities**: `¼ ≤ F₂ⁿ/F₂ᵖ ≤ 4`, at every `x`. -/
theorem nachtmann {P : PartonDensities} (h : IsProton P) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    protonF₂ P x ≤ 4 * protonF₂ P.neutron x ∧ protonF₂ P.neutron x ≤ 4 * protonF₂ P x := by
  have h1 := h.u.nonneg x hx
  have h2 := h.ubar.nonneg x hx
  have h3 := h.d.nonneg x hx
  have h4 := h.dbar.nonneg x hx
  have h5 := h.s.nonneg x hx
  have h6 := h.sbar.nonneg x hx
  have h0 : 0 ≤ x := hx.1.le
  simp only [protonF₂_eq, PartonDensities.neutron]
  constructor
  · have := mul_nonneg h0 (show 0 ≤ 15 / 9 * (P.d x + P.dbar x) + 3 / 9 * (P.s x + P.sbar x) by
      positivity)
    linear_combination this
  · have := mul_nonneg h0 (show 0 ≤ 15 / 9 * (P.u x + P.ubar x) + 3 / 9 * (P.s x + P.sbar x) by
      positivity)
    linear_combination this

/-- The lower bound `F₂ⁿ = F₂ᵖ/4` is reached only where there are no quarks but `u` and `ū`. -/
theorem four_mul_neutron_eq_iff {P : PartonDensities} (h : IsProton P) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    4 * protonF₂ P.neutron x = protonF₂ P x
      ↔ P.d x = 0 ∧ P.dbar x = 0 ∧ P.s x = 0 ∧ P.sbar x = 0 := by
  have h3 := h.d.nonneg x hx
  have h4 := h.dbar.nonneg x hx
  have h5 := h.s.nonneg x hx
  have h6 := h.sbar.nonneg x hx
  have e : 4 * protonF₂ P.neutron x - protonF₂ P x
      = x * (15 / 9 * (P.d x + P.dbar x) + 3 / 9 * (P.s x + P.sbar x)) := by
    simp only [protonF₂_eq, PartonDensities.neutron]
    ring
  rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right hx.1.ne']
  constructor
  · intro h0
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b, c, d⟩
    rw [a, b, c, d]
    ring

/-- **Gottfried's sum rule**: `∫ (F₂ᵖ - F₂ⁿ)/x = ⅓ + ⅔ ∫ (ū - d̄)`, if `ū - d̄` is integrable, that
is, if the difference of the numbers of these antiquarks is finite. -/
theorem IsProton.gottfried {P : PartonDensities} (h : IsProton P)
    (hsea : IntegrableOn (fun x => P.ubar x - P.dbar x) (Ioo 0 1)) :
    ∫ x in Ioo (0 : ℝ) 1, (protonF₂ P x - protonF₂ P.neutron x) / x
      = 1 / 3 + 2 / 3 * ∫ x in Ioo (0 : ℝ) 1, (P.ubar x - P.dbar x) := by
  have e : ∀ x ∈ Ioo (0 : ℝ) 1, (protonF₂ P x - protonF₂ P.neutron x) / x
      = 1 / 3 * ((P.u x - P.ubar x) - (P.d x - P.dbar x)) + 2 / 3 * (P.ubar x - P.dbar x) := by
    intro x hx
    simp only [protonF₂_eq, PartonDensities.neutron]
    have := hx.1.ne'
    field_simp
    ring
  have hud : IntegrableOn (fun x => (P.u x - P.ubar x) - (P.d x - P.dbar x)) (Ioo 0 1) :=
    h.integrable_u.sub h.integrable_d
  rw [setIntegral_congr_fun measurableSet_Ioo e,
    integral_add (hud.const_mul _) (hsea.const_mul _), integral_const_mul, integral_const_mul,
    integral_sub h.integrable_u h.integrable_d, h.number_u, h.number_d]
  norm_num

/-! ### The momentum of the neutral constituents -/

/-- The momentum of all quarks and antiquarks. -/
noncomputable def PartonDensities.quarkMomentum (P : PartonDensities) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, x * (P.u x + P.ubar x + P.d x + P.dbar x + P.s x + P.sbar x)

/-- The momentum of the strange quarks and antiquarks. -/
noncomputable def PartonDensities.strangeMomentum (P : PartonDensities) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, x * (P.s x + P.sbar x)

private theorem integrable_momentum {f g : ℝ → ℝ} (hf : IsPartonDensity f)
    (hg : IsPartonDensity g) : IntegrableOn (fun x => x * (f x + g x)) (Ioo 0 1) := by
  simp only [mul_add]
  exact hf.integrable_mul.add hg.integrable_mul

private theorem integral_combination {f g k : ℝ → ℝ} (hf : IntegrableOn f (Ioo 0 1))
    (hg : IntegrableOn g (Ioo 0 1)) (hk : IntegrableOn k (Ioo 0 1)) (a b c : ℝ) :
    ∫ x in Ioo (0 : ℝ) 1, (a * f x + b * g x + c * k x)
      = a * (∫ x in Ioo (0 : ℝ) 1, f x) + b * (∫ x in Ioo (0 : ℝ) 1, g x)
        + c * ∫ x in Ioo (0 : ℝ) 1, k x := by
  have h1 : IntegrableOn (fun x => a * f x + b * g x) (Ioo 0 1) :=
    (hf.const_mul a).add (hg.const_mul b)
  rw [integral_add h1 (hk.const_mul c), integral_add (hf.const_mul a) (hg.const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- **The momentum of the quarks**: `(9/5) ∫ (F₂ᵖ + F₂ⁿ) + (3/5) S`, where `S` is that of the
strange quarks. -/
theorem IsProton.quarkMomentum_eq {P : PartonDensities} (h : IsProton P) :
    P.quarkMomentum = 9 / 5 * ((∫ x in Ioo (0 : ℝ) 1, protonF₂ P x)
      + ∫ x in Ioo (0 : ℝ) 1, protonF₂ P.neutron x) + 3 / 5 * P.strangeMomentum := by
  have hU := integrable_momentum h.u h.ubar
  have hD := integrable_momentum h.d h.dbar
  have hS := integrable_momentum h.s h.sbar
  have e1 : ∀ x : ℝ, protonF₂ P x = 4 / 9 * (x * (P.u x + P.ubar x))
      + 1 / 9 * (x * (P.d x + P.dbar x)) + 1 / 9 * (x * (P.s x + P.sbar x)) := fun x => by
    rw [protonF₂_eq]
    ring
  have e2 : ∀ x : ℝ, protonF₂ P.neutron x = 1 / 9 * (x * (P.u x + P.ubar x))
      + 4 / 9 * (x * (P.d x + P.dbar x)) + 1 / 9 * (x * (P.s x + P.sbar x)) := fun x => by
    simp only [protonF₂_eq, PartonDensities.neutron]
    ring
  have e3 : ∀ x : ℝ, x * (P.u x + P.ubar x + P.d x + P.dbar x + P.s x + P.sbar x)
      = 1 * (x * (P.u x + P.ubar x)) + 1 * (x * (P.d x + P.dbar x))
        + 1 * (x * (P.s x + P.sbar x)) := fun x => by ring
  simp only [PartonDensities.quarkMomentum, PartonDensities.strangeMomentum, e1, e2, e3]
  rw [integral_combination hU hD hS, integral_combination hU hD hS,
    integral_combination hU hD hS]
  ring

/-- **Almost half of the momentum is carried by particles without charge**: with the integrals
`0.18` and `0.12`, rounded values that serve as an example, the neutral constituents carry
`0.46 - (3/5) S`. -/
theorem IsProton.gluonMomentum_eq_of_integral_F₂ {P : PartonDensities} (h : IsProton P)
    (hp : ∫ x in Ioo (0 : ℝ) 1, protonF₂ P x = 18 / 100)
    (hn : ∫ x in Ioo (0 : ℝ) 1, protonF₂ P.neutron x = 12 / 100) :
    ∫ x in Ioo (0 : ℝ) 1, x * P.g x = 23 / 50 - 3 / 5 * P.strangeMomentum := by
  have h1 := h.quarkMomentum_eq
  rw [hp, hn, PartonDensities.quarkMomentum] at h1
  linear_combination h.momentum - h1

end PhysicsMath.ParticlePhysics.Partons
