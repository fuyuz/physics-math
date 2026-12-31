module

public import PhysicsMath.CondensedMatter.TunnelJunctions.MetalJunction

/-!
# Esaki's diode

A p–n junction between two degenerate semiconductors is so thin that electrons tunnel through it.
On the n side the conduction band is filled up to `ζ_n` above its edge, on the p side the valence
band is empty down to `ζ_p` below its edge. A forward voltage `V` raises the n side by `eV`: its
band starts at `eV - ζ_n`, the other one ends at `ζ_p` (energies from the chemical potential of the
p side). Tunnelling takes place at the energies where both bands have states and the occupations
differ. At `T = 0` and with constant densities of states, the current for `0 ≤ eV` is

`I = g max(0, min(eV, ζ_n, ζ_p, ζ_n + ζ_p - eV))`.

It rises, stays, **falls** and vanishes for `eV ≥ ζ_n + ζ_p`, where the two bands no longer
overlap; in the reverse direction it is `g eV`.

## Physical assumptions
- Those of `MetalJunction.lean` at `T = 0`; two bands with constant densities of states and the
  positions of the chemical potential in them: inputs that describe the system.
- The ordinary diffusion current of the junction, which sets in at higher forward voltage, is left
  out.

## Main definitions
- `esakiDensity`, `esakiCurrent`

## Main results
- `esakiCurrent_eq`, `esakiCurrent_eq_zero`, `esakiCurrent_reverse`
- `esakiCurrent_falling`, `hasDerivAt_esakiCurrent`: **negative differential conductance**

## References
- L. Esaki, *New Phenomenon in Narrow Germanium p-n Junctions*, Phys. Rev. **109**, 603 (1958),
  doi 10.1103/PhysRev.109.603
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TunnelJunctions

open Real MeasureTheory Set Filter
open scoped Topology

/-- The product of the two densities of states when the n side is raised by `U = eV`: one where
both bands have states, `U - ζ_n ≤ E ≤ ζ_p`, and zero elsewhere. -/
noncomputable def esakiDensity (ζn ζp U : ℝ) : ℝ → ℝ := (Icc (U - ζn) ζp).indicator 1

/-- **The current of Esaki's diode** at `T = 0`. -/
noncomputable def esakiCurrent (g e ζn ζp V : ℝ) : ℝ :=
  tunnelCurrentZero g e (esakiDensity ζn ζp (e * V)) V

variable {g e ζn ζp V : ℝ}

private theorem setIntegral_esakiDensity (ζn ζp U a b : ℝ) :
    ∫ E in Ioc a b, esakiDensity ζn ζp U E = max (min b ζp - max a (U - ζn)) 0 := by
  have h : (esakiDensity ζn ζp U) =ᵐ[volume] (Ioc (U - ζn) ζp).indicator 1 :=
    indicator_ae_eq_of_ae_eq_set Ioc_ae_eq_Icc.symm
  rw [integral_congr_ae (ae_restrict_of_ae h), setIntegral_indicator measurableSet_Ioc,
    Ioc_inter_Ioc]
  simp [Real.volume_real_Ioc]

/-- **The characteristic in the forward direction.** -/
theorem esakiCurrent_eq (g ζn ζp : ℝ) (hV : 0 ≤ e * V) :
    esakiCurrent g e ζn ζp V
      = g * max 0 (min (e * V) (min ζn (min ζp (ζn + ζp - e * V)))) := by
  have overlap : max (min (e * V) ζp - max 0 (e * V - ζn)) 0
      = max 0 (min (e * V) (min ζn (min ζp (ζn + ζp - e * V)))) := by
    rw [max_comm]
    congr 1
    simp only [min_def, max_def]
    split_ifs <;> linarith
  rw [esakiCurrent, tunnelCurrentZero, intervalIntegral.integral_of_le hV,
    setIntegral_esakiDensity, overlap]

/-- **Beyond `eV = ζ_n + ζ_p` no current flows**: the bands do not overlap. -/
theorem esakiCurrent_eq_zero (g : ℝ) (hV : ζn + ζp ≤ e * V) :
    esakiCurrent g e ζn ζp V = 0 := by
  have h : ζp ≤ e * V - ζn := le_sub_iff_add_le'.2 hV
  rw [esakiCurrent, tunnelCurrentZero, intervalIntegral.intervalIntegral_eq_integral_uIoc, uIoc,
    setIntegral_esakiDensity, max_eq_right, smul_zero, mul_zero]
  exact sub_nonpos.2 ((min_le_right _ _).trans (h.trans (le_max_right _ _)))

/-- **In the reverse direction** the current is that of a resistance, `g eV`. -/
theorem esakiCurrent_reverse (g : ℝ) (hn : 0 ≤ ζn) (hp : 0 ≤ ζp) (hV : e * V ≤ 0) :
    esakiCurrent g e ζn ζp V = g * (e * V) := by
  rw [esakiCurrent, tunnelCurrentZero, intervalIntegral.integral_of_ge hV,
    setIntegral_esakiDensity, min_eq_left hp, max_eq_left (sub_le_self (e * V) hn),
    max_eq_left (sub_nonneg.2 hV), zero_sub, neg_neg]

/-- **The falling branch**: `I = g (ζ_n + ζ_p - eV)` for `max(ζ_n, ζ_p) ≤ eV ≤ ζ_n + ζ_p`. -/
theorem esakiCurrent_falling (g : ℝ) (h1 : ζn ≤ e * V)
    (h2 : ζp ≤ e * V) (h3 : e * V ≤ ζn + ζp) :
    esakiCurrent g e ζn ζp V = g * (ζn + ζp - e * V) := by
  have m : min (e * V) (min ζn (min ζp (ζn + ζp - e * V))) = ζn + ζp - e * V := by
    rw [min_eq_right (show ζn + ζp - e * V ≤ ζp by linarith),
      min_eq_right (show ζn + ζp - e * V ≤ ζn by linarith),
      min_eq_right (show ζn + ζp - e * V ≤ e * V by linarith)]
  have hn : 0 ≤ ζn := by linarith
  rw [esakiCurrent_eq g ζn ζp (hn.trans h1), m, max_eq_right (sub_nonneg.2 h3)]

/-- **The differential conductance is negative** there: `dI/dV = -g e`. -/
theorem hasDerivAt_esakiCurrent (g : ℝ) (h1 : ζn < e * V)
    (h2 : ζp < e * V) (h3 : e * V < ζn + ζp) :
    HasDerivAt (esakiCurrent g e ζn ζp) (-(g * e)) V := by
  have line : HasDerivAt (fun V => g * (ζn + ζp - e * V)) (-(g * e)) V :=
    ((((hasDerivAt_id V).const_mul e).const_sub (ζn + ζp)).const_mul g).congr_deriv (by ring)
  have c : Continuous fun V : ℝ => e * V := continuous_const.mul continuous_id
  refine line.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const c).mem_nhds h1,
    (isOpen_lt continuous_const c).mem_nhds h2, (isOpen_lt c continuous_const).mem_nhds h3]
    with W a b d
  exact esakiCurrent_falling g (le_of_lt a) (le_of_lt b) (le_of_lt d)

end PhysicsMath.CondensedMatter.TunnelJunctions
