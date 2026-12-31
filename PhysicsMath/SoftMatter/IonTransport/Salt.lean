module

public import PhysicsMath.Mathematics.ConstantOnClosedInterval
public import PhysicsMath.SoftMatter.IonTransport.NernstPlanck

/-!
# A salt diffuses as a whole

A salt of ions with the charges `±1` in an electroneutral solution, `c₊ = c₋ = c`. Without
electric current the field adjusts so that both ions have the same flux
`-(2 D₊D₋/(D₊ + D₋)) c'`: the faster ion is held back and the slower one is pulled along, and
`c` obeys the equation of diffusion with this constant. Across a contact between two solutions
there is the potential `-((D₊ - D₋)/(D₊ + D₋)) ln(c(L)/c(0))`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Nernst and Planck** for each ion (see `NernstPlanck.lean`), potentials in units of
  `k_B T / e`.
- **Electroneutrality** `c₊ = c₋` (an **approximation** on lengths far above the Debye length)
  and **no electric current** `J₊ = J₋`.

## Main definitions
- `ambipolarDiffusion`

## Main results
- `neutralSalt_flux`, `neutralSalt_field`: the common flux and the field
- `neutralSalt_potential`: **the potential of a contact** between two solutions
- `neutralSalt_density`: the stationary density is linear
- `neutralSalt_diffusion`: **the equation of diffusion** `∂_t c = D ∂_x² c`

## References
- W. Nernst, *Die elektromotorische Wirksamkeit der Jonen*, Z. Phys. Chem. **4U**, 129 (1889),
  doi 10.1515/zpch-1889-0412
-/

@[expose] public section

open Real Set PhysicsMath.Mathematics

namespace PhysicsMath.SoftMatter.IonTransport

variable {Dp Dm J L c cx φx t x : ℝ} {φ φ' n n' : ℝ → ℝ}

/-- **The diffusion constant of a salt**, `2 D₊D₋ / (D₊ + D₋)`. -/
noncomputable def ambipolarDiffusion (Dp Dm : ℝ) : ℝ := 2 * Dp * Dm / (Dp + Dm)

/-- **Without current both ions have the flux** `-(2D₊D₋/(D₊ + D₋)) c'`. -/
theorem neutralSalt_flux (hD : Dp + Dm ≠ 0) (hp : ionFlux Dp 1 c cx φx = J)
    (hm : ionFlux Dm (-1) c cx φx = J) : J = -ambipolarDiffusion Dp Dm * cx := by
  unfold ionFlux at hp hm
  unfold ambipolarDiffusion
  field_simp
  linear_combination -Dm * hp - Dp * hm

/-- **The field of the salt**: `φ' = -((D₊ - D₋)/(D₊ + D₋)) c'/c`. -/
theorem neutralSalt_field (hD : Dp + Dm ≠ 0) (hc : c ≠ 0)
    (h : ionFlux Dp 1 c cx φx = ionFlux Dm (-1) c cx φx) :
    φx = -((Dp - Dm) / (Dp + Dm)) * (cx / c) := by
  unfold ionFlux at h
  field_simp
  linear_combination -h

/-- **The potential of a contact between two solutions**: with a stationary salt and no current,
`φ(L) - φ(0) = -((D₊ - D₋)/(D₊ + D₋)) ln(c(L)/c(0))`. -/
theorem neutralSalt_potential (hD : Dp + Dm ≠ 0) (hL : 0 ≤ L)
    (hp : IsIonProfile Dp 1 J L φ φ' n n') (hm : IsIonProfile Dm (-1) J L φ φ' n n')
    (hn : ∀ x ∈ Icc 0 L, 0 < n x) :
    φ L - φ 0 = -((Dp - Dm) / (Dp + Dm)) * log (n L / n 0) := by
  set k := (Dp - Dm) / (Dp + Dm)
  have hd : ∀ x ∈ Ioo 0 L, HasDerivAt (fun x => φ x + k * log (n x)) 0 x := fun x hx => by
    have hx0 := (hn x (Ioo_subset_Icc_self hx)).ne'
    refine ((hp.hasDerivAt_potential x hx).add
      (((hp.hasDerivAt_density x hx).log hx0).const_mul k)).congr_deriv ?_
    rw [neutralSalt_field hD hx0 ((hp.flux x hx).trans (hm.flux x hx).symm)]
    ring
  have e := eq_left_of_hasDerivAt_zero (hp.continuousOn_potential.add
    (continuousOn_const.mul (hp.continuousOn_density.log fun x hx => (hn x hx).ne'))) hd
    (right_mem_Icc.2 hL)
  simp only [Pi.add_apply, Pi.mul_apply] at e
  rw [log_div (hn L (right_mem_Icc.2 hL)).ne' (hn 0 (left_mem_Icc.2 hL)).ne']
  linear_combination e

/-- The stationary density of a salt without current is linear. -/
theorem neutralSalt_density (hD : Dp + Dm ≠ 0) (hDp : Dp ≠ 0) (hDm : Dm ≠ 0)
    (hp : IsIonProfile Dp 1 J L φ φ' n n') (hm : IsIonProfile Dm (-1) J L φ φ' n n')
    (hx : x ∈ Icc 0 L) : n x = n 0 - J / ambipolarDiffusion Dp Dm * x := by
  have hA : ambipolarDiffusion Dp Dm ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hDp) hDm) hD
  have hd : ∀ y ∈ Ioo 0 L,
      HasDerivAt (fun y => n y + J / ambipolarDiffusion Dp Dm * y) 0 y := fun y hy => by
    refine ((hp.hasDerivAt_density y hy).add
      ((hasDerivAt_id y).const_mul (J / ambipolarDiffusion Dp Dm))).congr_deriv ?_
    have e := neutralSalt_flux hD (hp.flux y hy) (hm.flux y hy)
    rw [e]
    field_simp
    ring
  have e := eq_left_of_hasDerivAt_zero (hp.continuousOn_density.add
    (continuousOn_const.mul continuousOn_id)) hd hx
  simp only [Pi.add_apply, Pi.mul_apply, id_eq, mul_zero, add_zero] at e
  linear_combination e

/-- **The salt obeys the equation of diffusion** `∂_t c = D ∂_x² c`, with the common diffusion
constant of the two ions. Here `u t x` is the density, at the time `t` there is no current at any
place, and the positive ions are conserved at `x`. -/
theorem neutralSalt_diffusion {u : ℝ → ℝ → ℝ} {ux φx : ℝ → ℝ} {uxx ut : ℝ} (hD : Dp + Dm ≠ 0)
    (hx : ∀ y, HasDerivAt (u t) (ux y) y) (hxx : HasDerivAt ux uxx x)
    (ht : HasDerivAt (fun τ => u τ x) ut t)
    (hcur : ∀ y, ionFlux Dp 1 (u t y) (ux y) (φx y) = ionFlux Dm (-1) (u t y) (ux y) (φx y))
    (hcons : HasDerivAt (fun y => ionFlux Dp 1 (u t y) (ux y) (φx y)) (-ut) x) :
    HasDerivAt (fun τ => u τ x) (ambipolarDiffusion Dp Dm * deriv (deriv (u t)) x) t := by
  have e : (fun y => ionFlux Dp 1 (u t y) (ux y) (φx y))
      = fun y => -ambipolarDiffusion Dp Dm * ux y :=
    funext fun y => neutralSalt_flux hD rfl (hcur y).symm
  rw [e] at hcons
  have h := hcons.unique (hxx.const_mul (-ambipolarDiffusion Dp Dm))
  have e' : deriv (u t) = ux := funext fun y => (hx y).deriv
  refine ht.congr_deriv ?_
  rw [e', hxx.deriv]
  linear_combination -h

end PhysicsMath.SoftMatter.IonTransport
