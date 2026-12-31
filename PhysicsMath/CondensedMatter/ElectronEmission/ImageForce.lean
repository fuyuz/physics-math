module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.CondensedMatter.ElectronEmission.Thermionic
public import PhysicsMath.Electromagnetism.Electrostatics.Coulomb
public import PhysicsMath.Mathematics.HarmonicTranslation

/-!
# The image force and Schottky's effect

A charge `q` at the distance `d` from a conducting plane: the potential of the charge and of the
opposite charge at the mirror point vanishes on the plane and is harmonic elsewhere in the half
space. The image pulls the charge towards the plane with the force `q²/(16πε₀d²)`, the force of the
potential energy `-q²/(16πε₀d)`.

An electron outside a metal in a field `F` that pulls electrons out has, at the distance `x`, the
energy `W - eFx - e²/(16πε₀x)` above the chemical potential. It has exactly one maximum, at
`x₀ = √(e/(16πε₀F))`, lower than `W` by `√(e³F/(4πε₀))` (Schottky). So the logarithm of the
thermionic current grows like `√F`.

## Physical assumptions
- Electrostatics, `Electrostatics/Static.lean`, in SI units (the field is divided by `ε₀`).
- A flat ideal conductor: the potential vanishes on the plane. The image charge is one solution of
  this boundary problem; its uniqueness is not proved here.
- For the emission: the classical image energy down to the surface and the law of Richardson with
  the barrier at its maximum, that is, no tunnelling and no reflection: inputs.

## Main definitions
- `imagePotential`, `surfaceBarrier`

## Main results
- `imagePotential_of_plane`, `isHarmonicOn_imagePotential`
- `force_imageCharge`, `hasDerivAt_imageEnergy`
- `surfaceBarrier_lt_max`, `surfaceBarrier_max`: **Schottky's lowering of the barrier**
- `schottkyLowering_si`: `0.379` to `0.380 eV` at `10⁸ V/m`
- `log_thermionicCurrent_schottky`: `ln j` grows like `√F`

## References
- W. Schottky, *Über kalte und warme Elektronenentladungen*, Z. Phys. **14**, 63 (1923),
  doi 10.1007/BF01340034
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.ElectronEmission

open Real Set PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics

/-- The point at the distance `d` from the plane `y₂ = 0`. -/
def heightPoint (d : ℝ) : Space := Pi.single 2 d

/-- The potential of a charge `q` at the distance `d` from the plane and of its image `-q` at the
mirror point. -/
noncomputable def imagePotential (q ε0 d : ℝ) (y : Space) : ℝ :=
  (coulombPotential q (y - heightPoint d) - coulombPotential q (y + heightPoint d)) / ε0

/-- **The potential vanishes on the conducting plane.** -/
theorem imagePotential_of_plane (q ε0 d : ℝ) {y : Space} (hy : y 2 = 0) :
    imagePotential q ε0 d y = 0 := by
  have h : radius (y - heightPoint d) = radius (y + heightPoint d) := by
    unfold radius radiusSq
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases eq_or_ne i 2 with rfl | hi
    · simp [heightPoint, hy]
    · simp [heightPoint, hi]
  rw [imagePotential, coulombPotential_eq, coulombPotential_eq, h, sub_self, zero_div]

/-- **The potential is harmonic** away from the charge and its image; in the half space `y₂ > 0`
that is away from the charge. -/
theorem isHarmonicOn_imagePotential (q ε0 d : ℝ) :
    IsHarmonicOn (imagePotential q ε0 d) {y | y ≠ heightPoint d ∧ y ≠ -heightPoint d} := by
  have h := isHarmonicOn_coulombPotential q
  have opened : IsOpen {y : Space | y ≠ heightPoint d ∧ y ≠ -heightPoint d} :=
    isOpen_ne.and isOpen_ne
  have charge := h.comp_sub_right (heightPoint d)
  have image := h.comp_sub_right (-heightPoint d)
  simp only [sub_neg_eq_add] at image
  have zero : IsHarmonicOn (fun _ : Space => (0 : ℝ))
      {y | y ≠ heightPoint d ∧ y ≠ -heightPoint d} :=
    ⟨contDiffOn_const, fun x _ => laplacian_const 0 x⟩
  have mono : ∀ {u : Space → ℝ} {U V : Set Space}, IsHarmonicOn u U → V ⊆ U → IsHarmonicOn u V :=
    fun hu hV => ⟨hu.contDiffOn.mono hV, fun x hx => hu.laplacian_eq_zero x (hV hx)⟩
  have c1 : IsHarmonicOn (fun y => coulombPotential q (y - heightPoint d))
      {y | y ≠ heightPoint d ∧ y ≠ -heightPoint d} :=
    mono charge fun y hy => sub_ne_zero.2 hy.1
  have c2 : IsHarmonicOn (fun y => coulombPotential q (y + heightPoint d))
      {y | y ≠ heightPoint d ∧ y ≠ -heightPoint d} :=
    mono image fun y hy => mt add_eq_zero_iff_eq_neg.1 hy.2
  have sum := (zero.add_const_mul c1 opened ε0⁻¹).add_const_mul c2 opened (-ε0⁻¹)
  have e : imagePotential q ε0 d = fun y => 0 + ε0⁻¹ * coulombPotential q (y - heightPoint d)
      + -ε0⁻¹ * coulombPotential q (y + heightPoint d) := by
    funext y
    rw [imagePotential]
    ring
  rw [e]
  exact sum

/-- **The force of the image** on the charge: `q²/(16πε₀d²)` towards the plane. -/
theorem force_imageCharge (q ε0 : ℝ) {d : ℝ} (hd : 0 < d) :
    q • negGrad (fun y => -coulombPotential q (y + heightPoint d) / ε0) (heightPoint d)
      = heightPoint (-(q ^ 2 / (16 * π * ε0 * d ^ 2))) := by
  have two : heightPoint d + heightPoint d = heightPoint (2 * d) := by
    rw [heightPoint, heightPoint, ← Pi.single_add, two_mul]
  have r : radius (heightPoint (2 * d)) = 2 * d := by
    have h : radiusSq (heightPoint (2 * d)) = (2 * d) ^ 2 := by
      simp [radiusSq, heightPoint, Fin.sum_univ_three]
    rw [radius, h, sqrt_sq (by positivity)]
  have ne : heightPoint (2 * d) ≠ 0 := fun h => by
    have := congrFun h 2
    simp [heightPoint, hd.ne'] at this
  have grad : negGrad (fun y => -coulombPotential q (y + heightPoint d) / ε0) (heightPoint d)
      = (-ε0⁻¹) • coulombField q (heightPoint (2 * d)) := by
    have diff : DifferentiableAt ℝ (coulombPotential q) (heightPoint (2 * d)) :=
      ((isHarmonicOn_coulombPotential q).contDiffOn.contDiffAt
        (isOpen_compl_singleton.mem_nhds ne)).differentiableAt two_ne_zero
    rw [← negGrad_coulombPotential q ne]
    funext i
    have e : (fun y => -coulombPotential q (y + heightPoint d) / ε0)
        = fun y => -ε0⁻¹ * coulombPotential q (y - -heightPoint d) := by
      funext y
      rw [sub_neg_eq_add]
      ring
    have point : heightPoint d - -heightPoint d = heightPoint (2 * d) := by
      rw [sub_neg_eq_add, two]
    have shifted : DifferentiableAt ℝ (fun y => coulombPotential q (y - -heightPoint d))
        (heightPoint d) := by
      refine DifferentiableAt.comp (heightPoint d) (g := coulombPotential q) ?_
        (differentiableAt_id.sub_const _)
      simpa only [id_eq, point] using diff
    simp only [negGrad, Pi.smul_apply, smul_eq_mul, e]
    rw [partialDeriv_const_mul _ shifted, partialDeriv_fun_comp_sub_right, point, mul_neg]
  rw [grad, coulombField, r, smul_smul, smul_smul, heightPoint, heightPoint, ← Pi.single_smul,
    smul_eq_mul]
  congr 1
  field_simp
  ring

/-- The force `q²/(16πε₀x²)` towards the plane belongs to the potential energy `-q²/(16πε₀x)`. -/
theorem hasDerivAt_imageEnergy (q ε0 : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x => -(q ^ 2 / (16 * π * ε0 * x))) (q ^ 2 / (16 * π * ε0 * x ^ 2)) x := by
  have h := ((hasDerivAt_inv hx).const_mul (q ^ 2 / (16 * π * ε0))).neg
  have e : (fun x => -(q ^ 2 / (16 * π * ε0 * x)))
      = fun x => -(q ^ 2 / (16 * π * ε0) * x⁻¹) := by
    funext y
    rw [← div_eq_mul_inv, div_div]
  rw [e]
  exact h.congr_deriv (by
    rw [mul_neg, neg_neg, ← div_eq_mul_inv, div_div])

/-! ### Schottky's effect -/

/-- The energy above the chemical potential of an electron at the distance `x > 0` from a metal
with the work function `W`, in a field `F` that pulls it away, with the image energy. -/
noncomputable def surfaceBarrier (e ε0 F W x : ℝ) : ℝ :=
  W - e * F * x - e ^ 2 / (16 * π * ε0 * x)

/-- The place `x₀ = √(e/(16πε₀F))` of the top of the barrier. -/
noncomputable def barrierTop (e ε0 F : ℝ) : ℝ := √(e / (16 * π * ε0 * F))

/-- Schottky's lowering `√(e³F/(4πε₀))` of the barrier. -/
noncomputable def schottkyLowering (e ε0 F : ℝ) : ℝ := √(e ^ 3 * F / (4 * π * ε0))

variable {e ε0 F W x : ℝ}

theorem barrierTop_pos (he : 0 < e) (hε : 0 < ε0) (hF : 0 < F) : 0 < barrierTop e ε0 F :=
  sqrt_pos.2 (by positivity)

/-- `e²/(16πε₀) = eF x₀²`. -/
private theorem sq_eq_barrierTop (he : 0 < e) (hε : 0 < ε0) (hF : 0 < F) :
    e ^ 2 = 16 * π * ε0 * (e * F * barrierTop e ε0 F ^ 2) := by
  rw [barrierTop, sq_sqrt (by positivity)]
  field_simp

private theorem surfaceBarrier_eq (he : 0 < e) (hε : 0 < ε0) (hF : 0 < F) (W x : ℝ) :
    surfaceBarrier e ε0 F W x
      = W - e * F * x - e * F * barrierTop e ε0 F ^ 2 / x := by
  have h : e ^ 2 / (16 * π * ε0 * x) = e * F * barrierTop e ε0 F ^ 2 / x := by
    conv_lhs => rw [sq_eq_barrierTop he hε hF]
    rw [mul_div_mul_left _ _ (by positivity : 16 * π * ε0 ≠ 0)]
  rw [surfaceBarrier, h]

/-- **The height of the barrier** is `W - √(e³F/(4πε₀))`. -/
theorem surfaceBarrier_max (he : 0 < e) (hε : 0 < ε0) (hF : 0 < F) (W : ℝ) :
    surfaceBarrier e ε0 F W (barrierTop e ε0 F) = W - schottkyLowering e ε0 F := by
  have x0 := barrierTop_pos he hε hF
  have low : schottkyLowering e ε0 F = 2 * (e * F * barrierTop e ε0 F) := by
    have sq : (2 * (e * F * barrierTop e ε0 F)) ^ 2 = e ^ 3 * F / (4 * π * ε0) := by
      rw [show (2 * (e * F * barrierTop e ε0 F)) ^ 2
          = 4 * (e * F) ^ 2 * barrierTop e ε0 F ^ 2 by ring, barrierTop, sq_sqrt (by positivity)]
      field_simp
      ring
    rw [schottkyLowering, ← sq, sqrt_sq (by positivity)]
  rw [surfaceBarrier_eq he hε hF, low]
  field_simp
  ring

/-- **It is the only maximum** on `x > 0`. -/
theorem surfaceBarrier_lt_max (he : 0 < e) (hε : 0 < ε0) (hF : 0 < F) (W : ℝ) (hx : 0 < x)
    (hne : x ≠ barrierTop e ε0 F) :
    surfaceBarrier e ε0 F W x < surfaceBarrier e ε0 F W (barrierTop e ε0 F) := by
  have x0 := barrierTop_pos he hε hF
  have diff : surfaceBarrier e ε0 F W (barrierTop e ε0 F) - surfaceBarrier e ε0 F W x
      = e * F * (x - barrierTop e ε0 F) ^ 2 / x := by
    rw [surfaceBarrier_eq he hε hF, surfaceBarrier_eq he hε hF]
    field_simp
    ring
  have : 0 < e * F * (x - barrierTop e ε0 F) ^ 2 / x := by
    have := sq_pos_of_ne_zero (sub_ne_zero.2 hne)
    positivity
  linarith

/-- **At `10⁸ V/m` the barrier of an electron is lowered by `0.379` to `0.380 eV`**: the lowering
divided by the charge, in volt. -/
theorem schottkyLowering_si :
    schottkyLowering 1.602176634e-19 8.8541878128e-12 1e8 / 1.602176634e-19
      ∈ Ioo (0.379 : ℝ) 0.380 := by
  set v := (1.602176634e-19 * 1e8 / (4 * 8.8541878128e-12) : ℝ) with hv
  have value : schottkyLowering 1.602176634e-19 8.8541878128e-12 1e8 / 1.602176634e-19
      = √(v / π) := by
    have h : (1.602176634e-19 : ℝ) ^ 3 * 1e8 / (4 * π * 8.8541878128e-12)
        = 1.602176634e-19 ^ 2 * (v / π) := by
      rw [hv]
      field_simp
    rw [schottkyLowering, h, sqrt_mul (sq_nonneg _), sqrt_sq (by norm_num),
      mul_div_cancel_left₀ _ (by norm_num)]
  have v0 : 0 < v := by
    rw [hv]
    norm_num
  rw [value]
  constructor
  · rw [lt_sqrt (by norm_num), lt_div_iff₀ pi_pos]
    refine (mul_lt_mul_of_pos_left pi_lt_d6 (by norm_num)).trans ?_
    rw [hv]
    norm_num
  · rw [sqrt_lt' (by norm_num), div_lt_iff₀ pi_pos]
    refine lt_trans ?_ (mul_lt_mul_of_pos_left pi_gt_d6 (by norm_num))
    rw [hv]
    norm_num

/-- **The logarithm of the thermionic current grows like `√F`**: with the barrier at its maximum,
`ln(j/(AT²)) = -W/T + √(e³F/(4πε₀))/T` up to the correction of Fermi's function. -/
theorem log_thermionicCurrent_schottky (he : 0 < e) (hε : 0 < ε0) (hF : 0 < F) {m ħ T : ℝ}
    (hm : 0 < m) (hħ : 0 < ħ) (hT : 0 < T) (hW : schottkyLowering e ε0 F ≤ W) :
    log (thermionicCurrent e m ħ T (surfaceBarrier e ε0 F W (barrierTop e ε0 F))
          / (richardsonConstant e m ħ * T ^ 2)) + W / T - schottkyLowering e ε0 F / T
      ∈ Icc (log (1 - exp (-((W - schottkyLowering e ε0 F) / T)) / 4)) 0 := by
  rw [surfaceBarrier_max he hε hF]
  set U := W - schottkyLowering e ε0 F with hU
  have split : W / T - schottkyLowering e ε0 F / T = U / T := by rw [hU, sub_div]
  rw [add_sub_assoc, split]
  have y1 : exp (-(U / T)) ≤ 1 :=
    exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (sub_nonneg.2 hW) hT.le))
  have pos : 0 < 1 - exp (-(U / T)) / 4 := by linarith
  have A : 0 < richardsonConstant e m ħ * T ^ 2 :=
    mul_pos (richardsonConstant_pos he hm hħ) (pow_pos hT 2)
  have j := div_pos (thermionicCurrent_pos he hm hħ hT U) A
  have low : exp (-(U / T)) * (1 - exp (-(U / T)) / 4)
      ≤ thermionicCurrent e m ħ T U / (richardsonConstant e m ħ * T ^ 2) :=
    (le_div_iff₀' A).2 (le_thermionicCurrent he hm hħ hT U)
  have up : thermionicCurrent e m ħ T U / (richardsonConstant e m ħ * T ^ 2) ≤ exp (-(U / T)) :=
    (div_le_iff₀' A).2 (thermionicCurrent_le he hm hħ hT U)
  have l1 := log_le_log (mul_pos (exp_pos _) pos) low
  have l2 := log_le_log j up
  rw [log_mul (exp_pos _).ne' pos.ne', log_exp] at l1
  rw [log_exp] at l2
  constructor <;> linarith

end PhysicsMath.CondensedMatter.ElectronEmission
