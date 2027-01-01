module

public import PhysicsMath.CondensedMatter.SpinIce.Monopoles
public import PhysicsMath.Electromagnetism.Magnetostatics.FarCoupling
public import PhysicsMath.Electromagnetism.Multipoles.Expansion

/-!
# Spin ice: the dumbbell model and Coulomb's law between magnetic charges

Castelnovo, Moessner and Sondhi (2008) replace every spin, a dipole of moment `μ` on the bond
between the centres of two neighbouring tetrahedra, by a *dumbbell*: magnetic charges `± μ/a_d` at
these two centres, `a_d` being their distance. All poles of one tetrahedron then sit at one point,
and the energy depends only on the total charge `Q_a = 2 q_a μ/a_d` there:
`E = ½ v₀ ∑ Q_a² + ∑_{a<b} Q_a Q_b/(4π r_ab)`.
So all ice states have the same energy also with this long-range force, and two charges `±Q`
attract each other with Coulomb's potential `-Q²/(4π r)`.

How good is the replacement? For a dipole moment `p` and a separation `d = p/Q` of its two poles,
the potential of the dumbbell differs from that of the point dipole, and the energy of two dumbbells
differs from that of two point dipoles, by a relative amount of order `(d/r)²`: the terms of
relative order `d/r` cancel because the poles are symmetric about the centre. This controls distant
pairs only; for neighbouring spins `d/r` is not small.

Units are Heaviside–Lorentz with `μ₀ = 1`, as in `Electromagnetism/Magnetostatics/`, where two
permanent dipoles have the energy `-dipoleCoupling m m' a`.

## Physical assumptions
- The magnetostatic interaction of magnetic poles, `Q Q'/(4π r)`.
- **The dumbbell model** is an approximation which is an input: the dipolar force between the spins
  is replaced by the force between the poles, and the interaction of poles at the same centre by
  `v₀ Q²/2` with a constant `v₀`.

## Main results
- `dumbbellEnergy_eq_chargeEnergy`: the energy of the poles is that of the charges
- `dumbbellEnergy_of_isIce`: all ice states have the same energy
- `dumbbellEnergy_reverse_of_isIce`: Coulomb's law between two charges
- `abs_dipolePotential_sub_le`, `abs_dumbbellPair_sub_le`: the errors of the far potential and of
  the energy of two dumbbells

## Not covered
Periodic boundary conditions (sums over images). The corrections to the dumbbell model at short
distance, which lift the degeneracy of the ice states.

## References
- C. Castelnovo, R. Moessner, S. L. Sondhi, *Magnetic monopoles in spin ice*, Nature **451**, 42
  (2008)
-/

@[expose] public section

open Finset Matrix Real
open PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open PhysicsMath.Electromagnetism.Multipoles PhysicsMath.Electromagnetism.Magnetostatics

namespace PhysicsMath.CondensedMatter.SpinIce

/-! ### The poles at the centres of the tetrahedra -/

section Lattice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The interaction of two unit poles at the centres `R a` and `R b`; at the same centre it is the
constant `v₀`. The centres of different tetrahedra are meant to be different points. -/
noncomputable def poleKernel (v₀ : ℝ) (R : V → Space) (a b : V) : ℝ :=
  if a = b then v₀ else (4 * π * radius (R a - R b))⁻¹

/-- The energy of magnetic charges `Q` at the centres `R`. -/
noncomputable def chargeEnergy (v₀ : ℝ) (R : V → Space) (Q : V → ℝ) : ℝ :=
  (1 / 2) * ∑ a, ∑ b, poleKernel v₀ R a b * (Q a * Q b)

/-- The energy of the dumbbell model: every end `x` of a spin carries the pole `±μ/a_d` at the
centre of its tetrahedron, positive if the spin points in. The terms of a pole with itself and with
the other pole of the same spin are included; they do not depend on the state. -/
noncomputable def dumbbellEnergy (v₀ μ ad : ℝ) (R : V → Space) (s : V × Fin 4 → Bool) : ℝ :=
  (1 / 2) * ∑ x, ∑ y, poleKernel v₀ R x.1 y.1
    * ((μ / ad * spinSign (s x)) * (μ / ad * spinSign (s y)))

/-- The magnetic charge `Q = 2 q μ/a_d` of the tetrahedron `a`. -/
noncomputable def magneticCharge (μ ad : ℝ) (s : V × Fin 4 → Bool) (a : V) : ℝ :=
  2 * charge s a * μ / ad

omit [Fintype V] [DecidableEq V] in
private theorem sum_poles (μ ad : ℝ) (s : V × Fin 4 → Bool) (a : V) :
    ∑ i, μ / ad * (spinSign (s (a, i)) : ℝ) = magneticCharge μ ad s a := by
  have h : ∑ i, (spinSign (s (a, i)) : ℝ) = 2 * charge s a := by
    exact_mod_cast sum_spinSign (spinsAt s a)
  rw [← mul_sum, h, magneticCharge]
  ring

/-- **The energy of the poles is the energy of the charges** at the centres. -/
theorem dumbbellEnergy_eq_chargeEnergy (v₀ μ ad : ℝ) (R : V → Space) (s : V × Fin 4 → Bool) :
    dumbbellEnergy v₀ μ ad R s = chargeEnergy v₀ R (magneticCharge μ ad s) := by
  rw [dumbbellEnergy, chargeEnergy, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  simp only [Fintype.sum_prod_type (f := fun y : V × Fin 4 => poleKernel v₀ R a y.1
    * ((μ / ad * spinSign (s (a, _))) * (μ / ad * spinSign (s y))))]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_poles, ← sum_poles, sum_mul_sum, mul_sum]
  exact sum_congr rfl fun i _ => (mul_sum _ _ _).symm

/-- **All ice states have the same energy** in the dumbbell model, namely zero: the long-range force
does not lift their degeneracy. -/
theorem dumbbellEnergy_of_isIce (v₀ μ ad : ℝ) (R : V → Space) {s : V × Fin 4 → Bool}
    (hs : IsIce s) : dumbbellEnergy v₀ μ ad R s = 0 := by
  have h : ∀ a, magneticCharge μ ad s a = 0 := fun a => by simp [magneticCharge, hs a]
  simp [dumbbellEnergy_eq_chargeEnergy, chargeEnergy, h]

/-- The energy of two opposite charges `±Q`: twice the energy `v₀ Q²/2` of each and Coulomb's
attraction `-Q²/(4π r)`. -/
theorem chargeEnergy_pair (v₀ Q : ℝ) (R : V → Space) {a b : V} (hab : a ≠ b) :
    chargeEnergy v₀ R (fun c => Q * ((if a = c then 1 else 0) - if b = c then 1 else 0))
      = v₀ * Q ^ 2 - Q ^ 2 / (4 * π * radius (R a - R b)) := by
  have h : ∀ f : V → ℝ, ∑ c, f c * (Q * ((if a = c then 1 else 0) - if b = c then 1 else 0))
      = Q * (f a - f b) := fun f => by
    simp only [mul_sub, mul_ite, mul_one, mul_zero, sum_sub_distrib, sum_ite_eq, mem_univ,
      ite_true]
    ring
  set q : V → ℝ := fun c => Q * ((if a = c then 1 else 0) - if b = c then 1 else 0) with hq
  have h1 : ∀ c, ∑ d, poleKernel v₀ R c d * (q c * q d)
      = (Q * (poleKernel v₀ R c a - poleKernel v₀ R c b)) * q c := fun c => by
    rw [← h (poleKernel v₀ R c), sum_mul]
    exact sum_congr rfl fun d _ => by simp only [hq]; ring
  rw [chargeEnergy, sum_congr rfl fun c _ => h1 c,
    h fun c => Q * (poleKernel v₀ R c a - poleKernel v₀ R c b)]
  simp only [poleKernel, ite_true, ite_eq_right hab, ite_eq_right hab.symm,
    radius_sub_comm (R b)]
  ring

/-- **Coulomb's law between magnetic charges**: after the spins of a directed path from `a` to `b`
of an ice state are turned, the energy is that of two charges `±2μ/a_d` at the ends of the path,
`v₀ Q² - Q²/(4π r_ab)`. -/
theorem dumbbellEnergy_reverse_of_isIce (C : Crystal V) (v₀ μ ad : ℝ) (R : V → Space)
    {s : C.State} (hs : IsIce s.1) {p : List (V × Fin 4)} {a b : V} (hab : a ≠ b)
    (hd : DistinctEdges C.bond p) (hp : IsDirectedPath C.bond Prod.fst s.1 a b p) :
    dumbbellEnergy v₀ μ ad R (C.reverse s p).1
      = v₀ * (2 * μ / ad) ^ 2 - (2 * μ / ad) ^ 2 / (4 * π * radius (R a - R b)) := by
  have h : magneticCharge μ ad (C.reverse s p).1
      = fun c => 2 * μ / ad * ((if a = c then 1 else 0) - if b = c then 1 else 0) := by
    funext c
    rw [magneticCharge, charge_reverse C s hd hp, hs c, zero_add]
    push_cast
    ring
  rw [dumbbellEnergy_eq_chargeEnergy, h, chargeEnergy_pair _ _ _ hab]

end Lattice

/-! ### The error of the dumbbell model -/

section Error

variable {a w : Space}

private theorem eval_legendrePoly_three (x : ℝ) :
    (legendrePoly 3).eval x = (5 * x ^ 3 - 3 * x) / 2 := by
  have h1 : Nat.choose 5 2 = 10 := by decide
  have h2 : Nat.choose 6 3 = 20 := by decide
  rw [eval_legendrePoly_eq_sum]
  simp [sum_range_succ, h1, h2]
  ring

private noncomputable def term (a w : Space) (l : ℕ) : ℝ :=
  radius w ^ l / radius a ^ (l + 1) * (legendrePoly l).eval (cosAngle a w)

private theorem hasSum_term (h : radius w < radius a) :
    HasSum (term a w) (radius (a - w))⁻¹ :=
  hasSum_inv_radius_sub h

private theorem cosAngle_neg (a w : Space) : cosAngle a (-w) = -cosAngle a w := by
  rw [cosAngle, cosAngle, dotProduct_neg, radius_neg, neg_div]

private theorem abs_term_le (a w : Space) (l : ℕ) :
    |term a w l| ≤ radius w ^ l / radius a ^ (l + 1) := by
  have h : 0 ≤ radius w ^ l / radius a ^ (l + 1) :=
    div_nonneg (pow_nonneg (radius_nonneg w) _) (pow_nonneg (radius_nonneg a) _)
  rw [term, abs_mul, abs_of_nonneg h]
  exact mul_le_of_le_one_right h
    (abs_eval_legendrePoly_le_one (abs_cosAngle_le_one a w) l)

/-- The tail of a series whose terms are bounded by twice those of the multipole series. -/
private theorem abs_tail_le {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) (ha : a ≠ 0)
    (hw : radius w ≤ radius a / 2) (hb : ∀ l, |f l| ≤ 2 * (radius w ^ l / radius a ^ (l + 1)))
    (N : ℕ) :
    |S - ∑ l ∈ range N, f l| ≤ 4 * radius w ^ N / radius a ^ (N + 1) := by
  set r := radius a with hr
  set v := radius w with hv
  have hr0 : 0 < r := radius_pos ha
  have hv0 : 0 ≤ v := radius_nonneg w
  have ht : v / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr0]
    linarith
  have ht0 : 0 ≤ v / r := div_nonneg hv0 hr0.le
  have hg : HasSum (fun l => 2 * v ^ N / r ^ (N + 1) * (v / r) ^ l)
      (2 * v ^ N / r ^ (N + 1) * (1 - v / r)⁻¹) :=
    (hasSum_geometric_of_lt_one ht0 (by linarith)).mul_left _
  have h := tsum_of_norm_bounded (f := fun l => f (l + N)) hg fun l => by
    rw [Real.norm_eq_abs]
    refine (hb _).trans_eq ?_
    rw [div_pow, pow_add, show l + N + 1 = N + 1 + l by omega, pow_add r]
    field_simp
  rw [((hasSum_nat_add_iff' N).2 hf).tsum_eq, Real.norm_eq_abs] at h
  refine h.trans ?_
  have h2 : (1 - v / r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]
    linarith
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
  ring

/-- **The even part of the inverse distance** to third order: the odd terms cancel, and the error is
of fourth order. -/
theorem abs_inv_radius_even_sub_le (ha : a ≠ 0) (hw : radius w ≤ radius a / 2) :
    |(radius (a - w))⁻¹ + (radius (a + w))⁻¹ - (2 / radius a
        + (3 * (a ⬝ᵥ w) ^ 2 - radius a ^ 2 * radius w ^ 2) / radius a ^ 5)|
      ≤ 4 * radius w ^ 4 / radius a ^ 5 := by
  have hr0 : 0 < radius a := radius_pos ha
  have hlt : radius w < radius a := by linarith
  have h := (hasSum_term hlt).add (hasSum_term (a := a) (w := -w) (by rwa [radius_neg]))
  rw [sub_neg_eq_add] at h
  have hb : ∀ l, |term a w l + term a (-w) l|
      ≤ 2 * (radius w ^ l / radius a ^ (l + 1)) := fun l => by
    refine (abs_add_le _ _).trans ?_
    have h' := abs_term_le a (-w) l
    rw [radius_neg] at h'
    linarith [abs_term_le a w l]
  have e : ∑ l ∈ range 4, (term a w l + term a (-w) l) = 2 / radius a
      + (3 * (a ⬝ᵥ w) ^ 2 - radius a ^ 2 * radius w ^ 2) / radius a ^ 5 := by
    have hc : a ⬝ᵥ w = radius a * (radius w * cosAngle a w) := by
      rw [radius_mul_cosAngle ha, mul_div_cancel₀ _ hr0.ne']
    have := hr0.ne'
    simp only [sum_range_succ, sum_range_zero, term, cosAngle_neg, radius_neg, legendrePoly_zero,
      Polynomial.eval_one, eval_legendrePoly_one, eval_legendrePoly_two, eval_legendrePoly_three,
      hc]
    field_simp
    ring
  rw [← e]
  exact abs_tail_le h ha hw hb 4

/-- **The odd part of the inverse distance** to second order; the error is of third order. -/
theorem abs_inv_radius_odd_sub_le (ha : a ≠ 0) (hw : radius w ≤ radius a / 2) :
    |(radius (a - w))⁻¹ - (radius (a + w))⁻¹ - 2 * (a ⬝ᵥ w) / radius a ^ 3|
      ≤ 4 * radius w ^ 3 / radius a ^ 4 := by
  have hr0 : 0 < radius a := radius_pos ha
  have hlt : radius w < radius a := by linarith
  have h := (hasSum_term hlt).sub (hasSum_term (a := a) (w := -w) (by rwa [radius_neg]))
  rw [sub_neg_eq_add] at h
  have hb : ∀ l, |term a w l - term a (-w) l|
      ≤ 2 * (radius w ^ l / radius a ^ (l + 1)) := fun l => by
    refine (abs_sub _ _).trans ?_
    have h' := abs_term_le a (-w) l
    rw [radius_neg] at h'
    linarith [abs_term_le a w l]
  have e : ∑ l ∈ range 3, (term a w l - term a (-w) l) = 2 * (a ⬝ᵥ w) / radius a ^ 3 := by
    have hc : a ⬝ᵥ w = radius a * (radius w * cosAngle a w) := by
      rw [radius_mul_cosAngle ha, mul_div_cancel₀ _ hr0.ne']
    have := hr0.ne'
    simp only [sum_range_succ, sum_range_zero, term, cosAngle_neg, radius_neg, legendrePoly_zero,
      Polynomial.eval_one, eval_legendrePoly_one, eval_legendrePoly_two, hc]
    field_simp
    ring
  rw [← e]
  exact abs_tail_le h ha hw hb 3

/-- The magnetic potential of a dumbbell: poles `+Q` at `d/2` and `-Q` at `-d/2`. -/
noncomputable def dipolePotential (Q : ℝ) (d x : Space) : ℝ :=
  Q / (4 * π) * ((radius (x - (2⁻¹ : ℝ) • d))⁻¹ - (radius (x + (2⁻¹ : ℝ) • d))⁻¹)

private theorem radius_smul_half (d : Space) : radius ((2⁻¹ : ℝ) • d) = radius d / 2 := by
  rw [radius_eq_norm, radius_eq_norm, WithLp.toLp_smul, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  ring

/-- **The far potential of a dumbbell** is that of the point dipole `Q d`, with an error of relative
order `(d/x)²`. -/
theorem abs_dipolePotential_sub_le (Q : ℝ) {d x : Space} (hx : x ≠ 0)
    (hd : radius d ≤ radius x) :
    |dipolePotential Q d x - Q * (d ⬝ᵥ x) / (4 * π * radius x ^ 3)|
      ≤ |Q| * radius d ^ 3 / (8 * π * radius x ^ 4) := by
  have hr0 : 0 < radius x := radius_pos hx
  have h := abs_inv_radius_odd_sub_le (w := (2⁻¹ : ℝ) • d) hx
    (by rw [radius_smul_half]; linarith)
  have e : 2 * (x ⬝ᵥ ((2⁻¹ : ℝ) • d)) = d ⬝ᵥ x := by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm]
    ring
  rw [e, radius_smul_half] at h
  have e2 : dipolePotential Q d x - Q * (d ⬝ᵥ x) / (4 * π * radius x ^ 3)
      = Q / (4 * π) * ((radius (x - (2⁻¹ : ℝ) • d))⁻¹ - (radius (x + (2⁻¹ : ℝ) • d))⁻¹
        - d ⬝ᵥ x / radius x ^ 3) := by
    rw [dipolePotential]
    ring
  rw [e2, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * π)]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  ring

/-- The interaction energy of two dumbbells with poles `±Q` at `±d/2` around the origin and `±Q'`
at `±e/2` around the point `a`. -/
noncomputable def dumbbellPair (Q Q' : ℝ) (d e a : Space) : ℝ :=
  Q * Q' / (4 * π) *
    ((radius (a - (2⁻¹ : ℝ) • (d - e)))⁻¹ + (radius (a + (2⁻¹ : ℝ) • (d - e)))⁻¹
      - (radius (a - (2⁻¹ : ℝ) • (d + e)))⁻¹ - (radius (a + (2⁻¹ : ℝ) • (d + e)))⁻¹)

/-- **The energy of two distant dumbbells** is the dipole interaction of the moments `Q d` and
`Q' e`, with an error of relative order `(d/a)²`. -/
theorem abs_dumbbellPair_sub_le (Q Q' : ℝ) {d e a : Space} {l : ℝ} (ha : a ≠ 0)
    (hd : radius d ≤ l) (he : radius e ≤ l) (hl : 2 * l ≤ radius a) :
    |dumbbellPair Q Q' d e a - -dipoleCoupling (Q • d) (Q' • e) a|
      ≤ 2 * |Q * Q'| * l ^ 4 / (π * radius a ^ 5) := by
  have hr0 : 0 < radius a := radius_pos ha
  have hl0 : 0 ≤ l := (radius_nonneg d).trans hd
  have hu : radius ((2⁻¹ : ℝ) • (d - e)) ≤ l := by
    rw [radius_smul_half, sub_eq_add_neg]
    have := radius_add_le d (-e)
    rw [radius_neg] at this
    linarith
  have hv : radius ((2⁻¹ : ℝ) • (d + e)) ≤ l := by
    rw [radius_smul_half]
    linarith [radius_add_le d e]
  have key : ∀ w : Space, radius w ≤ l →
      |(radius (a - w))⁻¹ + (radius (a + w))⁻¹ - (2 / radius a
        + (3 * (a ⬝ᵥ w) ^ 2 - radius a ^ 2 * radius w ^ 2) / radius a ^ 5)|
        ≤ 4 * l ^ 4 / radius a ^ 5 := fun w hw => by
    refine (abs_inv_radius_even_sub_le ha (by linarith)).trans ?_
    have := radius_nonneg w
    gcongr
  have h1 := key _ hu
  have h2 := key _ hv
  set u : Space := (2⁻¹ : ℝ) • (d - e) with hudef
  set v : Space := (2⁻¹ : ℝ) • (d + e) with hvdef
  set A : ℝ := (radius (a - u))⁻¹ + (radius (a + u))⁻¹ - (2 / radius a
    + (3 * (a ⬝ᵥ u) ^ 2 - radius a ^ 2 * radius u ^ 2) / radius a ^ 5) with hA
  set B : ℝ := (radius (a - v))⁻¹ + (radius (a + v))⁻¹ - (2 / radius a
    + (3 * (a ⬝ᵥ v) ^ 2 - radius a ^ 2 * radius v ^ 2) / radius a ^ 5) with hB
  have hsq : radius u ^ 2 - radius v ^ 2 = -(d ⬝ᵥ e) := by
    simp only [radius_sq, radiusSq_eq_dotProduct, hudef, hvdef, smul_dotProduct, dotProduct_smul,
      add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, smul_eq_mul,
      dotProduct_comm e d]
    ring
  have hdot : (a ⬝ᵥ u) ^ 2 - (a ⬝ᵥ v) ^ 2 = -((d ⬝ᵥ a) * (e ⬝ᵥ a)) := by
    rw [hudef, hvdef, dotProduct_comm d a, dotProduct_comm e a]
    simp only [dotProduct_smul, dotProduct_add, dotProduct_sub, smul_eq_mul]
    ring
  have hmain : dumbbellPair Q Q' d e a - -dipoleCoupling (Q • d) (Q' • e) a
      = Q * Q' / (4 * π) * (A - B) := by
    have hu2 : (a ⬝ᵥ u) ^ 2 = (a ⬝ᵥ v) ^ 2 - (d ⬝ᵥ a) * (e ⬝ᵥ a) := by linear_combination hdot
    have hv2 : radius u ^ 2 = radius v ^ 2 - d ⬝ᵥ e := by linear_combination hsq
    have := hr0.ne'
    have := Real.pi_ne_zero
    rw [dumbbellPair, ← hudef, ← hvdef, dipoleCoupling, hA, hB, hu2, hv2]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    field_simp
    ring
  rw [hmain, abs_mul, abs_div, abs_of_pos (by positivity : 0 < 4 * π)]
  refine (mul_le_mul_of_nonneg_left ((abs_sub A B).trans (add_le_add h1 h2))
    (by positivity)).trans_eq ?_
  ring

end Error

end PhysicsMath.CondensedMatter.SpinIce
