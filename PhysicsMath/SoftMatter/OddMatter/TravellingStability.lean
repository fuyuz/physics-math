module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import PhysicsMath.Mathematics.DampedModes
public import PhysicsMath.SoftMatter.OddMatter.TravellingStates

/-!
# Stability of the travelling wave (Eckhaus)

The wave `φ₀ = ρ e^{i(qx - δq²t)}`, `ρ² = 1 - q²`, of `∂_t φ = ∂_xx (-φ + |φ|² φ - ∂_xx φ + i δ φ)`
is perturbed by `ψ = e^{i(qx - δq²t)} (A(t) e^{ikx} + conj B(t) e^{-ikx})`, which couples the
wave numbers `q + k` and `q - k`. For the linearized equation this gives two coupled ordinary
differential equations for `A` and `B` with constant coefficients.

**All these modes decay for `k ∉ {0, ±q}` iff `q² ≤ 1/3`**: the Eckhaus boundary of the equilibrium
model, unchanged by the non-reciprocity `δ`.

## Physical assumptions
The equation of `TravellingStates.lean`, linearized around the wave.

## Main results
- `hasDerivAt_nrPotential_linearization`: `nrLinearPotential` is the derivative of `nrPotential`
- `isLinearNonreciprocalCH_perturbation`: the two equations for `A` and `B`
- `eckhaus_decay`: for `q² ≤ 1/3` every mode with `k ∉ {0, ±q}` decays, for every `δ`
- `eckhaus_instability`: for `1/3 < q² < 1` some mode grows, for every `δ`

The wave numbers `k = 0` and `k = ±q` involve the conserved spatial mean and the phase of the wave;
they are neutral and are not covered.

## Not covered
Nonlinear stability, general perturbations (their decomposition into these modes), and the
behaviour beyond the instability.

## References
- Z. You, A. Baskaran, M. C. Marchetti, *Nonreciprocity as a generic route to traveling states*,
  Proc. Natl. Acad. Sci. USA **117**, 19767 (2020)
- S. Saha, J. Agudo-Canalejo, R. Golestanian, *Scalar active mixtures: the nonreciprocal
  Cahn–Hilliard model*, Phys. Rev. X **10**, 041009 (2020)
-/

@[expose] public section

open Complex Filter PhysicsMath.Mathematics
open scoped ContDiff Topology ComplexConjugate

namespace PhysicsMath.SoftMatter.OddMatter

/-- The linearization of `nrPotential` at the profile `w`:
`-ψ + 2|w|² ψ + w² conj ψ - ψ'' + i δ ψ`. -/
noncomputable def nrLinearPotential (δ : ℝ) (w ψ : ℝ → ℂ) (x : ℝ) : ℂ :=
  -ψ x + 2 * (normSq (w x) : ℂ) * ψ x + w x ^ 2 * conj (ψ x) - deriv (deriv ψ) x + I * δ * ψ x

/-- `nrLinearPotential` is the derivative of `nrPotential` at `w` in the direction `ψ`. -/
theorem hasDerivAt_nrPotential_linearization (δ : ℝ) {w ψ : ℝ → ℂ} (hw : ContDiff ℝ 2 w)
    (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    HasDerivAt (fun ε : ℝ => nrPotential δ (fun y => w y + ε * ψ y) x)
      (nrLinearPotential δ w ψ x) 0 := by
  have hw1 : Differentiable ℝ w := hw.differentiable two_ne_zero
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable two_ne_zero
  have hw2 : Differentiable ℝ (deriv w) := (hw.deriv' (n := 1)).differentiable one_ne_zero
  have hψ2 : Differentiable ℝ (deriv ψ) := (hψ.deriv' (n := 1)).differentiable one_ne_zero
  have hdd : ∀ ε : ℝ, deriv (deriv fun y => w y + ε * ψ y) x
      = deriv (deriv w) x + ε * deriv (deriv ψ) x := by
    intro ε
    have h1 : (deriv fun y => w y + ε * ψ y) = fun y => deriv w y + ε * deriv ψ y := by
      funext y
      exact ((hw1 y).hasDerivAt.add ((hψ1 y).hasDerivAt.const_mul _)).deriv
    rw [h1]
    exact ((hw2 x).hasDerivAt.add ((hψ2 x).hasDerivAt.const_mul _)).deriv
  have hl : HasDerivAt (fun ε : ℝ => w x + ε * ψ x) (ψ x) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const (ψ x)).const_add (w x)
  have hc : HasDerivAt (fun ε : ℝ => conj (w x + ε * ψ x)) (conj (ψ x)) 0 := by
    exact conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have hn : (fun ε : ℝ => nrPotential δ (fun y => w y + ε * ψ y) x)
      = fun ε : ℝ => -(w x + ε * ψ x)
        + conj (w x + ε * ψ x) * (w x + ε * ψ x) * (w x + ε * ψ x)
        - (deriv (deriv w) x + ε * deriv (deriv ψ) x) + I * δ * (w x + ε * ψ x) := by
    funext ε
    rw [nrPotential, hdd, normSq_eq_conj_mul_self]
  have hlin : HasDerivAt (fun ε : ℝ => deriv (deriv w) x + ε * deriv (deriv ψ) x)
      (deriv (deriv ψ) x) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const
      (deriv (deriv ψ) x)).const_add (deriv (deriv w) x)
  rw [hn]
  refine (((hl.fun_neg.fun_add ((hc.fun_mul hl).fun_mul hl)).fun_sub hlin).fun_add
    (hl.const_mul (I * δ))).congr_deriv ?_
  simp only [nrLinearPotential, ofReal_zero, zero_mul, add_zero, normSq_eq_conj_mul_self]
  ring

/-- A solution of the linearized equation around the field `φ`. -/
structure IsLinearNonreciprocalCH (δ : ℝ) (φ ψ : ℝ → ℝ → ℂ) : Prop where
  contDiff : ∀ t, ContDiff ℝ 4 (ψ t)
  eq : ∀ t x, HasDerivAt (fun s => ψ s x)
    (deriv (deriv (nrLinearPotential δ (φ t) (ψ t))) x) t

/-- The matrix of the equations for `A` and `B`. -/
noncomputable def eckhausMatrix (ρ q k δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-((q + k) ^ 2 * (ρ ^ 2 + 2 * q * k + k ^ 2) : ℝ) + I * δ * (q ^ 2 - (q + k) ^ 2 : ℝ),
      -((q + k) ^ 2 * ρ ^ 2 : ℝ);
    -((q - k) ^ 2 * ρ ^ 2 : ℝ),
      -((q - k) ^ 2 * (ρ ^ 2 - 2 * q * k + k ^ 2) : ℝ) - I * δ * (q ^ 2 - (q - k) ^ 2 : ℝ)]

/-- The perturbation `e^{i(qx - δq²t)} (A e^{ikx} + conj B e^{-ikx})`. -/
noncomputable def eckhausPerturbation (q k δ : ℝ) (A B : ℝ → ℂ) : ℝ → ℝ → ℂ :=
  fun t x => A t * cexp (I * ((q + k : ℝ) * x - (δ * q ^ 2 * t : ℝ)))
    + conj (B t) * cexp (I * ((q - k : ℝ) * x - (δ * q ^ 2 * t : ℝ)))

private theorem contDiff_mul_cexp (c : ℂ) (q b : ℝ) :
    ContDiff ℝ 4 fun x : ℝ => c * cexp (I * (q * x - b)) :=
  contDiff_const.mul ((contDiff_const.mul
    ((contDiff_const.mul ofRealCLM.contDiff).sub contDiff_const)).cexp)

/-- The second derivative of a sum of two waves. -/
private theorem deriv_deriv_two_waves (a c : ℂ) (p r b : ℝ) :
    (deriv (deriv fun x : ℝ => a * cexp (I * (p * x - b)) + c * cexp (I * (r * x - b))))
      = fun x : ℝ => -(p : ℂ) ^ 2 * a * cexp (I * (p * x - b))
        + -(r : ℂ) ^ 2 * c * cexp (I * (r * x - b)) := by
  have step : ∀ a c : ℂ,
      (deriv fun x : ℝ => a * cexp (I * (p * x - b)) + c * cexp (I * (r * x - b)))
        = fun x : ℝ => I * p * a * cexp (I * (p * x - b))
          + I * r * c * cexp (I * (r * x - b)) := by
    intro a c
    funext x
    rw [deriv_fun_add ((contDiff_mul_cexp a p b).differentiable (by norm_num) x)
      ((contDiff_mul_cexp c r b).differentiable (by norm_num) x), deriv_mul_cexp,
      deriv_mul_cexp]
  rw [step, step]
  funext x
  linear_combination ((p : ℂ) ^ 2 * a * cexp (I * (p * x - b))
    + (r : ℂ) ^ 2 * c * cexp (I * (r * x - b))) * I_sq

/-- **The two coupled modes**: if `(A, B)` obeys the linear equations with `eckhausMatrix`, the
perturbation solves the linearized field equation. -/
theorem isLinearNonreciprocalCH_perturbation {ρ q : ℝ} (h : ρ ^ 2 = 1 - q ^ 2) (k δ : ℝ)
    {A B : ℝ → ℂ}
    (hA : ∀ t, HasDerivAt A
      (eckhausMatrix ρ q k δ 0 0 * A t + eckhausMatrix ρ q k δ 0 1 * B t) t)
    (hB : ∀ t, HasDerivAt B
      (eckhausMatrix ρ q k δ 1 0 * A t + eckhausMatrix ρ q k δ 1 1 * B t) t) :
    IsLinearNonreciprocalCH δ (nrWave ρ q δ) (eckhausPerturbation q k δ A B) := by
  have hC : (ρ : ℂ) ^ 2 = 1 - (q : ℂ) ^ 2 := by exact_mod_cast h
  have hfun : ∀ t, eckhausPerturbation q k δ A B t
      = fun x : ℝ => A t * cexp (I * ((q + k : ℝ) * x - (δ * q ^ 2 * t : ℝ)))
        + conj (B t) * cexp (I * ((q - k : ℝ) * x - (δ * q ^ 2 * t : ℝ))) := fun t => rfl
  refine ⟨fun t => ?_, fun t x => ?_⟩
  · rw [hfun]
    exact (contDiff_mul_cexp _ _ _).add (contDiff_mul_cexp _ _ _)
  set α : ℂ := -1 + 2 * (ρ : ℂ) ^ 2 + I * δ with hα
  have hμ : nrLinearPotential δ (nrWave ρ q δ t) (eckhausPerturbation q k δ A B t)
      = fun x : ℝ => ((α + ((q : ℂ) + k) ^ 2) * A t + (ρ : ℂ) ^ 2 * B t)
          * cexp (I * ((q + k : ℝ) * x - (δ * q ^ 2 * t : ℝ)))
        + ((α + ((q : ℂ) - k) ^ 2) * conj (B t) + (ρ : ℂ) ^ 2 * conj (A t))
          * cexp (I * ((q - k : ℝ) * x - (δ * q ^ 2 * t : ℝ))) := by
    funext y
    have hconj : ∀ p : ℝ, conj (cexp (I * ((p : ℝ) * y - (δ * q ^ 2 * t : ℝ))))
        = cexp (-(I * ((p : ℝ) * y - (δ * q ^ 2 * t : ℝ)))) := by
      intro p
      rw [← exp_conj]
      congr 1
      simp only [map_mul, map_sub, conj_I, conj_ofReal]
      ring
    have hsq : nrWave ρ q δ t y ^ 2
        * cexp (-(I * ((q + k : ℝ) * y - (δ * q ^ 2 * t : ℝ))))
          = (ρ : ℂ) ^ 2 * cexp (I * ((q - k : ℝ) * y - (δ * q ^ 2 * t : ℝ))) := by
      rw [nrWave_eq, mul_pow, sq (cexp _), mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hsq' : nrWave ρ q δ t y ^ 2
        * cexp (-(I * ((q - k : ℝ) * y - (δ * q ^ 2 * t : ℝ))))
          = (ρ : ℂ) ^ 2 * cexp (I * ((q + k : ℝ) * y - (δ * q ^ 2 * t : ℝ))) := by
      rw [nrWave_eq, mul_pow, sq (cexp _), mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [nrLinearPotential, normSq_nrWave, hfun, deriv_deriv_two_waves]
    simp only [map_add, map_mul, conj_conj, hconj]
    push_cast [hα] at hsq hsq' ⊢
    linear_combination (conj (A t)) * hsq + B t * hsq'
  rw [hμ, deriv_deriv_two_waves]
  have hphase : ∀ p : ℝ, HasDerivAt (fun s : ℝ => cexp (I * ((p : ℝ) * x - (δ * q ^ 2 * s : ℝ))))
      (cexp (I * ((p : ℝ) * x - (δ * q ^ 2 * t : ℝ))) * (I * -(δ * q ^ 2))) t := by
    intro p
    have := (((hasDerivAt_id t).const_mul (δ * q ^ 2)).ofReal_comp.const_sub
      ((p : ℂ) * x)).const_mul I
    simpa using this.cexp
  have hBc : HasDerivAt (fun s => conj (B s))
      (conj (eckhausMatrix ρ q k δ 1 0 * A t + eckhausMatrix ρ q k δ 1 1 * B t)) t :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hB t)
  refine (((hA t).fun_mul (hphase (q + k))).fun_add (hBc.fun_mul (hphase (q - k)))).congr_deriv ?_
  simp only [eckhausMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, map_add, map_mul, map_sub, map_neg, conj_I,
    conj_ofReal, hα]
  push_cast
  linear_combination
    (((q : ℂ) + k) ^ 2 * A t * cexp (I * (((q : ℂ) + k) * x - δ * q ^ 2 * t))
      + ((q : ℂ) - k) ^ 2 * conj (B t) * cexp (I * (((q : ℂ) - k) * x - δ * q ^ 2 * t))) * hC

/-- The growth rates `λ` of the modes: the roots of the characteristic polynomial of
`eckhausMatrix`. -/
def IsEckhausRate (ρ q k δ : ℝ) (lam : ℂ) : Prop :=
  lam ^ 2 - (eckhausMatrix ρ q k δ 0 0 + eckhausMatrix ρ q k δ 1 1) * lam
    + (eckhausMatrix ρ q k δ 0 0 * eckhausMatrix ρ q k δ 1 1
      - eckhausMatrix ρ q k δ 0 1 * eckhausMatrix ρ q k δ 1 0) = 0

/-- For a growth rate `λ` there is a mode `e^{λt}` that is not zero. -/
theorem exists_eckhaus_mode {ρ q k δ : ℝ} {lam : ℂ} (h : IsEckhausRate ρ q k δ lam) :
    ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0)
      ∧ (∀ t : ℝ, HasDerivAt (fun s : ℝ => cexp (lam * s) * a)
        (eckhausMatrix ρ q k δ 0 0 * (cexp (lam * t) * a)
          + eckhausMatrix ρ q k δ 0 1 * (cexp (lam * t) * b)) t)
      ∧ ∀ t : ℝ, HasDerivAt (fun s : ℝ => cexp (lam * s) * b)
        (eckhausMatrix ρ q k δ 1 0 * (cexp (lam * t) * a)
          + eckhausMatrix ρ q k δ 1 1 * (cexp (lam * t) * b)) t := by
  set M := eckhausMatrix ρ q k δ with hM
  have hd : (M - lam • 1).det = 0 := by
    unfold IsEckhausRate at h
    rw [← hM] at h
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one,
      one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, smul_eq_mul, mul_one, mul_zero,
      sub_zero]
    linear_combination h
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  have hexp : ∀ t : ℝ, HasDerivAt (fun s : ℝ => cexp (lam * s)) (cexp (lam * t) * lam) t := by
    intro t
    simpa using (((hasDerivAt_id t).ofReal_comp).const_mul lam).cexp
  have hrow : ∀ i, M i 0 * v 0 + M i 1 * v 1 = lam * v i := by
    intro i
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv i
  have hmode : ∀ (i : Fin 2) (t : ℝ), HasDerivAt (fun s : ℝ => cexp (lam * s) * v i)
      (M i 0 * (cexp (lam * t) * v 0) + M i 1 * (cexp (lam * t) * v 1)) t := by
    intro i t
    refine ((hexp t).mul_const (v i)).congr_deriv ?_
    linear_combination -(cexp (lam * t)) * hrow i
  refine ⟨v 0, v 1, ?_, hmode 0, hmode 1⟩
  by_contra hc
  rw [not_or, not_not, not_not] at hc
  exact hv0 (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])

/-- `(q + k)² (ρ² + 2qk + k²)`, minus the real part of the first diagonal entry of
`eckhausMatrix`; `-k` gives the second. -/
private noncomputable def eckX (ρ q k : ℝ) : ℝ := (q + k) ^ 2 * (ρ ^ 2 + 2 * q * k + k ^ 2)

/-- The number whose sign decides the stability. -/
private noncomputable def eckE (q k δ : ℝ) : ℝ :=
  (eckX (√(1 - q ^ 2)) q k + eckX (√(1 - q ^ 2)) q (-k)) ^ 2 * (k ^ 2 + 2 - 6 * q ^ 2)
    + 4 * δ ^ 2 * k ^ 2 * ((1 - q ^ 2 + 2 * q * k + k ^ 2) * (1 - q ^ 2 - 2 * q * k + k ^ 2))

/-- The characteristic equation after the shift `λ = z - 2iδqk`. -/
private theorem isEckhausRate_shift {q : ℝ} (hq : q ^ 2 ≤ 1) (k δ : ℝ) (z : ℂ) :
    IsEckhausRate (√(1 - q ^ 2)) q k δ (z - (2 * δ * q * k : ℝ) * I)
      ↔ z ^ 2 + (eckX (√(1 - q ^ 2)) q k + eckX (√(1 - q ^ 2)) q (-k) : ℝ) * z
        + ⟨eckX (√(1 - q ^ 2)) q k * eckX (√(1 - q ^ 2)) q (-k)
            - (q + k) ^ 2 * (q - k) ^ 2 * (1 - q ^ 2) ^ 2 + δ ^ 2 * k ^ 4,
          δ * k ^ 2 * (eckX (√(1 - q ^ 2)) q (-k) - eckX (√(1 - q ^ 2)) q k)⟩ = 0 := by
  have hs : (√(1 - q ^ 2)) ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
  have hsC : ((√(1 - q ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (q : ℂ) ^ 2 := by exact_mod_cast hs
  set c : ℂ := ⟨eckX (√(1 - q ^ 2)) q k * eckX (√(1 - q ^ 2)) q (-k)
      - (q + k) ^ 2 * (q - k) ^ 2 * (1 - q ^ 2) ^ 2 + δ ^ 2 * k ^ 4,
    δ * k ^ 2 * (eckX (√(1 - q ^ 2)) q (-k) - eckX (√(1 - q ^ 2)) q k)⟩ with hc
  have hc' : c = (eckX (√(1 - q ^ 2)) q k * eckX (√(1 - q ^ 2)) q (-k)
      - (q + k) ^ 2 * (q - k) ^ 2 * (1 - q ^ 2) ^ 2 + δ ^ 2 * k ^ 4 : ℝ)
      + (δ * k ^ 2 * (eckX (√(1 - q ^ 2)) q (-k) - eckX (√(1 - q ^ 2)) q k) : ℝ) * I :=
    (re_add_im c).symm
  unfold IsEckhausRate
  rw [hc']
  refine Eq.congr_left ?_
  simp only [eckhausMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_fin_one, Matrix.cons_val_one, eckX]
  push_cast
  rw [show ((√(1 - q ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (q : ℂ) ^ 2 from hsC]
  linear_combination (-((δ : ℂ) ^ 2 * k ^ 4)) * I_sq

/-- The difference of the two sides of the criterion of Routh and Hurwitz for the shifted
equation. -/
private theorem eckhaus_routh {q : ℝ} (hq : q ^ 2 ≤ 1) (k δ : ℝ) :
    (δ * k ^ 2 * (eckX (√(1 - q ^ 2)) q (-k) - eckX (√(1 - q ^ 2)) q k)) ^ 2
      - (eckX (√(1 - q ^ 2)) q k + eckX (√(1 - q ^ 2)) q (-k)) ^ 2
        * (eckX (√(1 - q ^ 2)) q k * eckX (√(1 - q ^ 2)) q (-k)
          - (q + k) ^ 2 * (q - k) ^ 2 * (1 - q ^ 2) ^ 2 + δ ^ 2 * k ^ 4)
      = -((q + k) ^ 2 * (q - k) ^ 2 * k ^ 2 * eckE q k δ) := by
  have hs : (√(1 - q ^ 2)) ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
  simp only [eckE, eckX, hs]
  ring

/-- **Eckhaus stability**: for `q² ≤ 1/3` every mode with `k ≠ 0, ±q` decays, whatever the
non-reciprocity `δ`. -/
theorem eckhaus_decay {q k δ : ℝ} (hq : q ^ 2 ≤ 1 / 3) (hk : k ≠ 0) (hkq : k ≠ q)
    (hkq' : k ≠ -q) {lam : ℂ} (h : IsEckhausRate (√(1 - q ^ 2)) q k δ lam) : lam.re < 0 := by
  have hq1 : q ^ 2 ≤ 1 := by linarith
  have hk2 : 0 < k ^ 2 := by positivity
  have hP : 0 < (q + k) ^ 2 :=
    sq_pos_of_ne_zero fun h0 => hkq' (by linarith)
  have hQ : 0 < (q - k) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hkq))
  have hs : (√(1 - q ^ 2)) ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
  have hα : 0 < 1 - q ^ 2 + 2 * q * k + k ^ 2 := by nlinarith [sq_nonneg (q + k)]
  have hβ : 0 < 1 - q ^ 2 - 2 * q * k + k ^ 2 := by nlinarith [sq_nonneg (q - k)]
  have hX : 0 < eckX (√(1 - q ^ 2)) q k := by
    rw [eckX, hs]
    exact mul_pos hP hα
  have hY : 0 < eckX (√(1 - q ^ 2)) q (-k) := by
    rw [eckX, hs, ← sub_eq_add_neg, neg_sq, mul_neg, ← sub_eq_add_neg]
    exact mul_pos hQ hβ
  have hE : 0 < eckE q k δ := by
    have h1 : 0 < k ^ 2 + 2 - 6 * q ^ 2 := by linarith
    unfold eckE
    have h2 : 0 ≤ 4 * δ ^ 2 * k ^ 2
        * ((1 - q ^ 2 + 2 * q * k + k ^ 2) * (1 - q ^ 2 - 2 * q * k + k ^ 2)) :=
      mul_nonneg (by positivity) (mul_pos hα hβ).le
    have h3 := mul_pos (pow_pos (add_pos hX hY) 2) h1
    linarith
  have hz := (isEckhausRate_shift hq1 k δ (lam + (2 * δ * q * k : ℝ) * I)).1
    (by rwa [add_sub_cancel_right])
  have hroot := (forall_root_re_neg_iff_of_complex (add_pos hX hY) _).2 (show _ < _ by
    have hr := eckhaus_routh hq1 k δ
    have hpos : 0 < (q + k) ^ 2 * (q - k) ^ 2 * k ^ 2 * eckE q k δ :=
      mul_pos (mul_pos (mul_pos hP hQ) hk2) hE
    dsimp only
    linarith) _ hz
  simpa using hroot

/-- **Eckhaus instability**: for `1/3 < q² < 1` there is a wave number `k` and a growing mode,
whatever the non-reciprocity `δ`. -/
theorem eckhaus_instability {q : ℝ} (hq : 1 / 3 < q ^ 2) (hq1 : q ^ 2 < 1) (δ : ℝ) :
    ∃ k : ℝ, k ≠ 0 ∧ k ≠ q ∧ k ≠ -q ∧ ∃ lam : ℂ,
      IsEckhausRate (√(1 - q ^ 2)) q k δ lam ∧ 0 < lam.re := by
  have hq0 : q ≠ 0 := by
    rintro rfl
    norm_num at hq
  have hq2 : 0 < q ^ 2 := by positivity
  have hs : (√(1 - q ^ 2)) ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
  -- for `k` near `0` the conditions hold by continuity
  set S : ℝ → ℝ := fun k => eckX (√(1 - q ^ 2)) q k + eckX (√(1 - q ^ 2)) q (-k) with hS
  have hSc : Continuous S := by
    unfold S eckX
    fun_prop
  have hEc : Continuous fun k => eckE q k δ := by
    unfold eckE eckX
    fun_prop
  have hS0 : 0 < S 0 := by
    have : S 0 = 2 * (q ^ 2 * (1 - q ^ 2)) := by
      simp only [hS, eckX, hs, neg_zero]
      ring
    rw [this]
    have : 0 < q ^ 2 * (1 - q ^ 2) := mul_pos hq2 (by linarith)
    linarith
  have hE0 : eckE q 0 δ < 0 := by
    have : eckE q 0 δ = S 0 ^ 2 * (2 - 6 * q ^ 2) := by
      simp only [eckE, hS, neg_zero]
      ring
    rw [this]
    exact mul_neg_of_pos_of_neg (pow_pos hS0 2) (by linarith)
  have hev : ∀ᶠ k in 𝓝 (0 : ℝ), 0 < S k ∧ eckE q k δ < 0 ∧ |k| < |q| :=
    (hSc.tendsto 0 |>.eventually (lt_mem_nhds hS0)).and
      ((hEc.tendsto 0 |>.eventually (gt_mem_nhds hE0)).and
        (continuous_abs.tendsto 0 |>.eventually (gt_mem_nhds (by simpa using hq0))))
  obtain ⟨k, hk0, hSk, hEk, hkq⟩ :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := {0}ᶜ)).and
      (hev.filter_mono nhdsWithin_le_nhds)).exists
  have hk : k ≠ 0 := hk0
  have hkq1 : k ≠ q := by
    rintro rfl
    exact lt_irrefl _ hkq
  have hkq2 : k ≠ -q := by
    rintro rfl
    rw [abs_neg] at hkq
    exact lt_irrefl _ hkq
  have hP : 0 < (q + k) ^ 2 := sq_pos_of_ne_zero fun h0 => hkq2 (by linarith)
  have hQ : 0 < (q - k) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.2 (Ne.symm hkq1))
  refine ⟨k, hk, hkq1, hkq2, ?_⟩
  set c : ℂ := ⟨eckX (√(1 - q ^ 2)) q k * eckX (√(1 - q ^ 2)) q (-k)
      - (q + k) ^ 2 * (q - k) ^ 2 * (1 - q ^ 2) ^ 2 + δ ^ 2 * k ^ 4,
    δ * k ^ 2 * (eckX (√(1 - q ^ 2)) q (-k) - eckX (√(1 - q ^ 2)) q k)⟩ with hc
  have hbad : S k ^ 2 * c.re < c.im ^ 2 := by
    have hr := eckhaus_routh hq1.le k δ
    have hneg : (q + k) ^ 2 * (q - k) ^ 2 * k ^ 2 * eckE q k δ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos hP hQ) (by positivity)) hEk
    simp only [hc, hS]
    linarith
  have hnot : ¬ ∀ z : ℂ, z ^ 2 + (S k : ℂ) * z + c = 0 → z.re < 0 := fun hall =>
    lt_asymm hbad ((forall_root_re_neg_iff_of_complex hSk c).1 hall)
  obtain ⟨z, hz⟩ := not_forall.1 hnot
  obtain ⟨hroot, hre⟩ := Classical.not_imp.1 hz
  refine ⟨z - (2 * δ * q * k : ℝ) * I, (isEckhausRate_shift hq1.le k δ z).2 hroot, ?_⟩
  have hre' : (z - (2 * δ * q * k : ℝ) * I).re = z.re := by simp
  rw [hre']
  refine lt_of_le_of_ne (not_lt.1 hre) fun h0 => ?_
  -- a purely imaginary root would give equality in the criterion
  have h1 := congrArg Complex.re hroot
  have h2 := congrArg Complex.im hroot
  simp only [sq z, add_re, mul_re, add_im, mul_im, ofReal_re, ofReal_im, ← h0, zero_re,
    zero_im, mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add] at h1 h2
  have hre2 : c.re = z.im ^ 2 := by linear_combination h1
  have him2 : c.im = -(S k * z.im) := by linear_combination h2
  rw [hre2, him2] at hbad
  exact lt_irrefl _ (lt_of_lt_of_eq hbad (by ring))

end PhysicsMath.SoftMatter.OddMatter
