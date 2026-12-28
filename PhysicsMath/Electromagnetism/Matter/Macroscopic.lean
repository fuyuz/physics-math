module

public import PhysicsMath.Electromagnetism.Matter.Molecules

/-!
# The macroscopic Maxwell equations

With `D = E + P` and `H = B - M`, Maxwell's equations for `E, B` with the charges of free particles
and of neutral molecules are equivalent to

`∇ · D = ρ_free`, `∇ × H - ∂_t D = j_free`, `∇ · B = 0`, `∇ × E + ∂_t B = 0`.

Moreover, the spatial average `⟨F⟩(t, x) = ∫ w(y) F(t, x - y) dy` of a solution of the microscopic
equations is a solution with the averaged sources. So the macroscopic equations follow from the
equations in vacuum; they are not a postulate.

## Physical assumptions
- Maxwell's equations in vacuum, `IsMaxwellSolution`: they follow from stationary action
  (`SolvesMaxwell.isMaxwellSolution`).
- The matter consists of free point charges and of neutral molecules. This is an input.

## Not covered
The microscopic field of a point charge is singular at the charge, so it is not one of the `C¹`
solutions that are averaged here. Averaging of distributional solutions is not treated. Nothing is
said about how `P` and `M` depend on the fields.

## Main definitions
- `IsMaxwellSolution`, `IsMacroscopicSolution`, `spatialAverage`

## Main results
- `isMaxwellSolution_bound_iff`: the sources `ρ_free - ∇·P` and `j_free + ∂_t P + ∇×M`
- `isMaxwellSolution_molecules_iff`: the same for free charges and molecules
- `boundCharge_conservation`, `freeCharge_conservation`
- `IsMaxwellSolution.spatialAverage`, `IsMaxwellSolution.macroscopic_average`

## References
- J. D. Jackson, *Classical Electrodynamics*, §6.6
- G. Russakoff, Am. J. Phys. **38** (1970) 1188
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism.Maxwell PhysicsMath.Electromagnetism.Electrostatics
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Matter

/-- A field of spatial vectors on spacetime. -/
abbrev Field := FourVector → Fin 3 → ℝ

/-- **Maxwell's equations** in vacuum for `E, B` with the charge density `ρ` and the current
density `j`, in Heaviside–Lorentz units with `c = 1`. -/
structure IsMaxwellSolution (ρ : FourVector → ℝ) (j E B : Field) : Prop where
  gauss : ∀ x, spatialDiv E x = ρ x
  ampere : ∀ x i, spatialCurl B x i - partialDeriv 0 (fun y => E y i) x = j x i
  gauss_magnetism : ∀ x, spatialDiv B x = 0
  faraday : ∀ x i, spatialCurl E x i + partialDeriv 0 (fun y => B y i) x = 0

/-- **The macroscopic Maxwell equations** for `E, B` in matter with polarization `P` and
magnetization `M`: with `D = E + P` and `H = B - M`, the sources are only the free charges. -/
structure IsMacroscopicSolution (ρ : FourVector → ℝ) (j P M E B : Field) : Prop where
  /-- `∇ · D = ρ_free`. -/
  gauss : ∀ x, spatialDiv (E + P) x = ρ x
  /-- `∇ × H - ∂_t D = j_free`. -/
  ampere : ∀ x i, spatialCurl (B - M) x i - partialDeriv 0 (fun y => (E + P) y i) x = j x i
  gauss_magnetism : ∀ x, spatialDiv B x = 0
  faraday : ∀ x i, spatialCurl E x i + partialDeriv 0 (fun y => B y i) x = 0

/-- The fields of a solution of the field equations of `Maxwell/` solve `IsMaxwellSolution`. -/
theorem SolvesMaxwell.isMaxwellSolution {J : Current} {A : Potential} (h : SolvesMaxwell J A) :
    IsMaxwellSolution (chargeDensity J) (currentDensity J) (electricField A) (magneticField A) where
  gauss := h.gauss
  ampere := h.ampere
  gauss_magnetism := gauss_magnetism h.contDiff
  faraday := faraday h.contDiff

/-! ### Sources with polarization and magnetization -/

theorem spatialDiv_add {F G : Field} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (x : FourVector) : spatialDiv (F + G) x = spatialDiv F x + spatialDiv G x := by
  simp only [spatialDiv, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ =>
    partialDeriv_add (differentiable_pi.1 hF i x) (differentiable_pi.1 hG i x)

theorem spatialCurl_sub {F G : Field} (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (x : FourVector) (i : Fin 3) :
    spatialCurl (F - G) x i = spatialCurl F x i - spatialCurl G x i := by
  have h : ∀ (μ : Fin 4) (j : Fin 3), partialDeriv μ (fun y => (F - G) y j) x
      = partialDeriv μ (fun y => F y j) x - partialDeriv μ (fun y => G y j) x := fun μ j =>
    partialDeriv_sub (differentiable_pi.1 hF j x) (differentiable_pi.1 hG j x)
  fin_cases i <;>
    simp only [spatialCurl, h, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> ring

/-- **The macroscopic equations are Maxwell's equations** with the charge density `ρ - ∇·P` and
the current density `j + ∂_t P + ∇×M`. -/
theorem isMaxwellSolution_bound_iff {ρ : FourVector → ℝ} {j P M E B : Field}
    (hP : Differentiable ℝ P) (hM : Differentiable ℝ M) (hE : Differentiable ℝ E)
    (hB : Differentiable ℝ B) :
    IsMaxwellSolution (fun x => ρ x - spatialDiv P x)
        (fun x i => j x i + (partialDeriv 0 (fun y => P y i) x + spatialCurl M x i)) E B ↔
      IsMacroscopicSolution ρ j P M E B := by
  have hg : ∀ x, spatialDiv E x = ρ x - spatialDiv P x ↔ spatialDiv (E + P) x = ρ x := by
    intro x
    rw [spatialDiv_add hE hP, eq_sub_iff_add_eq]
  have ha : ∀ x i, spatialCurl B x i - partialDeriv 0 (fun y => E y i) x
        = j x i + (partialDeriv 0 (fun y => P y i) x + spatialCurl M x i) ↔
      spatialCurl (B - M) x i - partialDeriv 0 (fun y => (E + P) y i) x = j x i := by
    intro x i
    have h : partialDeriv 0 (fun y => (E + P) y i) x
        = partialDeriv 0 (fun y => E y i) x + partialDeriv 0 (fun y => P y i) x :=
      partialDeriv_add (differentiable_pi.1 hE i x) (differentiable_pi.1 hP i x)
    rw [spatialCurl_sub hB hM, h]
    constructor <;> intro h' <;> linear_combination h'
  constructor
  · intro h
    exact ⟨fun x => (hg x).1 (h.gauss x), fun x i => (ha x i).1 (h.ampere x i),
      h.gauss_magnetism, h.faraday⟩
  · intro h
    exact ⟨fun x => (hg x).2 (h.gauss x), fun x i => (ha x i).2 (h.ampere x i),
      h.gauss_magnetism, h.faraday⟩

/-- `∇ · (∇ × M) = 0` for a `C²` field. -/
theorem spatialDiv_spatialCurl {M : Field} (hM : ContDiff ℝ 2 M) (x : FourVector) :
    spatialDiv (spatialCurl M) x = 0 := by
  have hMc : ∀ i, ContDiff ℝ 2 fun y => M y i := contDiff_pi.1 hM
  have hdM : ∀ (μ : Fin 4) (i : Fin 3), Differentiable ℝ (partialDeriv μ fun y => M y i) :=
    fun μ i => (contDiff_partialDeriv (n := 1) (hMc i)).differentiable one_ne_zero
  have e : ∀ (a b : Fin 4) (i k : Fin 3) (c : Fin 4),
      partialDeriv c (fun y => partialDeriv a (fun z => M z i) y
        - partialDeriv b (fun z => M z k) y) x
      = partialDeriv c (partialDeriv a fun z => M z i) x
        - partialDeriv c (partialDeriv b fun z => M z k) x := fun a b i k c =>
    partialDeriv_sub (hdM a i x) (hdM b k x)
  have h12 : partialDeriv 1 (partialDeriv 2 fun z => M z 2) x
      = partialDeriv 2 (partialDeriv 1 fun z => M z 2) x := partialDeriv_comm (hMc 2) _ _ _
  have h13 : partialDeriv 1 (partialDeriv 3 fun z => M z 1) x
      = partialDeriv 3 (partialDeriv 1 fun z => M z 1) x := partialDeriv_comm (hMc 1) _ _ _
  have h23 : partialDeriv 2 (partialDeriv 3 fun z => M z 0) x
      = partialDeriv 3 (partialDeriv 2 fun z => M z 0) x := partialDeriv_comm (hMc 0) _ _ _
  have s1 : (1 : Fin 4) = Fin.succ (0 : Fin 3) := by decide
  have s2 : (2 : Fin 4) = Fin.succ (1 : Fin 3) := by decide
  have s3 : (3 : Fin 4) = Fin.succ (2 : Fin 3) := by decide
  unfold spatialDiv
  simp only [Fin.sum_univ_three, spatialCurl, Matrix.cons_val, e, ← s1, ← s2, ← s3]
  rw [h12, h13, h23]
  ring

/-- **Conservation of the bound charge**: `ρ_b = -∇·P` and `j_b = ∂_t P + ∇×M` satisfy the
continuity equation, for all `C²` fields `P` and `M`. -/
theorem boundCharge_conservation {P M : Field} (hP : ContDiff ℝ 2 P) (hM : ContDiff ℝ 2 M)
    (x : FourVector) :
    partialDeriv 0 (fun y => -spatialDiv P y) x
      + spatialDiv (fun y i => partialDeriv 0 (fun z => P z i) y + spatialCurl M y i) x = 0 := by
  have hPc : ∀ i, ContDiff ℝ 2 fun y => P y i := contDiff_pi.1 hP
  have hMc : ∀ i, ContDiff ℝ 2 fun y => M y i := contDiff_pi.1 hM
  have hdP : ∀ (μ : Fin 4) (i : Fin 3), Differentiable ℝ (partialDeriv μ fun y => P y i) :=
    fun μ i => (contDiff_partialDeriv (n := 1) (hPc i)).differentiable one_ne_zero
  have hdM : ∀ (μ : Fin 4) (i : Fin 3), Differentiable ℝ (partialDeriv μ fun y => M y i) :=
    fun μ i => (contDiff_partialDeriv (n := 1) (hMc i)).differentiable one_ne_zero
  have h0 : partialDeriv 0 (fun y => -spatialDiv P y) x
      = -∑ i : Fin 3, partialDeriv i.succ (partialDeriv 0 fun y => P y i) x := by
    rw [partialDeriv_neg]
    unfold spatialDiv
    rw [partialDeriv_sum (f := fun (i : Fin 3) y => partialDeriv i.succ (fun z => P z i) y)
      fun i _ => hdP i.succ i x]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => partialDeriv_comm (hPc i) _ _ _)
  have h1 : spatialDiv (fun y i => partialDeriv 0 (fun z => P z i) y + spatialCurl M y i) x
      = (∑ i : Fin 3, partialDeriv i.succ (partialDeriv 0 fun y => P y i) x)
        + spatialDiv (spatialCurl M) x := by
    have hc : ∀ i : Fin 3, Differentiable ℝ fun y => spatialCurl M y i := by
      intro i
      fin_cases i <;> exact (hdM _ _).sub (hdM _ _)
    unfold spatialDiv
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => partialDeriv_add (hdP 0 i x) (hc i x)
  rw [h0, h1, spatialDiv_spatialCurl hM]
  ring

/-! ### Free charges and molecules -/

section Matter

variable {κ Λ : Type*} [Fintype κ] [Fintype Λ] {w : Space → ℝ}

/-- The averaged charge density `∑ e_l w(x - Y_l)` of free point charges. -/
def freeCharge (w : Space → ℝ) (e : Λ → ℝ) (Y : Λ → ℝ → Space) (p : FourVector) : ℝ :=
  ∑ l, e l * movingWeight w (Y l) p

/-- The averaged current density `∑ e_l Y_l' w(x - Y_l)` of free point charges. -/
noncomputable def freeCurrent (w : Space → ℝ) (e : Λ → ℝ) (Y : Λ → ℝ → Space) : Field :=
  fun p i => ∑ l, e l * (deriv (Y l) (p 0) i * movingWeight w (Y l) p)

/-- The polarization of a family of molecules. -/
noncomputable def totalPolarization (mol : κ → Molecule) (w : Space → ℝ) : Field :=
  fun p i => ∑ k, (mol k).polarization w p i

/-- The magnetization of a family of molecules. -/
noncomputable def totalMagnetization (mol : κ → Molecule) (w : Space → ℝ) : Field :=
  fun p i => ∑ k, (mol k).magnetization w p i

theorem differentiable_totalPolarization (hw : ContDiff ℝ 1 w) (mol : κ → Molecule) :
    Differentiable ℝ (totalPolarization mol w) :=
  differentiable_pi.2 fun i => Differentiable.fun_sum fun k _ =>
    (mol k).differentiable_polarization hw i

theorem differentiable_totalMagnetization (hw : ContDiff ℝ 1 w) (mol : κ → Molecule) :
    Differentiable ℝ (totalMagnetization mol w) :=
  differentiable_pi.2 fun i => Differentiable.fun_sum fun k _ =>
    (mol k).differentiable_magnetization hw i

theorem sum_chargeDensity_eq (hw : ContDiff ℝ 1 w) (mol : κ → Molecule) (p : FourVector) :
    ∑ k, (mol k).chargeDensity w p = -spatialDiv (totalPolarization mol w) p := by
  simp only [(mol _).chargeDensity_eq_neg_div hw, Finset.sum_neg_distrib, spatialDiv,
    totalPolarization]
  rw [Finset.sum_comm]
  exact congrArg _ (Finset.sum_congr rfl fun i _ =>
    (partialDeriv_sum (f := fun k y => (mol k).polarization w y i)
      fun k _ => (mol k).differentiable_polarization hw i p).symm)

theorem sum_currentDensity_eq (hw : ContDiff ℝ 1 w) (mol : κ → Molecule) (p : FourVector)
    (i : Fin 3) :
    ∑ k, (mol k).currentDensity w p i
      = partialDeriv 0 (fun y => totalPolarization mol w y i) p
        + spatialCurl (totalMagnetization mol w) p i := by
  have hP : ∀ (μ : Fin 4) (j : Fin 3), partialDeriv μ (fun y => totalPolarization mol w y j) p
      = ∑ k, partialDeriv μ (fun y => (mol k).polarization w y j) p := fun μ j =>
    partialDeriv_sum fun k _ => (mol k).differentiable_polarization hw j p
  have hM : ∀ (μ : Fin 4) (j : Fin 3), partialDeriv μ (fun y => totalMagnetization mol w y j) p
      = ∑ k, partialDeriv μ (fun y => (mol k).magnetization w y j) p := fun μ j =>
    partialDeriv_sum fun k _ => (mol k).differentiable_magnetization hw j p
  have hc : spatialCurl (totalMagnetization mol w) p i
      = ∑ k, spatialCurl ((mol k).magnetization w) p i := by
    fin_cases i <;>
      simp only [spatialCurl, hM, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val,
        Finset.sum_sub_distrib]
  rw [hP, hc, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => (mol k).currentDensity_eq hw p i

/-- **The macroscopic Maxwell equations from the charges of matter**: with the averaged charge and
current of free charges and neutral molecules as sources, Maxwell's equations are the macroscopic
equations with the polarization and magnetization of the molecules. -/
theorem isMaxwellSolution_molecules_iff (hw : ContDiff ℝ 1 w) (mol : κ → Molecule) (e : Λ → ℝ)
    (Y : Λ → ℝ → Space) {E B : Field} (hE : Differentiable ℝ E) (hB : Differentiable ℝ B) :
    IsMaxwellSolution (fun p => freeCharge w e Y p + ∑ k, (mol k).chargeDensity w p)
        (fun p i => freeCurrent w e Y p i + ∑ k, (mol k).currentDensity w p i) E B ↔
      IsMacroscopicSolution (freeCharge w e Y) (freeCurrent w e Y) (totalPolarization mol w)
        (totalMagnetization mol w) E B := by
  rw [← isMaxwellSolution_bound_iff (differentiable_totalPolarization hw mol)
    (differentiable_totalMagnetization hw mol) hE hB]
  simp only [sum_chargeDensity_eq hw, sum_currentDensity_eq hw, ← sub_eq_add_neg]

/-- Conservation of the averaged free charge. -/
theorem freeCharge_conservation (hw : ContDiff ℝ 1 w) (e : Λ → ℝ) {Y : Λ → ℝ → Space}
    (hY : ∀ l, ContDiff ℝ 2 (Y l)) (p : FourVector) :
    partialDeriv 0 (freeCharge w e Y) p + spatialDiv (freeCurrent w e Y) p = 0 := by
  have hY1 : ∀ l, ContDiff ℝ 1 (Y l) := fun l => (hY l).of_le one_le_two
  have hW : ∀ l, DifferentiableAt ℝ (movingWeight w (Y l)) p := fun l =>
    (contDiff_movingWeight hw (hY1 l)).differentiable one_ne_zero p
  have hv : ∀ l (j : Fin 3), Differentiable ℝ fun t => deriv (Y l) t j := fun l j =>
    differentiable_pi.1 ((ContDiff.deriv' (n := 1) (hY l)).differentiable one_ne_zero) j
  have h0 : partialDeriv 0 (freeCharge w e Y) p = -∑ l, e l
      * ∑ j, deriv (Y l) (p 0) j * partialDeriv j w (spatial p - Y l (p 0)) := by
    unfold freeCharge
    rw [partialDeriv_sum (f := fun l q => e l * movingWeight w (Y l) q)
      fun l _ => (hW l).const_mul _, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [partialDeriv_const_mul _ (hW l), partialDeriv_zero_movingWeight hw (hY1 l), mul_neg]
  have hj : ∀ j : Fin 3, partialDeriv j.succ (fun y => freeCurrent w e Y y j) p
      = ∑ l, e l * (deriv (Y l) (p 0) j * partialDeriv j w (spatial p - Y l (p 0))) := by
    intro j
    have hct : ∀ l, DifferentiableAt ℝ (fun q : FourVector => deriv (Y l) (q 0) j) p := fun l =>
      (hv l j _).comp p (differentiableAt_apply 0 p)
    have hct0 : ∀ l, partialDeriv j.succ (fun q : FourVector => deriv (Y l) (q 0) j) p = 0 := by
      intro l
      have h : HasFDerivAt (fun q : FourVector => deriv (Y l) (q 0) j) _ p :=
        (hv l j (p 0)).hasFDerivAt.comp (f := fun q : FourVector => q 0) p (hasFDerivAt_apply 0 p)
      simp [partialDeriv, h.fderiv, (Fin.succ_ne_zero j).symm]
    unfold freeCurrent
    rw [partialDeriv_sum (f := fun l q => e l * (deriv (Y l) (q 0) j * movingWeight w (Y l) q))
      fun l _ => ((hct l).mul (hW l)).const_mul _]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hm : DifferentiableAt ℝ
        (fun q : FourVector => deriv (Y l) (q 0) j * movingWeight w (Y l) q) p :=
      (hct l).mul (hW l)
    rw [partialDeriv_const_mul _ hm, partialDeriv_mul (hct l) (hW l), hct0,
      partialDeriv_succ_movingWeight hw (hY1 l), zero_mul, zero_add]
  simp only [spatialDiv, hj, h0]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, neg_add_cancel]

end Matter

/-! ### Averaging the microscopic fields -/

/-- The event `(0, y)`. -/
def atTimeZero : Space →L[ℝ] FourVector :=
  ContinuousLinearMap.pi (Fin.cons 0 fun i =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)

/-- The **spatial average** `⟨f⟩(t, x) = ∫ w(y) f(t, x - y) dy`. -/
noncomputable def spatialAverage (w : Space → ℝ) (f : FourVector → ℝ) (p : FourVector) : ℝ :=
  ∫ y, w y * f (p - atTimeZero y)

/-- The spatial average of a vector field, component by component. -/
noncomputable def spatialAverageField (w : Space → ℝ) (F : Field) : Field :=
  fun p i => spatialAverage w (fun q => F q i) p

variable {w : Space → ℝ}

theorem differentiable_spatialAverage (hw : Continuous w) (hws : HasCompactSupport w)
    {f : FourVector → ℝ} (hf : ContDiff ℝ 1 f) : Differentiable ℝ (spatialAverage w f) := fun p =>
  (hasFDerivAt_integral_weight hw hws hf atTimeZero p).differentiableAt

theorem differentiable_spatialAverageField (hw : Continuous w) (hws : HasCompactSupport w)
    {F : Field} (hF : ContDiff ℝ 1 F) : Differentiable ℝ (spatialAverageField w F) :=
  differentiable_pi.2 fun i => differentiable_spatialAverage hw hws (contDiff_pi.1 hF i)

theorem integrable_weight_mul (hw : Continuous w) (hws : HasCompactSupport w)
    {f : FourVector → ℝ} (hf : Continuous f) (p : FourVector) :
    Integrable fun y => w y * f (p - atTimeZero y) :=
  (hw.mul (hf.comp (continuous_const.sub atTimeZero.continuous))).integrable_of_hasCompactSupport
    hws.mul_right

/-- **Averaging commutes with Maxwell's equations**: the average of a `C¹` solution solves the
equations with the averaged sources. -/
theorem IsMaxwellSolution.spatialAverage {ρ : FourVector → ℝ} {j E B : Field}
    (h : IsMaxwellSolution ρ j E B) (hE : ContDiff ℝ 1 E) (hB : ContDiff ℝ 1 B)
    (hw : Continuous w) (hws : HasCompactSupport w) :
    IsMaxwellSolution (Matter.spatialAverage w ρ) (spatialAverageField w j)
      (spatialAverageField w E) (spatialAverageField w B) := by
  have hEc : ∀ i, ContDiff ℝ 1 fun y => E y i := contDiff_pi.1 hE
  have hBc : ∀ i, ContDiff ℝ 1 fun y => B y i := contDiff_pi.1 hB
  have hcont : ∀ {f : FourVector → ℝ}, ContDiff ℝ 1 f → ∀ μ, Continuous (partialDeriv μ f) :=
    fun hf μ => continuous_partialDeriv hf
  -- derivative of an average
  have hd : ∀ {F : Field}, (∀ i, ContDiff ℝ 1 fun y => F y i) → ∀ (μ : Fin 4) (i : Fin 3)
      (p : FourVector), partialDeriv μ (fun q => spatialAverageField w F q i) p
        = ∫ y, w y * partialDeriv μ (fun q => F q i) (p - atTimeZero y) := fun hF μ i p =>
    partialDeriv_integral_weight hw hws (hF i) atTimeZero μ p
  have hint : ∀ {F : Field}, (∀ i, ContDiff ℝ 1 fun y => F y i) → ∀ (μ : Fin 4) (i : Fin 3)
      (p : FourVector), Integrable fun y =>
        w y * partialDeriv μ (fun q => F q i) (p - atTimeZero y) := fun hF μ i p =>
    integrable_weight_mul hw hws (hcont (hF i) μ) p
  have hdiv : ∀ {F : Field}, (∀ i, ContDiff ℝ 1 fun y => F y i) → ∀ p : FourVector,
      spatialDiv (spatialAverageField w F) p
        = ∫ y, w y * spatialDiv F (p - atTimeZero y) := by
    intro F hF p
    simp only [spatialDiv, hd hF, Finset.mul_sum]
    rw [integral_finsetSum _ fun i _ => hint hF i.succ i p]
  have hcurl : ∀ {F : Field}, (∀ i, ContDiff ℝ 1 fun y => F y i) → ∀ (p : FourVector) (i : Fin 3),
      spatialCurl (spatialAverageField w F) p i
          = (∫ y, w y * spatialCurl F (p - atTimeZero y) i)
        ∧ Integrable fun y => w y * spatialCurl F (p - atTimeZero y) i := by
    intro F hF p i
    have key : ∀ (μ ν : Fin 4) (a b : Fin 3),
        partialDeriv μ (fun q => spatialAverageField w F q a) p
            - partialDeriv ν (fun q => spatialAverageField w F q b) p
          = (∫ y, w y * (partialDeriv μ (fun q => F q a) (p - atTimeZero y)
              - partialDeriv ν (fun q => F q b) (p - atTimeZero y)))
          ∧ Integrable fun y => w y * (partialDeriv μ (fun q => F q a) (p - atTimeZero y)
              - partialDeriv ν (fun q => F q b) (p - atTimeZero y)) := by
      intro μ ν a b
      simp only [mul_sub]
      refine ⟨?_, (hint hF μ a p).sub (hint hF ν b p)⟩
      rw [integral_sub (hint hF μ a p) (hint hF ν b p), hd hF, hd hF]
    fin_cases i <;> exact key _ _ _ _
  have hE0 : ∀ i : Fin 3, ∀ p : FourVector, Integrable fun y =>
      w y * partialDeriv 0 (fun q => E q i) (p - atTimeZero y) := fun i p => hint hEc 0 i p
  refine ⟨fun p => ?_, fun p i => ?_, fun p => ?_, fun p i => ?_⟩
  · rw [hdiv hEc]
    simp only [h.gauss, Matter.spatialAverage]
  · rw [(hcurl hBc p i).1, hd hEc, ← integral_sub (hcurl hBc p i).2 (hE0 i p)]
    simp only [← mul_sub, h.ampere, spatialAverageField, Matter.spatialAverage]
  · rw [hdiv hBc]
    simp only [h.gauss_magnetism, mul_zero, integral_zero]
  · rw [(hcurl hEc p i).1, hd hBc, ← integral_add (hcurl hEc p i).2 (hint hBc 0 i p)]
    simp only [← mul_add, h.faraday, mul_zero, integral_zero]

/-- **The macroscopic equations follow from the microscopic ones by averaging**: if the averages
of the microscopic sources are those of free charges, polarization and magnetization, then the
averaged fields solve the macroscopic Maxwell equations. -/
theorem IsMaxwellSolution.macroscopic_average {ρ ρf : FourVector → ℝ} {j jf P M E B : Field}
    (h : IsMaxwellSolution ρ j E B) (hE : ContDiff ℝ 1 E) (hB : ContDiff ℝ 1 B)
    (hw : Continuous w) (hws : HasCompactSupport w) (hP : Differentiable ℝ P)
    (hM : Differentiable ℝ M)
    (hρ : ∀ p, Matter.spatialAverage w ρ p = ρf p - spatialDiv P p)
    (hj : ∀ p i, spatialAverageField w j p i
      = jf p i + (partialDeriv 0 (fun y => P y i) p + spatialCurl M p i)) :
    IsMacroscopicSolution ρf jf P M (spatialAverageField w E) (spatialAverageField w B) := by
  refine (isMaxwellSolution_bound_iff hP hM (differentiable_spatialAverageField hw hws hE)
    (differentiable_spatialAverageField hw hws hB)).1 ?_
  have h' := h.spatialAverage hE hB hw hws
  exact ⟨fun p => (h'.gauss p).trans (hρ p), fun p i => (h'.ampere p i).trans (hj p i),
    h'.gauss_magnetism, h'.faraday⟩

/-- The average of the fields of a `C²` potential solves the equations with the averaged
sources. -/
theorem SolvesMaxwell.spatialAverage {J : Current} {A : Potential} (h : SolvesMaxwell J A)
    (hw : Continuous w) (hws : HasCompactSupport w) :
    IsMaxwellSolution (Matter.spatialAverage w (chargeDensity J))
      (spatialAverageField w (currentDensity J)) (spatialAverageField w (electricField A))
      (spatialAverageField w (magneticField A)) := by
  have hF : ∀ μ ν, ContDiff ℝ 1 fun x => fieldStrength A x μ ν := fun μ ν =>
    contDiff_fieldStrength (n := 1) h.contDiff μ ν
  refine (SolvesMaxwell.isMaxwellSolution h).spatialAverage ?_ ?_ hw hws
  · exact contDiff_pi.2 fun i => hF _ _
  · refine contDiff_pi.2 fun i => ?_
    fin_cases i <;> exact hF _ _

end PhysicsMath.Electromagnetism.Matter
