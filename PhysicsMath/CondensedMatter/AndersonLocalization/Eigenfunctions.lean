module

public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import PhysicsMath.CondensedMatter.AndersonLocalization.FractionalMoments
public import PhysicsMath.CondensedMatter.AndersonLocalization.SpectralAveraging

/-!
# Localization of the eigenfunctions

An eigenfunction with energy `E` is determined by its value at a site `x`:
`ψ y = -ψ x ∑_u G_{V∖x}(y, u; E) T u x`. The sum does not depend on the potential at `x`, so
spectral averaging over that potential and the exponential decay of the fractional moments give,
for `x ≠ y` and `0 < s < 1`,

`E ∑_n |ψ_n(x)|^{2-s} |ψ_n(y)|^s ≤ K q^{dist x y}`,

where `q = D C/λ^s ≤ 1` and `K = (R/λ) · 2 (τ + D + λ B)`, if the on-site energies are at most `τ`
and the potential at most `B` in modulus.

## Physical assumptions
As in `Basic`. In addition the potential is bounded: `|ω x| ≤ B`.

## Not covered
Unbounded potentials (for instance Gaussian ones); decay of single eigenfunctions with
probability one.

## Main definitions
- `eigenfunctionBound M lam s x y ω E`: `∑_u |T u x|^s |G_{V∖x}(y, u; E)|^s`, a measurable bound
  that does not depend on a choice of eigenvectors

## Main results
- `sum_eigenfunctions_le`: the sum over the eigenfunctions is at most the integral of that bound
  over the spectral measure of `x`
- `lintegral_eigenfunctionBound_le`: its average decays exponentially

## References
- M. Aizenman, *Localization at weak disorder: some elementary bounds*, Rev. Math. Phys. **6**,
  1163 (1994)
- G. M. Graf, *Anderson localization and the space-time characteristic of continuum states*,
  J. Stat. Phys. **75**, 337 (1994)
- M. Aizenman, S. Warzel, *Random Operators*, Graduate Studies in Mathematics 168, AMS (2015),
  ch. 7
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.AndersonLocalization

open Matrix Complex MeasureTheory
open PhysicsMath.Mathematics
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ} (M : Hopping V D) (lam s : ℝ)

/-- `g(E) = ∑_u |T u x|^s |G_{V∖x}(y, u; E)|^s`, and `∞` if `E` is an eigenvalue of the
Hamiltonian with the site `x` removed. It does not depend on the potential at `x`. -/
noncomputable def eigenfunctionBound (x y : V) (ω : V → ℝ) (E : ℝ) : ℝ≥0∞ :=
  if (restrictedMatrix (hamiltonian M lam ω) (Finset.univ.erase x) E).det = 0 then ∞
  else ∑ u, ‖M.T u x‖ₑ ^ s * ‖green M lam ω (Finset.univ.erase x) E y u‖ₑ ^ s

theorem measurable_eigenfunctionBound (x y : V) :
    Measurable (Function.uncurry (eigenfunctionBound M lam s x y)) := by
  have hg : ∀ u, Measurable fun p : (V → ℝ) × ℝ =>
      green M lam p.1 (Finset.univ.erase x) (p.2 : ℂ) y u := fun u =>
    measurable_restrictedResolvent (M := fun p : (V → ℝ) × ℝ => hamiltonian M lam p.1)
      (w := fun p => (p.2 : ℂ)) ((continuous_hamiltonian M lam).comp continuous_fst)
      (continuous_ofReal.comp continuous_snd) (Finset.univ.erase x) y u
  have hsum : Measurable fun p : (V → ℝ) × ℝ =>
      ∑ u, ‖M.T u x‖ₑ ^ s * ‖green M lam p.1 (Finset.univ.erase x) (p.2 : ℂ) y u‖ₑ ^ s :=
    Finset.measurable_fun_sum _ fun u _ => ((hg u).eNorm.pow_const s).const_mul _
  exact Measurable.ite (measurable_det_restrictedMatrix_hamiltonian M lam _
    (measurableSet_singleton 0)) measurable_const hsum

theorem eigenfunctionBound_update (x y : V) (ω : V → ℝ) (v : ℝ) :
    eigenfunctionBound M lam s x y (Function.update ω x v)
      = eigenfunctionBound M lam s x y ω := by
  funext E
  have h : restrictedMatrix (hamiltonian M lam (Function.update ω x v)) (Finset.univ.erase x) E
      = restrictedMatrix (hamiltonian M lam ω) (Finset.univ.erase x) E := by
    refine restrictedMatrix_congr fun p hp q _ => ?_
    have hpx : p ≠ x := Finset.ne_of_mem_erase hp
    simp only [hamiltonian, Matrix.add_apply, diagonal_apply, Function.update_of_ne hpx]
  simp only [eigenfunctionBound, h,
    green_update_of_notMem M lam ω (Finset.notMem_erase x Finset.univ)]

variable {s}

/-- **The eigenfunctions are bounded by the Green function**: for `x ≠ y`,
`∑_n |ψ_n(x)|^{2-s} |ψ_n(y)|^s ≤ ∫ g dμ^x`. -/
theorem sum_eigenfunctions_le (hs : 0 < s) (hs1 : s ≤ 1) (ω : V → ℝ) {x y : V} (hxy : x ≠ y) :
    ∑ n, ENNReal.ofReal
        (‖(isHermitian_hamiltonian M lam ω).eigenvectorBasis n x‖ ^ (2 - s)
          * ‖(isHermitian_hamiltonian M lam ω).eigenvectorBasis n y‖ ^ s)
      ≤ ∫⁻ E, eigenfunctionBound M lam s x y ω E ∂spectralMeasure M lam ω x := by
  set hH := isHermitian_hamiltonian M lam ω
  rw [spectralMeasure, lintegral_siteMeasure]
  refine Finset.sum_le_sum fun n _ => ?_
  obtain ⟨ψ, hψ⟩ : ∃ ψ : V → ℂ, ψ = fun a => hH.eigenvectorBasis n a := ⟨_, rfl⟩
  have hbψ : ∀ a, hH.eigenvectorBasis n a = ψ a := fun a => by rw [hψ]
  simp only [hbψ]
  by_cases hx : ψ x = 0
  · simp [hx, Real.zero_rpow (show 2 - s ≠ 0 by linarith)]
  unfold eigenfunctionBound
  split_ifs with hdet
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.2 (pow_pos (norm_pos_iff.2 hx) 2)).ne']
    exact le_top
  have heig : hamiltonian M lam ω *ᵥ ψ = (hH.eigenvalues n : ℂ) • ψ :=
    by
      rw [hψ, hH.mulVec_eigenvectorBasis n]
      exact funext fun a => Complex.real_smul
  have h := eigenvector_eq_restrictedResolvent heig hxy.symm (isUnit_iff_ne_zero.2 hdet)
  set t := ∑ u, green M lam ω (Finset.univ.erase x) (hH.eigenvalues n) y u
    * hamiltonian M lam ω u x with ht
  change ψ y = -(ψ x * t) at h
  have hsum : ‖t‖ₑ ^ s ≤ ∑ u, ‖M.T u x‖ₑ ^ s
      * ‖green M lam ω (Finset.univ.erase x) (hH.eigenvalues n) y u‖ₑ ^ s := by
    refine (ENNReal.rpow_le_rpow (eNorm_sum_le _ _) hs.le).trans ?_
    refine (Finset.le_sum_of_subadditive (fun c : ℝ≥0∞ => c ^ s)
      (ENNReal.zero_rpow_of_pos hs).le
      (fun c d => ENNReal.rpow_add_le_add_rpow c d hs.le hs1) _ _).trans
      (Finset.sum_le_sum fun u _ => le_of_eq ?_)
    by_cases hu : u = x
    · rw [green, restrictedResolvent_eq_zero_right (by rw [hu]; exact Finset.notMem_erase x _)]
      simp [ENNReal.zero_rpow_of_pos hs]
    · rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hs.le,
        hamiltonian_apply_of_ne M lam ω hu, mul_comm]
  have hreal : ‖ψ x‖ ^ (2 - s) * ‖ψ y‖ ^ s = ‖ψ x‖ ^ 2 * ‖t‖ ^ s := by
    have hx0 : 0 < ‖ψ x‖ := norm_pos_iff.2 hx
    rw [h, norm_neg, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), ← mul_assoc,
      ← Real.rpow_add hx0, sub_add_cancel, Real.rpow_two]
  rw [hreal, ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _)
    hs.le, ofReal_norm]
  exact mul_le_mul_right hsum _

/-- All eigenvalues lie in `[-(τ + D + λB), τ + D + λB]` if the on-site energies are at most `τ`
and the potential at most `B` in modulus (Gershgorin). -/
theorem abs_eigenvalues_le {τ B : ℝ} (hlam : 0 ≤ lam) (hτ : ∀ x, ‖M.T x x‖ ≤ τ) {ω : V → ℝ}
    (hω : ∀ x, |ω x| ≤ B) (n : V) :
    |(isHermitian_hamiltonian M lam ω).eigenvalues n| ≤ τ + D + lam * B := by
  set hH := isHermitian_hamiltonian M lam ω
  set ψ : V → ℂ := fun a => hH.eigenvectorBasis n a with hψ
  have heig : hamiltonian M lam ω *ᵥ ψ = (hH.eigenvalues n : ℂ) • ψ :=
    (hH.mulVec_eigenvectorBasis n).trans (funext fun a => Complex.real_smul)
  have hψ0 : ψ ≠ 0 := fun h => by
    have h1 := sum_norm_sq_eigenvectorBasis hH n
    have h2 : ∀ a, hH.eigenvectorBasis n a = 0 := fun a => congrFun h a
    simp [h2] at h1
  have hev : Module.End.HasEigenvalue (hamiltonian M lam ω).mulVecLin (hH.eigenvalues n : ℂ) :=
    Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 heig, hψ0⟩
  obtain ⟨k, hk⟩ := eigenvalue_mem_ball hev
  rw [mem_closedBall_iff_norm] at hk
  have hrow : ∑ j ∈ Finset.univ.erase k, ‖hamiltonian M lam ω k j‖ ≤ D := by
    have h : ∀ j ∈ Finset.univ.erase k, ‖hamiltonian M lam ω k j‖
        ≤ if j ≠ k ∧ M.T k j ≠ 0 then 1 else 0 := by
      intro j hj
      have hjk := Finset.ne_of_mem_erase hj
      rw [hamiltonian_apply_of_ne M lam ω hjk.symm]
      split_ifs with h
      · exact M.norm_le k j hjk.symm
      · rw [not_and_or, not_not, not_not] at h
        rw [h.resolve_left hjk, norm_zero]
    refine (Finset.sum_le_sum h).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun _ _ _ => by positivity).trans ?_)
    rw [Finset.sum_boole]
    exact Nat.cast_le.2 (M.card_le k)
  have hdiag : ‖hamiltonian M lam ω k k‖ ≤ τ + lam * B := by
    rw [hamiltonian_apply_self]
    refine (norm_add_le _ _).trans (add_le_add (hτ k) ?_)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left (hω k) hlam
  have h := norm_le_norm_add_norm_sub' (hH.eigenvalues n : ℂ) (hamiltonian M lam ω k k)
  rw [Complex.norm_real, Real.norm_eq_abs] at h
  linarith

/-- The constant `K = (R/λ) · 2 (τ + D + λB)`: the bound for the density times the length of an
interval that contains the spectrum. -/
noncomputable def localizationConstant (P : Disorder) (D : ℕ) (lam τ B : ℝ) : ℝ :=
  P.R / lam * (2 * (τ + D + lam * B))

/-- `K ≥ 1`: a density at most `R` on `[-B, B]` needs `2RB ≥ 1`. -/
theorem one_le_localizationConstant (P : Disorder) (D : ℕ) {lam τ B : ℝ} (hlam : 0 < lam)
    (hτ : 0 ≤ τ) (hB : ∀ᵐ v ∂P.ν, |v| ≤ B) : 1 ≤ localizationConstant P D lam τ B := by
  have hB0 : 0 ≤ B := by
    obtain ⟨v, hv⟩ := hB.exists
    exact (abs_nonneg v).trans hv
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (P.R * (2 * B)) := by
    have h : P.ν (Set.Icc (-B) B) = 1 := by
      rw [← measure_univ (μ := P.ν)]
      refine measure_congr (ae_eq_univ.2 ?_)
      refine measure_mono_null (fun v hv => ?_) (ae_iff.1 hB)
      exact fun h => hv (abs_le.1 h)
    rw [← h]
    refine (P.le_volume _).trans_eq ?_
    rw [_root_.smul_apply, smul_eq_mul, Real.volume_Icc,
      ← ENNReal.ofReal_mul P.R_pos.le, sub_neg_eq_add, two_mul]
  have h2 : (1 : ℝ) ≤ P.R * (2 * B) := ENNReal.one_le_ofReal.1 h1
  have hR := P.R_pos
  have h3 : localizationConstant P D lam τ B = P.R / lam * (2 * (τ + D)) + P.R * (2 * B) := by
    rw [localizationConstant]
    field_simp
  have h4 : 0 ≤ P.R / lam * (2 * (τ + D)) :=
    mul_nonneg (div_nonneg hR.le hlam.le) (by positivity)
  linarith

variable (P : Disorder)

/-- **Exponential decay of the eigenfunction correlator**: for `x ≠ y`,
`E ∫ g dμ^x ≤ K q^{dist x y}`. -/
theorem lintegral_eigenfunctionBound_le (hlam : 0 < lam) (hs : 0 < s) (hs1 : s < 1)
    (hq : D * momentConstant P s / lam ^ s ≤ 1) {τ B : ℝ}
    (hτ : ∀ x, ‖M.T x x‖ ≤ τ) (hB : ∀ᵐ v ∂P.ν, |v| ≤ B) (x y : V) :
    ∫⁻ ω, ∫⁻ E, eigenfunctionBound M lam s x y ω E ∂spectralMeasure M lam ω x ∂P.measure V
      ≤ ENNReal.ofReal (localizationConstant P D lam τ B
          * (D * momentConstant P s / lam ^ s) ^ M.dist x y) := by
  set c := momentConstant P s / lam ^ s with hc
  set q := D * momentConstant P s / lam ^ s with hqdef
  have hc0 : 0 ≤ c := div_nonneg (momentConstant_pos P hs1).le (Real.rpow_nonneg hlam.le _)
  have hqc : q = D * c := by rw [hqdef, hc, mul_div_assoc]
  have hq0 : 0 ≤ q := hqc ▸ mul_nonneg (Nat.cast_nonneg _) hc0
  set Λ := τ + D + lam * B with hΛ
  set S := Finset.univ.erase x with hS
  have hmg := measurable_eigenfunctionBound M lam s x y
  set h : (V → ℝ) → ℝ → ℝ≥0∞ := fun ω =>
    (Set.Icc (-Λ) Λ).indicator (eigenfunctionBound M lam s x y ω) with hh
  have hhm : Measurable (Function.uncurry h) := by
    have : Function.uncurry h = (Prod.snd ⁻¹' Set.Icc (-Λ) Λ).indicator
        (Function.uncurry (eigenfunctionBound M lam s x y)) := by
      funext q
      by_cases hq : q.2 ∈ Set.Icc (-Λ) Λ
      · rw [Set.indicator_of_mem (show q ∈ Prod.snd ⁻¹' Set.Icc (-Λ) Λ from hq)]
        simp only [hh, Function.uncurry_def, Set.indicator_of_mem hq]
      · rw [Set.indicator_of_notMem (show q ∉ Prod.snd ⁻¹' Set.Icc (-Λ) Λ from hq)]
        simp only [hh, Function.uncurry_def, Set.indicator_of_notMem hq]
    rw [this]
    exact hmg.indicator (measurable_snd measurableSet_Icc)
  -- the spectrum lies in `[-Λ, Λ]` for almost every potential
  have hsupp : ∀ᵐ ω ∂P.measure V, ∫⁻ E, eigenfunctionBound M lam s x y ω E
      ∂spectralMeasure M lam ω x = ∫⁻ E, h ω E ∂spectralMeasure M lam ω x := by
    have hae : ∀ᵐ ω ∂P.measure V, ∀ a, |ω a| ≤ B :=
      ae_all_iff.2 fun a => (measurePreserving_eval (fun _ : V => P.ν) a).quasiMeasurePreserving.ae
        hB
    filter_upwards [hae] with ω hω
    rw [spectralMeasure, lintegral_siteMeasure, lintegral_siteMeasure]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hn := abs_eigenvalues_le M lam hlam.le hτ hω n
    simp only [hh, Set.indicator_of_mem (show (isHermitian_hamiltonian M lam ω).eigenvalues n
      ∈ Set.Icc (-Λ) Λ from abs_le.1 hn)]
  -- at almost every energy the average of `g` decays
  have hbound : ∀ᵐ E : ℝ, ∫⁻ ω, eigenfunctionBound M lam s x y ω E ∂P.measure V
      ≤ ENNReal.ofReal (q ^ M.dist x y) := by
    have hmom : ∀ᵐ E : ℝ, ∀ u, ∫⁻ ω, ‖green M lam ω S E u y‖ₑ ^ s ∂P.measure V
        ≤ ENNReal.ofReal (c * q ^ M.dist u y) :=
      ae_all_iff.2 fun u => ae_lintegral_green_le M P hlam hs hs1 hq S u y
    filter_upwards [ae_ae_det_restrictedMatrix_ne_zero M lam (P.measure V) S, hmom]
      with E hE hmomE
    set N := Finset.univ.filter fun u => u ≠ x ∧ M.T x u ≠ 0 with hN
    have hsum : ∀ᵐ ω ∂P.measure V, eigenfunctionBound M lam s x y ω E
        ≤ ∑ u ∈ N, ‖green M lam ω S E u y‖ₑ ^ s := by
      filter_upwards [hE] with ω hω
      rw [eigenfunctionBound, ite_eq_right hω, Finset.sum_filter]
      refine Finset.sum_le_sum fun u _ => ?_
      have hsymm : ‖green M lam ω S E y u‖ₑ = ‖green M lam ω S E u y‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, green, green,
          norm_restrictedResolvent_comm (isHermitian_hamiltonian M lam ω), conj_ofReal]
      have hTsymm : ‖M.T u x‖ = ‖M.T x u‖ := by
        rw [← M.isHermitian.apply x u, norm_star]
      split_ifs with hu
      · rw [← hsymm]
        refine mul_le_of_le_one_left zero_le (ENNReal.rpow_le_one ?_ hs.le)
        rw [← ofReal_norm, hTsymm]
        exact ENNReal.ofReal_le_one.2 (M.norm_le x u hu.1.symm)
      · rcases not_and_or.1 hu with hux | hT
        · rw [not_not] at hux
          rw [green, restrictedResolvent_eq_zero_right (by rw [hux]; exact Finset.notMem_erase x _)]
          simp [ENNReal.zero_rpow_of_pos hs]
        · rw [not_not] at hT
          have h0 : M.T u x = 0 := norm_eq_zero.1 (by rw [hTsymm, hT, norm_zero])
          simp [h0, ENNReal.zero_rpow_of_pos hs]
    refine (lintegral_mono_ae hsum).trans ?_
    rw [lintegral_finsetSum _ fun u _ => measurable_enorm_green_rpow M S E u y s]
    have hterm : ∀ u ∈ N, ∫⁻ ω, ‖green M lam ω S E u y‖ₑ ^ s ∂P.measure V
        ≤ ENNReal.ofReal (c * q ^ (M.dist x y - 1)) := by
      intro u hu
      have hu' := (Finset.mem_filter.1 hu).2
      have hd : M.dist x y ≤ M.dist u y + 1 := M.dist_le x u y hu'.1.symm hu'.2
      exact (hmomE u).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq0 hq (by omega)) hc0))
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (N.card : ℝ) * (c * q ^ (M.dist x y - 1)) ≤ q * q ^ (M.dist x y - 1) := by
      rw [← mul_assoc, hqc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 (M.card_le x)) hc0) (pow_nonneg (hqc ▸ hq0) _)
    exact h1.trans (mul_pow_le_pow_of_le_add_one hq0 hq (by omega))
  rw [lintegral_congr_ae hsupp]
  refine (lintegral_lintegral_spectralMeasure_le M lam P hlam x hhm fun ω v => by
    simp only [hh, eigenfunctionBound_update]).trans ?_
  have hswap : ∫⁻ ω, (∫⁻ E, h ω E) ∂P.measure V
      ≤ ENNReal.ofReal (q ^ M.dist x y) * ENNReal.ofReal (2 * Λ) := by
    rw [lintegral_lintegral_swap hhm.aemeasurable]
    have hE : ∀ᵐ E : ℝ, ∫⁻ ω, h ω E ∂P.measure V
        ≤ (Set.Icc (-Λ) Λ).indicator (fun _ => ENNReal.ofReal (q ^ M.dist x y)) E := by
      filter_upwards [hbound] with E hE
      by_cases hmem : E ∈ Set.Icc (-Λ) Λ
      · simpa only [hh, Set.indicator_of_mem hmem] using hE
      · simp [hh, Set.indicator_of_notMem hmem]
    refine (lintegral_mono_ae hE).trans_eq ?_
    rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc, sub_neg_eq_add, two_mul]
  refine (mul_le_mul_right hswap _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (pow_nonneg hq0 _), ← ENNReal.ofReal_mul
    (div_nonneg P.R_pos.le hlam.le), localizationConstant, ← hΛ]
  congr 1
  ring

end PhysicsMath.CondensedMatter.AndersonLocalization
