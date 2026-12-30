module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.LinearAlgebra.Basis.Prod
public import PhysicsMath.ParticlePhysics.DiracEquation.Hydrogen.BoundStates

/-!
# The multiplicities of the energies of the Dirac atom

The energy `E(n, J)` has at least `4J` linearly independent square integrable eigenfunctions for
`J < n`, `2J` with each sign of `κ`, and `2J` for `J = n`. Altogether there are at least `2n²` for
each principal quantum number `n`, the number of states of Schrödinger's atom with two spin states.

## Physical assumptions
Those of `BoundStates.lean`.

## Main results
- `exists_linearIndependent_states`: the multiplicity of one `J`
- `exists_linearIndependent_shell`: `2n²` independent states for each `n`

## What is not covered
That the multiplicities are exact: this needs that the spinor harmonics are complete.

## References
- W. Gordon, *Die Energieniveaus des Wasserstoffatoms nach der Diracschen Quantentheorie des
  Elektrons*, Z. Phys. 48, 11 (1928)
- C. G. Darwin, *The wave equations of the electron*, Proc. R. Soc. Lond. A 118, 654 (1928)
-/

@[expose] public section

open MeasureTheory Set Complex Matrix Filter Module
open scoped Topology

namespace PhysicsMath.ParticlePhysics.DiracEquation

open Mathematics
open PhysicsMath.Electromagnetism.Electrostatics (Space)

variable {M ζ E : ℝ}

/-! ### Linear independence -/

/-- `spinorWave g f a b` as a linear function of the pair of polynomials. -/
private noncomputable def waveₗ (g f : ℝ → ℝ) (A B : SpinorPoly →ₗ[ℂ] SpinorPoly) :
    SpinorPoly →ₗ[ℂ] (Space → SpinorIndex → ℂ) where
  toFun p := spinorWave g f (A p) (B p)
  map_add' p q := by
    funext y c
    rcases c with c | c
    · simp [spinorWave, spinorEval]
    · simp [spinorWave, spinorEval, mul_add]
      ring
  map_smul' a p := by
    funext y c
    rcases c with c | c <;> simp [spinorWave, spinorEval, MvPolynomial.smul_eq_C_mul] <;> ring

private noncomputable def minusStateₗ (M ζ : ℝ) (n J : ℕ) :
    SpinorPoly →ₗ[ℂ] (Space → SpinorIndex → ℂ) :=
  waveₗ (fun r => radialG M ζ (-J) (n - J) r / r ^ (J - 1 + 1))
    (fun r => radialF M ζ (-J) (n - J) r / r ^ (J - 1 + 2)) LinearMap.id sigmaMulPoly

private noncomputable def plusStateₗ (M ζ : ℝ) (n J : ℕ) :
    SpinorPoly →ₗ[ℂ] (Space → SpinorIndex → ℂ) :=
  waveₗ (fun r => radialG M ζ J (n - J) r / r ^ (J - 1 + 2))
    (fun r => radialF M ζ J (n - J) r / r ^ (J - 1 + 1)) sigmaMulPoly LinearMap.id

/-- The two components of opposite parity vanish separately. -/
private theorem lower_eq_zero {l : ℕ} {p q : SpinorPoly}
    (hχ : ∀ a, (sigmaMulPoly p a).IsHomogeneous (l + 1)) (hq : ∀ a, (q a).IsHomogeneous l)
    {g f g' f' : ℝ → ℝ}
    (h : spinorWave g f p (sigmaMulPoly p) + spinorWave g' f' (sigmaMulPoly q) q = 0)
    (y : Space) :
    (f (radius y) : ℂ) • spinorEval (sigmaMulPoly p) y = 0 ∧
      (f' (radius y) : ℂ) • spinorEval q y = 0 := by
  have h1 : ∀ z : Space, (f (radius z) : ℂ) • spinorEval (sigmaMulPoly p) z
      + (f' (radius z) : ℂ) • spinorEval q z = 0 := by
    intro z
    funext c
    have h2 := congrFun (congrFun h z) (Sum.inr c)
    simp only [Pi.add_apply, spinorWave, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply] at h2
    have h3 : -I * ((f (radius z) : ℂ) * spinorEval (sigmaMulPoly p) z c
        + (f' (radius z) : ℂ) * spinorEval q z c) = 0 := by
      linear_combination h2
    exact (mul_eq_zero.1 h3).resolve_left (neg_ne_zero.2 I_ne_zero)
  have h2 := h1 ((-1 : ℝ) • y)
  rw [radius_smul, abs_neg, abs_one, one_mul, spinorEval_smul_point hχ,
    spinorEval_smul_point hq, ofReal_neg, ofReal_one, pow_succ] at h2
  have h3 : (-1 : ℂ) ^ l • (-((f (radius y) : ℂ) • spinorEval (sigmaMulPoly p) y)
      + (f' (radius y) : ℂ) • spinorEval q y) = 0 := by
    rw [← h2]
    module
  rw [smul_eq_zero, or_iff_right (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)),
    neg_add_eq_zero] at h3
  have h4 := h1 y
  rw [← h3, ← two_smul ℂ, smul_eq_zero, or_iff_right two_ne_zero] at h4
  exact ⟨h4, h3 ▸ h4⟩

/-- The states of `κ = -J` and `κ = +J` together: a vanishing sum has vanishing angular parts. -/
private theorem eq_zero_of_states_add {n J : ℕ} (hM : 0 < M) (hζ : 0 < ζ) (hζ1 : ζ < 1)
    (hJ : 1 ≤ J) {p q : SpinorPoly} (hp : IsSpinorHarmonic (J - 1) p)
    (hq : IsSpinorHarmonic (J - 1) q)
    (h : minusStateₗ M ζ n J p + plusStateₗ M ζ n J q = 0) : p = 0 ∧ (J < n → q = 0) := by
  have hpar := lower_eq_zero hp.isHomogeneous_sigmaMulPoly hq.isHomogeneous h
  have hsphere : ∀ {r : ℝ}, 0 < r → ∀ y : Space, radius y = r → y ≠ 0 := by
    intro r hr y hy h0
    rw [h0, radius_zero] at hy
    exact hr.ne hy
  constructor
  · obtain ⟨r, hr, hF⟩ := exists_radial_ne_zero (N := n - J) hM hζ (lt_abs_of_one_le hζ1 hJ).2
      (Or.inl (neg_lt_zero.2 (by exact_mod_cast hJ)))
    refine eq_zero_of_spinorEval_sphere hp.isHomogeneous hr fun y hy => ?_
    have h1 := (hpar y).1
    rw [hy, smul_eq_zero, ofReal_eq_zero, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hr.ne'),
      or_iff_right hF, spinorEval_sigmaMulPoly] at h1
    have h2 := sigmaDot_mulVec_sigmaDot y (spinorEval p y)
    rw [h1, mulVec_zero, eq_comm, smul_eq_zero, ofReal_eq_zero, ← radius_sq, hy] at h2
    exact h2.resolve_left (pow_ne_zero 2 hr.ne')
  · intro hJn
    obtain ⟨r, hr, hF⟩ := exists_radial_ne_zero (N := n - J) hM hζ (lt_abs_of_one_le hζ1 hJ).1
      (Or.inr (Nat.sub_ne_zero_of_lt hJn))
    refine eq_zero_of_spinorEval_sphere hq.isHomogeneous hr fun y hy => ?_
    have h1 := (hpar y).2
    rwa [hy, smul_eq_zero, ofReal_eq_zero, div_eq_zero_iff, or_iff_left (pow_ne_zero _ hr.ne'),
      or_iff_right hF] at h1

/-- `2J` independent spinor harmonics of degree `J - 1`. -/
private theorem exists_linearIndependent_spinorHarmonics {J : ℕ} (hJ : 1 ≤ J) :
    ∃ b : Fin (2 * J) → spinorHarmonics (J - 1), LinearIndependent ℂ b := by
  have h := two_mul_add_one_le_finrank_spinorHarmonics (J - 1)
  rw [Nat.sub_add_cancel hJ] at h
  exact ⟨_, (finBasis ℂ (spinorHarmonics (J - 1))).linearIndependent.comp _
    (Fin.castLE_injective h)⟩

private theorem radialG_radialF_zero {κ : ℝ} {N : ℕ} (hζ : 0 ≤ ζ) (h : ζ < |κ|) :
    radialG M ζ κ N 0 = 0 ∧ radialF M ζ κ N 0 = 0 := by
  simp [radialG, radialF, Real.zero_rpow (diracExponent_pos hζ h).ne']

/-- **The multiplicity of `E(n, J)`**: there are `2J` linearly independent states with `κ = -J`
and, for `J < n`, `2J` further ones with `κ = +J`. They vanish at the origin, where the equation
is not asked for. -/
theorem exists_linearIndependent_states (hM : 0 < M) (hζ : 0 < ζ) (hζ1 : ζ < 1) {n J : ℕ}
    (hJ : 1 ≤ J) (hJn : J ≤ n) :
    ∃ u : Fin (2 * J) ⊕ Fin (if J < n then 2 * J else 0) → Space → SpinorIndex → ℂ,
      LinearIndependent ℂ u ∧
        ∀ i, u i ∈ diracAtomEigenspace M ζ (diracAtomEnergy M ζ n J) ∧ u i 0 = 0 := by
  obtain ⟨b, hb⟩ := exists_linearIndependent_spinorHarmonics hJ
  have hle : (if J < n then 2 * J else 0) ≤ 2 * J := by
    split_ifs <;> omega
  obtain ⟨b', hb'⟩ : ∃ b' : Fin (if J < n then 2 * J else 0) → spinorHarmonics (J - 1),
      b' = b ∘ Fin.castLE hle :=
    ⟨_, rfl⟩
  have hb'' : LinearIndependent ℂ b' := hb' ▸ hb.comp _ (Fin.castLE_injective hle)
  set f : spinorHarmonics (J - 1) × spinorHarmonics (J - 1) →ₗ[ℂ] (Space → SpinorIndex → ℂ) :=
    (minusStateₗ M ζ n J ∘ₗ (spinorHarmonics (J - 1)).subtype).coprod
      (plusStateₗ M ζ n J ∘ₗ (spinorHarmonics (J - 1)).subtype) with hf
  set x := Sum.elim (LinearMap.inl ℂ _ (spinorHarmonics (J - 1)) ∘ b)
    (LinearMap.inr ℂ (spinorHarmonics (J - 1)) _ ∘ b') with hx
  have hxi : LinearIndependent ℂ x := linearIndependent_inl_union_inr' hb hb''
  refine ⟨f ∘ x, ?_, fun i => ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    have h0 : f (∑ i, c i • x i) = 0 := by
      simpa only [map_sum, map_smul, Function.comp_apply] using hc
    have h := eq_zero_of_states_add (n := n) hM hζ hζ1 hJ
      (mem_spinorHarmonics.1 (∑ i, c i • x i).1.2) (mem_spinorHarmonics.1 (∑ i, c i • x i).2.2)
      h0
    refine Fintype.linearIndependent_iff.1 hxi c (Prod.ext (Subtype.ext h.1) ?_)
    rcases hJn.lt_or_eq with hlt | heq
    · exact Subtype.ext (h.2 hlt)
    have : IsEmpty (Fin (if J < n then 2 * J else 0)) := by
      rw [ite_eq_right heq.not_lt]
      infer_instance
    simp [Prod.snd_sum, Fintype.sum_sum_type, hx]
  · have hzero : ∀ p q : SpinorPoly, minusState M ζ n J p 0 = 0 ∧ plusState M ζ n J q 0 = 0 := by
      intro p q
      have h1 := radialG_radialF_zero (M := M) (N := n - J) hζ.le (lt_abs_of_one_le hζ1 hJ).1
      have h2 := radialG_radialF_zero (M := M) (N := n - J) hζ.le (lt_abs_of_one_le hζ1 hJ).2
      constructor <;> funext c <;> rcases c with c | c <;>
        simp [minusState, plusState, minusWave, plusWave, spinorWave, radius_zero, h1, h2]
    rcases i with i | i
    · have h : f (x (Sum.inl i)) = minusState M ζ n J (b i).1 := by
        rw [hx, Sum.elim_inl, Function.comp_apply, hf, LinearMap.coprod_apply]
        simp only [LinearMap.inl_apply, map_zero, add_zero]
        rfl
      rw [Function.comp_apply, h]
      exact ⟨isDiracAtomEigenfunction_minusState hM hζ hζ1 hJ hJn (mem_spinorHarmonics.1 (b i).2),
        (hzero _ 0).1⟩
    · have h : f (x (Sum.inr i)) = plusState M ζ n J (b' i).1 := by
        rw [hx, Sum.elim_inr, Function.comp_apply, hf, LinearMap.coprod_apply]
        simp only [LinearMap.inr_apply, map_zero, zero_add]
        rfl
      rw [Function.comp_apply, h]
      exact ⟨isDiracAtomEigenfunction_plusState hM hζ hζ1 hJ hJn (mem_spinorHarmonics.1 (b' i).2),
        (hzero 0 _).2⟩

/-! ### All states of one shell -/

/-- Eigenfunctions of different energies whose sum vanishes away from the nucleus vanish there. -/
private theorem eq_zero_of_sum_eigenfunctions {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (e : ι → ℝ) (he : InjOn e s) (v : ι → Space → SpinorIndex → ℂ)
    (hv : ∀ i ∈ s, v i ∈ diracAtomEigenspace M ζ (e i))
    (h : ∀ y, y ≠ 0 → ∑ i ∈ s, v i y = 0) : ∀ i ∈ s, ∀ y, y ≠ 0 → v i y = 0 := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | insert a s ha ih =>
    have hsum : ∀ y : Space, y ≠ 0 → ∑ i ∈ s, ((e i - e a : ℝ) : ℂ) • v i y = 0 := by
      intro y hy
      have hd : ∀ i ∈ insert a s, DifferentiableAt ℝ (v i) y := fun i hi =>
        (hv i hi).differentiable y hy
      have hz : (fun z => ∑ i ∈ insert a s, v i z) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [isOpen_ne.mem_nhds hy] with z hz using h z hz
      have hH : ∑ i ∈ insert a s, diracCoulombHamiltonian M ζ (v i) y = 0 := by
        have hdv : ∀ j : Fin 3, ∑ i ∈ insert a s, partialDeriv j (v i) y = 0 := fun j => by
          rw [← partialDeriv_sum hd, partialDeriv_congr_of_eventuallyEq hz, partialDeriv_const]
        simp only [diracCoulombHamiltonian, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        simp only [← mulVec_sum, ← Finset.smul_sum, hdv, h y hy, smul_zero, mulVec_zero,
          Finset.sum_const_zero, add_zero, sub_zero]
      rw [Finset.sum_congr rfl fun i hi => (hv i hi).equation y hy, Finset.sum_insert ha] at hH
      have h0 := h y hy
      rw [Finset.sum_insert ha] at h0
      have h1 : ∑ i ∈ s, ((e i - e a : ℝ) : ℂ) • v i y
          = ((e a : ℂ) • v a y + ∑ i ∈ s, (e i : ℂ) • v i y)
            - (e a : ℂ) • (v a y + ∑ i ∈ s, v i y) := by
        simp only [ofReal_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
        module
      rw [h1, hH, h0, smul_zero, sub_zero]
    have hw := ih (he.mono (by simp)) (fun i => ((e i - e a : ℝ) : ℂ) • v i)
      (fun i hi => Submodule.smul_mem _ _ (hv i (Finset.mem_insert_of_mem hi))) hsum
    have hs : ∀ i ∈ s, ∀ y : Space, y ≠ 0 → v i y = 0 := fun i hi y hy => by
      have h1 : ((e i - e a : ℝ) : ℂ) • v i y = 0 := by
        simpa only [Pi.smul_apply] using hw i hi y hy
      refine (smul_eq_zero.1 h1).resolve_left ?_
      intro h0
      have heq : e i = e a := sub_eq_zero.1 (Complex.ofReal_eq_zero.1 h0)
      exact ha (he (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) heq ▸ hi)
    intro i hi y hy
    rcases Finset.mem_insert.1 hi with rfl | hi'
    · have h0 := h y hy
      rwa [Finset.sum_insert ha, Finset.sum_eq_zero fun j hj => hs j hj y hy, add_zero] at h0
    · exact hs i hi' y hy

private theorem sum_multiplicity (n : ℕ) :
    ∑ J : Fin n, (2 * (J.1 + 1) + if J.1 + 1 < n then 2 * (J.1 + 1) else 0) = 2 * n ^ 2 := by
  have h : ∀ m : ℕ, ∑ J ∈ Finset.range m, 4 * (J + 1) = 2 * m * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  cases n with
  | zero => simp
  | succ m =>
    rw [Fin.sum_univ_eq_sum_range
      (fun J => 2 * (J + 1) + if J + 1 < m + 1 then 2 * (J + 1) else 0),
      Finset.sum_range_succ, ite_eq_right (lt_irrefl _),
      Finset.sum_congr rfl (g := fun J => 4 * (J + 1)), h]
    · ring
    intro J hJ
    rw [ite_eq_left (Nat.succ_lt_succ (Finset.mem_range.1 hJ))]
    ring

/-- **The shell of the principal quantum number `n` has at least `2n²` states**, the number of
states of Schrödinger's atom with two spin states: there are `2n²` linearly independent square
integrable eigenfunctions, each of them of one of the energies `E(n, J)` with `1 ≤ J ≤ n`. -/
theorem exists_linearIndependent_shell (hM : 0 < M) (hζ : 0 < ζ) (hζ1 : ζ < 1) (n : ℕ) :
    ∃ u : Fin (2 * n ^ 2) → Space → SpinorIndex → ℂ, LinearIndependent ℂ u ∧
      ∀ i, ∃ J, 1 ≤ J ∧ J ≤ n ∧
        IsDiracAtomEigenfunction M ζ (diracAtomEnergy M ζ n J) (u i) := by
  have hJ : ∀ J : Fin n, 1 ≤ J.1 + 1 ∧ J.1 + 1 ≤ n := fun J => ⟨Nat.le_add_left _ _, J.2⟩
  choose u hu hmem using fun J : Fin n =>
    exists_linearIndependent_states hM hζ hζ1 (hJ J).1 (hJ J).2
  set w : (Σ J : Fin n, Fin (2 * (J.1 + 1)) ⊕ Fin (if J.1 + 1 < n then 2 * (J.1 + 1) else 0))
      → Space → SpinorIndex → ℂ := fun x => u x.1 x.2 with hw
  have hwi : LinearIndependent ℂ w := by
    refine Fintype.linearIndependent_iff.2 fun c hc => ?_
    set v : Fin n → Space → SpinorIndex → ℂ := fun J => ∑ i, c ⟨J, i⟩ • u J i with hv
    have hsum : ∑ J, v J = 0 := by
      rw [← hc, Fintype.sum_sigma]
    have hinj : InjOn (fun J : Fin n => diracAtomEnergy M ζ n (J.1 + 1))
        (Finset.univ : Finset (Fin n)) := by
      have hmono : StrictMono fun J : Fin n => diracAtomEnergy M ζ n (J.1 + 1) := fun J K h =>
        diracAtomEnergy_lt_of_lt_J hM hζ hζ1 (hJ J).1 (Nat.succ_lt_succ h) (hJ K).2
      exact hmono.injective.injOn
    have hv0 : ∀ J, v J = 0 := by
      intro J
      funext y
      rcases eq_or_ne y 0 with rfl | hy
      · simp [hv, (hmem J _).2]
      refine eq_zero_of_sum_eigenfunctions Finset.univ _ hinj v
        (fun K _ => Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hmem K i).1)
        (fun z _ => ?_) J (Finset.mem_univ _) y hy
      rw [← Finset.sum_apply, hsum, Pi.zero_apply]
    rintro ⟨J, i⟩
    exact Fintype.linearIndependent_iff.1 (hu J) (fun i => c ⟨J, i⟩) (hv0 J) i
  have hcard : Fintype.card (Σ J : Fin n,
      Fin (2 * (J.1 + 1)) ⊕ Fin (if J.1 + 1 < n then 2 * (J.1 + 1) else 0)) = 2 * n ^ 2 := by
    simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin]
    exact sum_multiplicity n
  set e := (Fintype.equivFinOfCardEq hcard).symm with he
  exact ⟨w ∘ e, hwi.comp _ e.injective, fun i =>
    ⟨(e i).1.1 + 1, (hJ _).1, (hJ _).2, (hmem (e i).1 (e i).2).1⟩⟩

end PhysicsMath.ParticlePhysics.DiracEquation
