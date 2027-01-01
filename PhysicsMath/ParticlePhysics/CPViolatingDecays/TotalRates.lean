module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The total rates of a particle and its antiparticle are equal

A particle `M` and its antiparticle `M̄` decay through a weak interaction of strength `ε` into
finitely many final states `f`, which scatter into each other through the strong interaction with
the unitary matrix `S`. The unitarity of the full scattering matrix to first order in `ε` and CPT
symmetry give the relation `A = S Ā*` between the amplitudes `A_f` of `M → f` and `Ā_f` of the
decay of `M̄` into the CP image of `f` (Watson). Hence the *total* rates agree although single rates
may differ; the same holds for every group of final states that the scattering does not connect
with the others. For a single channel this says that the strong phase of the amplitude is the phase
shift of elastic scattering.

Unitarity alone, without CPT or T, gives `∑_f |T_fi|² = ∑_f |T_if|²` for `S = 1 + iT`. So
transitions between equally occupied states create no net charge, whatever the violation of CP is
(Weinberg): in equilibrium no excess of matter arises.

## Physical assumptions
Inputs that describe the system: a unitary scattering matrix on the two states `M`, `M̄` (indices
`0`, `1` of `Fin 2`) and the final states, for every strength `ε` of the weak interaction; for
`ε = 0` the states `M`, `M̄` do not scatter; CPT symmetry in the form `𝒮_xy = 𝒮_{θy,θx}`, where `θ`
exchanges `M` and `M̄` and maps a final state `f` to `c f` (the phases of the states are chosen
such that no factor appears). The unstable `M` is treated as a state of the scattering matrix to
first order, as is usual. The normalization of the states is such that the rate of `M → f` is
`|A_f|²`, with the phase space absorbed. The statement about equilibrium neglects the factors of
quantum statistics.

## Main definitions
- `IsWeakScattering`, `decayAmplitudeOf`, `conjDecayAmplitudeOf`
- `netChargeRate`

## Main results
- `IsWeakScattering.amplitude_eq`: `A = S Ā*`
- `IsWeakScattering.sum_norm_sq_amplitude_eq`: equal total rates
- `sum_norm_sq_eq_of_relation`, `sum_norm_sq_eq_of_closed`, `norm_eq_of_elastic`,
  `sub_eq_neg_sub_of_two`
- `exists_strong_phase`: Watson's theorem for one channel
- `sum_norm_sq_col_eq_row`, `netChargeRate_eq_zero`

## Not covered
Higher orders in the weak interaction, and infinitely many final states. That all amplitudes which
satisfy the relation occur is shown in `CPViolatingDecays/Realization.lean`.

## References
- K. M. Watson, *Some general relations between the photoproduction and scattering of π mesons*,
  Phys. Rev. **95**, 228 (1954)
- S. Weinberg, *Cosmological production of baryons*, Phys. Rev. Lett. **42**, 850 (1979)
-/

@[expose] public section

open Matrix Complex
open scoped ComplexConjugate

namespace PhysicsMath.ParticlePhysics.CPViolatingDecays

variable {F : Type*} [Fintype F] [DecidableEq F]

/-! ### The relation between the amplitudes -/

/-- The CPT image of a state: `M` and `M̄` are exchanged, a final state `f` becomes `c f`. -/
def cptState (c : Equiv.Perm F) : Fin 2 ⊕ F → Fin 2 ⊕ F := Sum.map (Equiv.swap 0 1) c

/-- A family `𝒮 ε` of scattering matrices with a weak interaction of strength `ε`: unitary for all
`ε`, equal to the strong interaction `S` of the final states for `ε = 0`, with the derivative `V`
at `ε = 0`, and invariant under CPT. -/
structure IsWeakScattering (c : Equiv.Perm F) (S : Matrix F F ℂ)
    (𝒮 : ℝ → Matrix (Fin 2 ⊕ F) (Fin 2 ⊕ F) ℂ)
    (V : Matrix (Fin 2 ⊕ F) (Fin 2 ⊕ F) ℂ) : Prop where
  /-- Probability is conserved. -/
  unitary : ∀ ε, 𝒮 ε ∈ unitaryGroup (Fin 2 ⊕ F) ℂ
  /-- Without the weak interaction `M` and `M̄` are stable. -/
  strong : 𝒮 0 = fromBlocks 1 0 0 S
  /-- The first order in the weak interaction. -/
  deriv : ∀ x y, HasDerivAt (fun ε => 𝒮 ε x y) (V x y) 0
  /-- CPT symmetry. -/
  cpt : ∀ ε x y, 𝒮 ε x y = 𝒮 ε (cptState c y) (cptState c x)

/-- The amplitude `A_f` of the decay `M → f`, with `𝒮 = 1 + iT`. -/
noncomputable def decayAmplitudeOf (V : Matrix (Fin 2 ⊕ F) (Fin 2 ⊕ F) ℂ) (f : F) : ℂ :=
  -I * V (.inr f) (.inl 0)

/-- The amplitude `Ā_f` of the decay of `M̄` into the CP image `c f` of `f`. -/
noncomputable def conjDecayAmplitudeOf (c : Equiv.Perm F)
    (V : Matrix (Fin 2 ⊕ F) (Fin 2 ⊕ F) ℂ) (f : F) : ℂ :=
  -I * V (.inr (c f)) (.inl 1)

variable {c : Equiv.Perm F} {S : Matrix F F ℂ} {𝒮 : ℝ → Matrix (Fin 2 ⊕ F) (Fin 2 ⊕ F) ℂ}
  {V : Matrix (Fin 2 ⊕ F) (Fin 2 ⊕ F) ℂ}

/-- The strong scattering matrix is unitary. -/
theorem IsWeakScattering.unitary_strong (h : IsWeakScattering c S 𝒮 V) :
    S ∈ unitaryGroup F ℂ := by
  have h0 := mem_unitaryGroup_iff.1 (h.unitary 0)
  rw [h.strong, star_eq_conjTranspose, fromBlocks_conjTranspose, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at h0
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  simpa using h0.2.2.2

/-- **CPT and unitarity to first order**: `A = S Ā*`. -/
theorem IsWeakScattering.amplitude_eq (h : IsWeakScattering c S 𝒮 V) :
    decayAmplitudeOf V = S *ᵥ star (conjDecayAmplitudeOf c V) := by
  -- the derivative of `𝒮† 𝒮 = 1`, between `M` and a final state `g`
  have key : ∀ g, ∑ f, conj (V (.inr f) (.inl 0)) * S f g + V (.inl 0) (.inr g) = 0 := by
    intro g
    have hd : HasDerivAt (fun ε => ∑ x, star (𝒮 ε x (.inl 0)) * 𝒮 ε x (.inr g))
        (∑ x, (star (V x (.inl 0)) * 𝒮 0 x (.inr g)
          + star (𝒮 0 x (.inl 0)) * V x (.inr g))) 0 :=
      HasDerivAt.fun_sum fun x _ => (h.deriv x (.inl 0)).star.mul (h.deriv x (.inr g))
    have hc : (fun ε => ∑ x, star (𝒮 ε x (.inl 0)) * 𝒮 ε x (.inr g)) = fun _ => 0 := by
      funext ε
      have := congrFun (congrFun (mem_unitaryGroup_iff'.1 (h.unitary ε)) (.inl 0)) (.inr g)
      simpa [Matrix.mul_apply, star_apply] using this
    rw [hc] at hd
    have h0 := hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    rw [h.strong, Fintype.sum_sum_type] at h0
    simpa [fromBlocks, Matrix.one_apply, Finset.sum_add_distrib, add_comm] using h0
  have hcpt : ∀ g, V (.inl 0) (.inr g) = V (.inr (c g)) (.inl 1) := by
    intro g
    have h1 := h.deriv (.inl 0) (.inr g)
    have e : (fun ε => 𝒮 ε (.inl 0) (.inr g)) = fun ε => 𝒮 ε (.inr (c g)) (.inl 1) := by
      funext ε
      rw [h.cpt ε]
      simp [cptState]
    rw [e] at h1
    exact h1.unique (h.deriv _ _)
  -- hence `Ā = Sᵀ A*`, and `S` is unitary
  have hbar : conjDecayAmplitudeOf c V = Sᵀ *ᵥ star (decayAmplitudeOf V) := by
    funext g
    have e : V (.inr (c g)) (.inl 1) = -∑ f, conj (V (.inr f) (.inl 0)) * S f g := by
      rw [← hcpt]
      exact eq_neg_of_add_eq_zero_right (key g)
    simp only [conjDecayAmplitudeOf, decayAmplitudeOf, mulVec, dotProduct, transpose_apply,
      Pi.star_apply, e, mul_neg, neg_mul, neg_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp only [star_def, map_neg, map_mul, conj_I, neg_mul, neg_neg]
    ring
  have hS := mem_unitaryGroup_iff.1 h.unitary_strong
  have hstar : star (conjDecayAmplitudeOf c V) = Sᴴ *ᵥ decayAmplitudeOf V := by
    rw [hbar, star_mulVec, star_star, ← mulVec_transpose]
    congr 1
  rw [hstar, mulVec_mulVec, ← star_eq_conjTranspose, hS, one_mulVec]

/-! ### Consequences of `A = S Ā*` -/

/-- A unitary matrix keeps the sum of the squared moduli. -/
private theorem sum_norm_sq_mulVec {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ}
    (hU : U ∈ unitaryGroup n ℂ) (v : n → ℂ) :
    ∑ i, ‖(U *ᵥ v) i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  have hnorm : ∀ w : n → ℂ, ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := fun w => by
    rw [ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.sq_norm, normSq_eq_conj_mul_self, Pi.star_apply, starRingEnd_apply]
  have hU' : Uᴴ * U = 1 := mem_unitaryGroup_iff'.1 hU
  apply ofReal_injective
  rw [hnorm, hnorm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU', one_mulVec]

variable {A Abar : F → ℂ}

/-- **The total rates are equal**: `∑_f |A_f|² = ∑_f |Ā_f|²`, so `M` and `M̄` have the same
lifetime. -/
theorem sum_norm_sq_eq_of_relation (hS : S ∈ unitaryGroup F ℂ) (h : A = S *ᵥ star Abar) :
    ∑ f, ‖A f‖ ^ 2 = ∑ f, ‖Abar f‖ ^ 2 := by
  rw [h, sum_norm_sq_mulVec hS]
  simp only [Pi.star_apply, norm_star]

/-- **Already the rates into a group `G` of final states agree**, if the scattering does not lead
from `G` to other states. -/
theorem sum_norm_sq_eq_of_closed (hS : S ∈ unitaryGroup F ℂ) (h : A = S *ᵥ star Abar)
    (G : Finset F) (hG : ∀ f ∈ G, ∀ g ∉ G, S f g = 0) :
    ∑ f ∈ G, ‖A f‖ ^ 2 = ∑ f ∈ G, ‖Abar f‖ ^ 2 := by
  have hsum : ∀ f ∈ G, ∀ u : F → ℂ, (∀ g, S f g = 0 → u g = 0) →
      ∑ g : G, u g = ∑ g, u g := fun f hf u hu => by
    rw [Finset.sum_coe_sort G u]
    exact Finset.sum_subset (Finset.subset_univ _) fun g _ hg => hu g (hG f hf g hg)
  set U : Matrix G G ℂ := S.submatrix (↑) (↑) with hUdef
  have hU : U ∈ unitaryGroup G ℂ := by
    rw [mem_unitaryGroup_iff]
    ext f f'
    have hf := congrFun (congrFun (mem_unitaryGroup_iff.1 hS) f) f'
    rw [Matrix.mul_apply] at hf ⊢
    simp only [hUdef, star_apply, submatrix_apply] at hf ⊢
    rw [hsum f f.2 (fun g => S f g * star (S f' g)) (fun g hg => by rw [hg, zero_mul]), hf]
    simp only [Matrix.one_apply, Subtype.coe_inj]
  have hA : ∀ f : G, A f = (U *ᵥ fun g : G => star (Abar g)) f := fun f => by
    rw [h]
    exact (hsum f f.2 (fun g => S f g * star (Abar g)) (fun g hg => by rw [hg, zero_mul])).symm
  rw [← Finset.sum_coe_sort G fun f => ‖A f‖ ^ 2, ← Finset.sum_coe_sort G fun f => ‖Abar f‖ ^ 2]
  simp only [hA]
  rw [sum_norm_sq_mulVec hU]
  simp only [norm_star]

/-- **No asymmetry in a channel that only scatters elastically.** -/
theorem norm_eq_of_elastic (hS : S ∈ unitaryGroup F ℂ) (h : A = S *ᵥ star Abar) {f : F}
    (hf : ∀ g, g ≠ f → S f g = 0) : ‖A f‖ = ‖Abar f‖ := by
  have h' := sum_norm_sq_eq_of_closed hS h {f} fun f' hf' g hg => by
    rw [Finset.mem_singleton] at hf' hg
    rw [hf']
    exact hf g hg
  simp only [Finset.sum_singleton] at h'
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

/-- **Two channels**: what one rate has more for `M`, the other has more for `M̄`. -/
theorem sub_eq_neg_sub_of_two {S : Matrix (Fin 2) (Fin 2) ℂ} {A Abar : Fin 2 → ℂ}
    (hS : S ∈ unitaryGroup (Fin 2) ℂ) (h : A = S *ᵥ star Abar) :
    ‖A 0‖ ^ 2 - ‖Abar 0‖ ^ 2 = -(‖A 1‖ ^ 2 - ‖Abar 1‖ ^ 2) := by
  have h' := sum_norm_sq_eq_of_relation hS h
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h'
  linarith

/-- **`M` and `M̄` have the same total rate** into final states. -/
theorem IsWeakScattering.sum_norm_sq_amplitude_eq (h : IsWeakScattering c S 𝒮 V) :
    ∑ f, ‖decayAmplitudeOf V f‖ ^ 2 = ∑ f, ‖conjDecayAmplitudeOf c V f‖ ^ 2 :=
  sum_norm_sq_eq_of_relation h.unitary_strong h.amplitude_eq

omit [DecidableEq F] in
/-- **Watson's theorem for one channel**: if the channel `f` scatters only elastically, with the
phase shift `δ`, then `A_f = e^{iδ} a` and `Ā_f = e^{iδ} a*`. -/
theorem exists_strong_phase (h : A = S *ᵥ star Abar) {f : F} {δ : ℝ}
    (hf : ∀ g, g ≠ f → S f g = 0) (hδ : S f f = exp (2 * δ * I)) :
    ∃ a : ℂ, A f = exp (δ * I) * a ∧ Abar f = exp (δ * I) * conj a := by
  have hA : A f = exp (2 * δ * I) * conj (Abar f) := by
    rw [h, mulVec, dotProduct, Finset.sum_eq_single f
      (fun g _ hg => by rw [hf g hg, zero_mul]) (fun hf => absurd (Finset.mem_univ f) hf), hδ,
      Pi.star_apply, starRingEnd_apply]
  have h1 : exp (δ * I) * exp (-(δ * I)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h2 : exp (2 * δ * I) = exp (δ * I) * exp (δ * I) := by rw [← exp_add]; ring_nf
  have hconj : conj (exp (δ * I)) = exp (-(δ * I)) := by
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have hconj' : conj (exp (-(δ * I))) = exp (δ * I) := by rw [← hconj, conj_conj]
  refine ⟨exp (-(δ * I)) * A f, by rw [← mul_assoc, h1, one_mul], ?_⟩
  rw [map_mul, hconj', hA, map_mul, h2, map_mul, hconj, conj_conj]
  linear_combination (-(Abar f) * (exp (δ * I) * exp (-(δ * I)) + 1)) * h1

/-! ### Unitarity alone -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U : Matrix ι ι ℂ}

/-- **The total probability of the transitions from `i` and into `i` agree**:
`∑_f |T_fi|² = ∑_f |T_if|²` for `S = 1 + iT`. No symmetry is used. -/
theorem sum_norm_sq_col_eq_row (hU : U ∈ unitaryGroup ι ℂ) (i : ι) :
    ∑ f, ‖(-I • (U - 1)) f i‖ ^ 2 = ∑ f, ‖(-I • (U - 1)) i f‖ ^ 2 := by
  have hrow : ∑ f, ‖U i f‖ ^ 2 = 1 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff.1 hU) i) i
    rw [Matrix.mul_apply, one_apply_eq] at h
    apply ofReal_injective
    rw [ofReal_sum, ofReal_one, ← h]
    exact Finset.sum_congr rfl fun f _ => by
      rw [star_apply, Complex.sq_norm, ← mul_conj, starRingEnd_apply]
  have hcol : ∑ f, ‖U f i‖ ^ 2 = 1 := by
    have h := congrFun (congrFun (mem_unitaryGroup_iff'.1 hU) i) i
    rw [Matrix.mul_apply, one_apply_eq] at h
    apply ofReal_injective
    rw [ofReal_sum, ofReal_one, ← h]
    exact Finset.sum_congr rfl fun f _ => by
      rw [star_apply, Complex.sq_norm, normSq_eq_conj_mul_self, starRingEnd_apply]
  have hT : ∀ x y, ‖(-I • (U - 1)) x y‖ ^ 2
      = ‖U x y‖ ^ 2 + if x = y then ‖U x x - 1‖ ^ 2 - ‖U x x‖ ^ 2 else 0 := fun x y => by
    rw [Matrix.smul_apply, norm_smul, norm_neg, norm_I, one_mul, Matrix.sub_apply]
    split_ifs with hxy
    · subst hxy
      rw [one_apply_eq]
      ring
    · rw [one_apply_ne hxy, sub_zero, add_zero]
  simp only [hT, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, hrow, hcol]

/-- The rate `∑_{i,f} n_i |T_fi|² (q_f - q_i)` at which transitions from states occupied with
`n` change the charge `q`. -/
noncomputable def netChargeRate (T : Matrix ι ι ℂ) (n q : ι → ℝ) : ℝ :=
  ∑ i, ∑ f, n i * ‖T f i‖ ^ 2 * (q f - q i)

/-- **No net charge from equally occupied states** (Weinberg): if states that are connected by a
transition have the same occupation, as in equilibrium, the charge does not change, whatever the
violation of CP is. -/
theorem netChargeRate_eq_zero (hU : U ∈ unitaryGroup ι ℂ) {n : ι → ℝ} (q : ι → ℝ)
    (hn : ∀ i f, (-I • (U - 1)) f i ≠ 0 → n i = n f) :
    netChargeRate (-I • (U - 1)) n q = 0 := by
  set T := -I • (U - 1) with hT
  have h1 : ∀ i f, n i * ‖T f i‖ ^ 2 * (q f - q i)
      = n f * q f * ‖T f i‖ ^ 2 - n i * q i * ‖T f i‖ ^ 2 := fun i f => by
    rcases eq_or_ne (T f i) 0 with h | h
    · simp [h]
    · rw [hn i f h]
      ring
  simp only [netChargeRate, h1, Finset.sum_sub_distrib]
  rw [sub_eq_zero, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← sum_norm_sq_col_eq_row hU f]

end PhysicsMath.ParticlePhysics.CPViolatingDecays
