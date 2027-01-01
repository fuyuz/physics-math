module

public import PhysicsMath.CondensedMatter.AndersonLocalization.CubicLattice
public import PhysicsMath.QuantumMechanics.ManyBody.LiebRobinson
public import PhysicsMath.QuantumMechanics.ManyBodyLocalization.DisorderedChain.Chain

/-!
# Localization of a disordered spin chain: signals stay exponentially small for ever

The chain of `Chain.lean`, `H = -½ ∑ (σˣσˣ + σʸσʸ) + λ ∑ ω_j n_j`, with independent random fields
(`Disorder`) at strong disorder. Let `A` be an operator of the site `j` and `B` an operator of the
sites `≥ y > j`. With `q = 2 C / λ^s < 1` (`momentConstant`)

`E sup_t ‖[τ_t A, B]‖ ≤ 16 K / (1 - q)² ‖A‖ ‖B‖ q^{y - j}`,

with a constant `K` that does not depend on the length of the chain, on `j` or on `y`: the
**zero-velocity bound** of Hamza, Sims and Stolz. In contrast to the bound of Lieb and Robinson,
the time does not appear: on average, a distant signal stays exponentially small for ever. The
proof reduces it to the dynamical localization of one particle (`lintegral_iSup_amplitude_le`),
because the chain is a system of free fermions.

## Physical assumptions
As in `Chain.lean`.

## Not covered
**Interacting fermions**: this chain is integrable, and the method uses this. That a chain with
`σᶻσᶻ` couplings is localized is a much deeper question (see `LocalSpins/Basic.lean`). Weak
disorder, where this method says nothing; rare regions and the transition to a thermal phase; two
dimensions; the entanglement of eigenstates.

## Main results
- `norm_commutator_chain_le`: the bound for every configuration of the fields, in terms of the
  one-particle amplitudes
- `lintegral_iSup_commutator_le`: **the zero-velocity bound**
- `lintegral_iSup_commutator_uniform_le`: for `ω_j` uniform on `[-1, 1]` and `λ ≥ 144`
- `measurable_iSup_commutator`: the bounded function is measurable

## References
- E. Hamza, R. Sims, G. Stolz, *Dynamical localization in disordered quantum spin systems*,
  Commun. Math. Phys. **315**, 215 (2012)
-/

@[expose] public section

open Matrix Finset MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate ENNReal

namespace PhysicsMath.QuantumMechanics.ManyBodyLocalization

open ManyBody ManyBody.Examples Mathematics CondensedMatter.AndersonLocalization

variable {N : ℕ}

/-- The sites from `y` on. -/
def sitesFrom (N y : ℕ) : Finset (Site N) := univ.filter fun i => y ≤ i.1

/-- The size `‖[X, B]‖` of the commutator. -/
private noncomputable def comm (B X : Op (Spins N)) : ℝ := ‖X * B - B * X‖

private theorem comm_nonneg (B X : Op (Spins N)) : 0 ≤ comm B X := norm_nonneg _

private theorem comm_mul_le (B X Y : Op (Spins N)) :
    comm B (X * Y) ≤ comm B X * ‖Y‖ + ‖X‖ * comm B Y := by
  have h : X * Y * B - B * (X * Y) = (X * B - B * X) * Y + X * (Y * B - B * Y) := by
    noncomm_ring
  rw [comm, h]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

/-- The commutator with a product of factors of norm at most one is at most the sum of the
commutators. -/
private theorem comm_mul_le_add (B : Op (Spins N)) {X Y : Op (Spins N)} (hX : ‖X‖ ≤ 1)
    (hY : ‖Y‖ ≤ 1) : comm B (X * Y) ≤ comm B X + comm B Y :=
  (comm_mul_le B X Y).trans (add_le_add (mul_le_of_le_one_right (comm_nonneg _ _) hY)
    (mul_le_of_le_one_left (comm_nonneg _ _) hX))

private theorem comm_add_le (B X Y : Op (Spins N)) : comm B (X + Y) ≤ comm B X + comm B Y := by
  have h : (X + Y) * B - B * (X + Y) = (X * B - B * X) + (Y * B - B * Y) := by
    noncomm_ring
  rw [comm, h]
  exact norm_add_le _ _

private theorem comm_smul (B X : Op (Spins N)) (c : ℂ) : comm B (c • X) = ‖c‖ * comm B X := by
  rw [comm, smul_mul_assoc, mul_smul_comm, ← smul_sub, norm_smul, comm]

private theorem comm_one (B : Op (Spins N)) : comm B 1 = 0 := by
  rw [comm, one_mul, mul_one, sub_self, norm_zero]

private theorem comm_star (B X : Op (Spins N)) : comm B (star X) = comm (star B) X := by
  have h : X * star B - star B * X = -star (star X * B - B * star X) := by
    rw [star_sub, star_mul, star_mul, star_star, neg_sub]
  rw [comm, comm, h, norm_neg, norm_star]

/-- `‖c_j‖ ≤ 1`. -/
theorem norm_fermion_le (j : Site N) : ‖fermion j‖ ≤ 1 := by
  have h : ‖(fermion j)ᴴ * fermion j‖ ≤ 1 :=
    IsStarProjection.norm_le (e := (fermion j)ᴴ * fermion j)
      (he := ⟨isAnticommuting_fermion.density_mul_self j, isHermitian_conjTranspose_mul_self _⟩)
  rw [← star_eq_conjTranspose, CStarRing.norm_star_mul_self] at h
  nlinarith [norm_nonneg (fermion j)]

/-- `c_k` is a product of operators of the sites `≤ k`, so it commutes with the operators of the
sites `≥ y > k`. -/
theorem commute_fermion {y : ℕ} {B : Op (Spins N)} (hB : IsSupportedOn (sitesFrom N y) B)
    {k : Site N} (hk : k.1 < y) : Commute (fermion k) B := by
  have hdisj : ∀ X : Finset (Site N), (∀ i ∈ X, i.1 ≤ k.1) → Disjoint X (sitesFrom N y) :=
    fun X hX => disjoint_left.2 fun i hi h => by
      have h1 := hX i hi
      have h2 := (mem_filter.1 h).2
      omega
  rw [fermion_eq_jwString_mul, jwString, smul_mul_assoc]
  refine Commute.smul_left (Commute.mul_left ?_ ?_) _
  · refine (isSupportedOn_zString _).commute hB (hdisj _ fun i hi => ?_)
    exact (mem_filter.1 hi).2.le
  · refine (isSupportedOn_onSite k _).commute hB (hdisj _ fun i hi => ?_)
    rw [mem_singleton.1 hi]

section Bound

variable (lam : ℝ) (ω : Site N → ℝ) (t : ℝ) (y : ℕ)

/-- The amplitude to find a particle that starts at `l` at a site `≥ y`: `∑_{k ≥ y} |a_{lk}(t)|`. -/
private noncomputable def reach (l : Site N) : ℝ :=
  ∑ k ∈ sitesFrom N y, ‖amplitude (chainHopping N) lam 1 ω t l k‖

private theorem reach_nonneg (l : Site N) : 0 ≤ reach lam ω t y l :=
  sum_nonneg fun _ _ => norm_nonneg _

private theorem comm_fermion_le {B : Op (Spins N)} (hB : IsSupportedOn (sitesFrom N y) B)
    (l : Site N) :
    comm B (heisenberg (chainHamiltonian N lam ω) t (fermion l))
      ≤ 2 * ‖B‖ * reach lam ω t y l := by
  have h : heisenberg (chainHamiltonian N lam ω) t (fermion l) * B
        - B * heisenberg (chainHamiltonian N lam ω) t (fermion l)
      = ∑ k ∈ sitesFrom N y, amplitude (chainHopping N) lam 1 ω t l k
          • (fermion k * B - B * fermion k) := by
    rw [heisenberg_fermion, sum_mul, mul_sum, ← sum_sub_distrib]
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    symm
    refine sum_subset (subset_univ _) fun k _ hk => ?_
    have hk' : k.1 < y := by
      by_contra h
      exact hk (mem_filter.2 ⟨mem_univ _, not_lt.1 h⟩)
    rw [(commute_fermion hB hk').eq, sub_self, smul_zero]
  rw [comm, h, reach, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_commutator_le _ _).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right zero_le_two (norm_fermion_le k)) (norm_nonneg _)

/-- `‖[τ_t n_l, B]‖ ≤ 4 ‖B‖ ∑_{k ≥ y} |a_{lk}(t)|`, and so `‖[τ_t σᶻ_l, B]‖ ≤ 8 ‖B‖ ∑ …`. -/
private theorem comm_sigmaZ_le {B : Op (Spins N)} (hB : IsSupportedOn (sitesFrom N y) B)
    (l : Site N) :
    comm B (heisenberg (chainHamiltonian N lam ω) t (sigmaZ l))
      ≤ 8 * ‖B‖ * reach lam ω t y l := by
  set τ := heisenberg (chainHamiltonian N lam ω) t with hτ
  have hz : sigmaZ l = (2 : ℂ) • ((fermion l)ᴴ * fermion l) - 1 := by
    rw [conjTranspose_fermion_mul_fermion, onSite_up_eq, smul_smul,
      mul_inv_cancel₀ (two_ne_zero' ℂ), one_smul, add_sub_cancel_left]
  have hn : comm B (τ ((fermion l)ᴴ * fermion l)) ≤ 4 * ‖B‖ * reach lam ω t y l := by
    rw [map_mul, ← star_eq_conjTranspose, map_star]
    refine (comm_mul_le_add B (by rw [norm_star, norm_heisenberg]; exact norm_fermion_le l)
      (by rw [norm_heisenberg]; exact norm_fermion_le l)).trans ?_
    have h1 := comm_fermion_le lam ω t y hB l
    have h2 := comm_fermion_le lam ω t y hB.star l
    rw [norm_star] at h2
    rw [comm_star]
    linarith
  rw [hz, map_sub, map_smul, map_one, sub_eq_add_neg]
  refine (comm_add_le _ _ _).trans ?_
  have h1 : comm B (-1 : Op (Spins N)) = 0 := by
    rw [← neg_one_smul ℂ, comm_smul, comm_one, mul_zero]
  rw [comm_smul, h1, add_zero, RCLike.norm_ofNat]
  linarith

private theorem comm_zString_le {B : Op (Spins N)} (hB : IsSupportedOn (sitesFrom N y) B)
    (s : Finset (Site N)) :
    comm B (heisenberg (chainHamiltonian N lam ω) t (zString s))
      ≤ 8 * ‖B‖ * ∑ l ∈ s, reach lam ω t y l := by
  induction s using Finset.induction_on with
  | empty =>
    have h : zString (∅ : Finset (Site N)) = 1 := by
      simp only [zString, zValue, prod_empty, Complex.ofReal_one, diagonal_one]
    rw [h, map_one, comm_one, sum_empty, mul_zero]
  | insert l s hl ih =>
    rw [zString_insert hl, map_mul, sum_insert hl, mul_add]
    refine (comm_mul_le_add B (by rw [norm_heisenberg]; exact norm_sigmaZ_le l)
      (by rw [norm_heisenberg]; exact norm_zString_le s)).trans ?_
    exact add_le_add (comm_sigmaZ_le lam ω t y hB l) ih

private theorem comm_spinLower_le {B : Op (Spins N)} (hB : IsSupportedOn (sitesFrom N y) B)
    (j : Site N) :
    comm B (heisenberg (chainHamiltonian N lam ω) t (spinLower j))
      ≤ ‖B‖ * (8 * ∑ l ∈ leftSites N j.1, reach lam ω t y l + 2 * reach lam ω t y j) := by
  set τ := heisenberg (chainHamiltonian N lam ω) t with hτ
  have hs : ‖jwString j‖ ≤ 1 := by
    rw [jwString, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact norm_zString_le _
  have hstring : comm B (τ (jwString j)) ≤ 8 * ‖B‖ * ∑ l ∈ leftSites N j.1, reach lam ω t y l := by
    rw [jwString, map_smul, comm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact comm_zString_le lam ω t y hB _
  rw [spinLower_eq_jwString_mul, map_mul]
  refine (comm_mul_le_add B (by rw [norm_heisenberg]; exact hs)
    (by rw [norm_heisenberg]; exact norm_fermion_le j)).trans ?_
  have h := comm_fermion_le lam ω t y hB j
  rw [← hτ] at h
  linarith

/-- A matrix element of an operator of one site is at most its norm. -/
private theorem norm_entry_le_norm_onSite (j : Site N) (m : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin 2) : ‖m a b‖ ≤ ‖onSite (Q := Spins N) j m‖ := by
  set M := onSite (Q := Spins N) j m with hM
  set σ : Config (Spins N) := Function.update (fun _ => 0) j a with hσ
  set τ : Config (Spins N) := Function.update (fun _ => 0) j b with hτ
  have h : M σ τ = m a b := by
    rw [hM, onSite_apply, ite_eq_left fun y hy => by
      rw [hσ, hτ, Function.update_of_ne hy, Function.update_of_ne hy]]
    rw [hσ, hτ, Function.update_self, Function.update_self]
  have h1 := (toEuclideanCLM (𝕜 := ℂ) M).le_opNorm (EuclideanSpace.single τ 1)
  rw [PiLp.norm_single, norm_one, mul_one, l2_opNorm_toEuclideanCLM] at h1
  refine le_trans ?_ h1
  have h2 : (toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single τ 1)) σ = m a b := by
    change (M *ᵥ Pi.single τ 1) σ = _
    rw [mulVec_single_one, col_apply, h]
  rw [← h2]
  exact PiLp.norm_apply_le _ _

/-- An operator of the single site `j` is `onSite j m`. -/
private theorem exists_onSite_of_isSupportedOn {j : Site N} {A : Op (Spins N)}
    (hA : IsSupportedOn {j} A) :
    ∃ m : Matrix (Fin 2) (Fin 2) ℂ, A = onSite (Q := Spins N) j m := by
  obtain ⟨a, rfl⟩ := hA
  let : Unique {y // y ∈ ({j} : Finset (Site N))} :=
    ⟨⟨⟨j, mem_singleton_self j⟩⟩, fun y => Subtype.ext (mem_singleton.1 y.2)⟩
  let e : Inside (Spins N) {j} ≃ Fin 2 :=
    Equiv.piUnique fun _ : {y // y ∈ ({j} : Finset (Site N))} => Fin 2
  refine ⟨a.submatrix e.symm e.symm, ?_⟩
  change onSites {j} a = onSites {j} ((a.submatrix e.symm e.symm).submatrix e e)
  rw [submatrix_submatrix, e.symm_comp_self, submatrix_id_id]

/-- **The bound for one configuration of the fields**: for an operator `A` of the site `j` and `B`
of the sites `≥ y`,
`‖[τ_t A, B]‖ ≤ 16 ‖A‖ ‖B‖ ∑_{l ≤ j} ∑_{k ≥ y} |a_{lk}(t)|`. -/
theorem norm_commutator_chain_le {j : Site N} {A B : Op (Spins N)} (hA : IsSupportedOn {j} A)
    (hB : IsSupportedOn (sitesFrom N y) B) :
    ‖heisenberg (chainHamiltonian N lam ω) t A * B
        - B * heisenberg (chainHamiltonian N lam ω) t A‖
      ≤ 16 * ‖A‖ * ‖B‖ * ∑ l ∈ insert j (leftSites N j.1), ∑ k ∈ sitesFrom N y,
          ‖amplitude (chainHopping N) lam 1 ω t l k‖ := by
  have hj : j ∉ leftSites N j.1 := fun h => (mem_filter.1 h).2.false
  change comm B (heisenberg (chainHamiltonian N lam ω) t A)
    ≤ 16 * ‖A‖ * ‖B‖ * ∑ l ∈ insert j (leftSites N j.1), reach lam ω t y l
  set τ := heisenberg (chainHamiltonian N lam ω) t with hτ
  obtain ⟨m, rfl⟩ := exists_onSite_of_isSupportedOn hA
  have hm : onSite (Q := Spins N) j m
      = ((m 0 0 + m 1 1) / 2) • 1 + ((m 0 0 - m 1 1) / 2) • sigmaZ j
        + m 1 0 • spinLower j + m 0 1 • star (spinLower j) := by
    have e : m = ((m 0 0 + m 1 1) / 2) • 1 + ((m 0 0 - m 1 1) / 2) • !![1, 0; 0, -1]
        + m 1 0 • !![0, 0; 1, 0] + m 0 1 • !![0, 1; 0, 0] := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp <;> ring
    conv_lhs => rw [e]
    simp only [map_add, map_smul, map_one, star_spinLower]
    rfl
  set A := onSite (Q := Spins N) j m with hAdef
  have hentry : ∀ a b, ‖m a b‖ ≤ ‖A‖ := norm_entry_le_norm_onSite j m
  have hhalf : ‖(m 0 0 - m 1 1) / 2‖ ≤ ‖A‖ := by
    rw [norm_div, RCLike.norm_ofNat]
    have h := norm_sub_le (m 0 0) (m 1 1)
    have h1 := hentry 0 0
    have h2 := hentry 1 1
    linarith
  have hZ := comm_sigmaZ_le lam ω t y hB j
  have hL := comm_spinLower_le lam ω t y hB j
  have hR : comm B (τ (star (spinLower j)))
      ≤ ‖B‖ * (8 * ∑ l ∈ leftSites N j.1, reach lam ω t y l + 2 * reach lam ω t y j) := by
    rw [map_star, comm_star]
    refine (comm_spinLower_le lam ω t y hB.star j).trans_eq ?_
    rw [norm_star]
  rw [← hτ] at hZ hL
  have hS : 0 ≤ ∑ l ∈ leftSites N j.1, reach lam ω t y l :=
    sum_nonneg fun _ _ => reach_nonneg _ _ _ _ _
  have hj0 := reach_nonneg lam ω t y j
  rw [sum_insert hj]
  conv_lhs => rw [hm, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, map_one]
  refine (comm_add_le _ _ _).trans ?_
  refine (add_le_add_left (comm_add_le _ _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (comm_add_le _ _ _) _) _).trans ?_
  rw [comm_smul, comm_smul, comm_smul, comm_smul, comm_one, mul_zero, zero_add]
  have e1 := mul_le_mul hhalf hZ (comm_nonneg _ _) (norm_nonneg _)
  have e2 := mul_le_mul (hentry 1 0) hL (comm_nonneg _ _) (norm_nonneg _)
  have e3 := mul_le_mul (hentry 0 1) hR (comm_nonneg _ _) (norm_nonneg _)
  have hAB : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h4 := mul_nonneg hAB hj0
  linarith

end Bound

/-- A geometric series over sites: `∑_{x ∈ s} q^{f x} ≤ 1/(1 - q)` for an injective `f`. -/
private theorem sum_pow_le_of_injOn {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {s : Finset (Site N)}
    (f : Site N → ℕ) (hf : Set.InjOn f s) : ∑ x ∈ s, q ^ f x ≤ (1 - q)⁻¹ := by
  rw [← sum_image (f := fun n => q ^ n) hf, ← tsum_geometric_of_lt_one hq0 hq1]
  exact (summable_geometric_of_lt_one hq0 hq1).sum_le_tsum _ fun n _ => pow_nonneg hq0 n

variable (P : Disorder) {lam s B₀ : ℝ}

/-- **The zero-velocity bound**: for an operator `A` of the site `j` and an operator `B` of the
sites `≥ y > j`, at strong disorder,
`E sup_t ‖[τ_t A, B]‖ ≤ 16 K / (1 - q)² ‖A‖ ‖B‖ q^{y - j}`, with `K` independent of `N`, `j`
and `y`. -/
theorem lintegral_iSup_commutator_le (hlam : 0 < lam) (hs : 0 < s) (hs1 : s < 1)
    (hq : 2 * momentConstant P s / lam ^ s < 1) (hB₀ : ∀ᵐ v ∂P.ν, |v| ≤ B₀) {j : Site N}
    {y : ℕ} (hy : j.1 < y) {A B : Op (Spins N)} (hA : IsSupportedOn {j} A)
    (hB : IsSupportedOn (sitesFrom N y) B) :
    ∫⁻ ω, ⨆ t, ‖heisenberg (chainHamiltonian N lam ω) t A * B
        - B * heisenberg (chainHamiltonian N lam ω) t A‖ₑ ∂P.measure (Site N)
      ≤ ENNReal.ofReal (16 * localizationConstant P 2 lam 0 B₀
          / (1 - 2 * momentConstant P s / lam ^ s) ^ 2 * ‖A‖ * ‖B‖
          * (2 * momentConstant P s / lam ^ s) ^ (y - j.1)) := by
  set q := 2 * momentConstant P s / lam ^ s with hqdef
  set K := localizationConstant P 2 lam 0 B₀ with hKdef
  have hq0 : 0 ≤ q := div_nonneg (mul_nonneg zero_le_two (momentConstant_pos P hs1).le)
    (Real.rpow_nonneg hlam.le _)
  have hK0 : 0 ≤ K := zero_le_one.trans (one_le_localizationConstant P _ hlam le_rfl hB₀)
  set T := insert j (leftSites N j.1) with hT
  have hTle : ∀ l ∈ T, l.1 ≤ j.1 := fun l hl => by
    rcases mem_insert.1 hl with rfl | h
    · exact le_rfl
    · exact (mem_filter.1 h).2.le
  set Y := sitesFrom N y with hY
  have hYle : ∀ k ∈ Y, y ≤ k.1 := fun k hk => (mem_filter.1 hk).2
  set a : Site N → Site N → (Site N → ℝ) → ℝ≥0∞ := fun l k ω =>
    ⨆ t, ‖amplitude (chainHopping N) lam 1 ω t l k‖ₑ with ha
  have ham : ∀ l k, Measurable (a l k) := fun l k =>
    measurable_iSup_enorm_amplitude (chainHopping N) lam 1 l k
  set C := 16 * ‖A‖ * ‖B‖ with hC
  have hC0 : 0 ≤ C := mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _)
  have hpt : ∀ ω, (⨆ t, ‖heisenberg (chainHamiltonian N lam ω) t A * B
        - B * heisenberg (chainHamiltonian N lam ω) t A‖ₑ)
      ≤ ENNReal.ofReal C * ∑ l ∈ T, ∑ k ∈ Y, a l k ω := by
    intro ω
    refine iSup_le fun t => ?_
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal
      (norm_commutator_chain_le lam ω t y hA hB)).trans ?_
    rw [← hC, ENNReal.ofReal_mul hC0, ENNReal.ofReal_sum_of_nonneg
      fun _ _ => sum_nonneg fun _ _ => norm_nonneg _]
    refine mul_le_mul_right (sum_le_sum fun l _ => ?_) _
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
    refine sum_le_sum fun k _ => ?_
    rw [ofReal_norm]
    exact le_iSup (fun t => ‖amplitude (chainHopping N) lam 1 ω t l k‖ₑ) t
  have hamp : ∀ l ∈ T, ∀ k ∈ Y, ∫⁻ ω, a l k ω ∂P.measure (Site N)
      ≤ ENNReal.ofReal (K * q ^ (k.1 - l.1)) := by
    intro l hl k hk
    have h1 := lintegral_iSup_amplitude_le (chainHopping N) lam 1 P hlam hs hs1
      (by exact_mod_cast hq.le) (τ := 0) (B := B₀) (fun x => by
        change ‖(if Nat.dist x.1 x.1 = 1 then (-1 : ℂ) else 0)‖ ≤ 0
        simp [Nat.dist_self]) hB₀ l k
    have hmin : min ((chainHopping N).dist l k) ((chainHopping N).dist k l) = k.1 - l.1 := by
      change min (Nat.dist l.1 k.1) (Nat.dist k.1 l.1) = _
      have h2 := hTle l hl
      have h3 := hYle k hk
      rw [Nat.dist_comm k.1, min_self, Nat.dist_eq_sub_of_le (by omega)]
    rw [hmin] at h1
    exact_mod_cast h1
  have hsum : ∑ l ∈ T, ∑ k ∈ Y, q ^ (k.1 - l.1) ≤ q ^ (y - j.1) / (1 - q) ^ 2 := by
    have h : ∀ l ∈ T, ∀ k ∈ Y, q ^ (k.1 - l.1) = q ^ (y - j.1) * (q ^ (j.1 - l.1)
        * q ^ (k.1 - y)) := fun l hl k hk => by
      have h2 := hTle l hl
      have h3 := hYle k hk
      rw [← pow_add, ← pow_add]
      congr 1
      omega
    rw [sum_congr rfl fun l hl => sum_congr rfl fun k hk => h l hl k hk]
    simp only [← mul_sum]
    rw [← sum_mul, div_eq_mul_inv, sq, mul_inv]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (sum_nonneg fun _ _ => pow_nonneg hq0 _)
      (inv_nonneg.2 (sub_nonneg.2 hq.le))) (pow_nonneg hq0 _)
    · refine sum_pow_le_of_injOn hq0 hq _ fun l hl l' hl' h => Subtype.ext ?_
      have h1 := hTle l hl
      have h2 := hTle l' hl'
      omega
    · refine sum_pow_le_of_injOn hq0 hq _ fun k hk k' hk' h => Subtype.ext ?_
      have h1 := hYle k hk
      have h2 := hYle k' hk'
      omega
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum _ fun l _ => measurable_fun_sum _ fun k _ => ham l k]
  simp only [lintegral_finsetSum _ fun k _ => ham _ k]
  refine (mul_le_mul_right (sum_le_sum fun l hl => sum_le_sum fun k hk => hamp l hl k hk)
    _).trans ?_
  have hnn : ∀ l k : Site N, 0 ≤ K * q ^ (k.1 - l.1) := fun _ _ =>
    mul_nonneg hK0 (pow_nonneg hq0 _)
  simp only [← ENNReal.ofReal_sum_of_nonneg fun k _ => hnn _ k]
  rw [← ENNReal.ofReal_sum_of_nonneg fun l _ => sum_nonneg fun k _ => hnn l k,
    ← ENNReal.ofReal_mul hC0]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hK0) hC0).trans_eq ?_
  rw [hC]
  ring

/-- The largest size of the commutator over all times is a measurable function of the fields. -/
theorem measurable_iSup_commutator (lam : ℝ) (A B : Op (Spins N)) :
    Measurable fun ω => ⨆ t, ‖heisenberg (chainHamiltonian N lam ω) t A * B
        - B * heisenberg (chainHamiltonian N lam ω) t A‖ₑ := by
  refine (lowerSemicontinuous_iSup fun t => Continuous.lowerSemicontinuous ?_).measurable
  have hH : Continuous fun ω => (chainHamiltonian N lam ω : Op (Spins N)) := by
    change Continuous fun ω => dGamma fermion (hamiltonian (chainHopping N) lam ω)
    unfold dGamma
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      ((continuous_hamiltonian (chainHopping N) lam).matrix_elem i k).smul continuous_const
  have hU : ∀ s : ℝ, Continuous fun ω => (propagator (chainHamiltonian N lam ω) s : Op (Spins N)) :=
    fun s => by
      let : NormedAlgebra ℚ (Op (Spins N)) := .restrictScalars ℚ ℂ (Op (Spins N))
      simp only [coe_propagator]
      exact NormedSpace.exp_continuous.comp ((hH.const_smul Complex.I).const_smul s)
  have h : Continuous fun ω => heisenberg (chainHamiltonian N lam ω) t A := by
    simp only [heisenberg_apply, star_propagator]
    exact ((hU t).mul continuous_const).mul (hU (-t))
  exact ((h.mul continuous_const).sub (continuous_const.mul h)).eNorm

/-- **Localization for uniformly distributed fields**: with `ω_j` uniform on `[-1, 1]` and
`λ ≥ 144`, `E sup_t ‖[τ_t A, B]‖ ≤ 128 ‖A‖ ‖B‖ 2^{-(y - j)}` for a chain of any length. -/
theorem lintegral_iSup_commutator_uniform_le (hlam : 144 ≤ lam) {j : Site N} {y : ℕ}
    (hy : j.1 < y) {A B : Op (Spins N)} (hA : IsSupportedOn {j} A)
    (hB : IsSupportedOn (sitesFrom N y) B) :
    ∫⁻ ω, ⨆ t, ‖heisenberg (chainHamiltonian N lam ω) t A * B
        - B * heisenberg (chainHamiltonian N lam ω) t A‖ₑ ∂uniformDisorder.measure (Site N)
      ≤ ENNReal.ofReal (128 * ‖A‖ * ‖B‖ * (1 / 2) ^ (y - j.1)) := by
  have hlam0 : 0 < lam := lt_of_lt_of_le (by norm_num) hlam
  have hsqrt : (12 : ℝ) ≤ lam ^ (2⁻¹ : ℝ) := by
    rw [← one_div, ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (le_trans (by norm_num) hlam)
  have hq : 2 * momentConstant uniformDisorder 2⁻¹ / lam ^ (2⁻¹ : ℝ) ≤ 1 / 2 := by
    rw [momentConstant_uniformDisorder, div_le_iff₀ (Real.rpow_pos_of_pos hlam0 _)]
    linarith
  have hq0 : 0 ≤ 2 * momentConstant uniformDisorder 2⁻¹ / lam ^ (2⁻¹ : ℝ) := by
    rw [momentConstant_uniformDisorder]
    exact div_nonneg (by norm_num) (Real.rpow_nonneg hlam0.le _)
  refine (lintegral_iSup_commutator_le uniformDisorder hlam0 (by norm_num) (by norm_num)
    (hq.trans_lt (by norm_num)) abs_le_one_uniformDisorder hy hA hB).trans
    (ENNReal.ofReal_le_ofReal ?_)
  set q := 2 * momentConstant uniformDisorder 2⁻¹ / lam ^ (2⁻¹ : ℝ) with hqdef
  have hK : localizationConstant uniformDisorder 2 lam 0 1 = (2 + lam) / lam := by
    have hR : uniformDisorder.R = 2⁻¹ := rfl
    rw [localizationConstant, hR]
    push_cast
    field_simp
    ring
  have hK2 : localizationConstant uniformDisorder 2 lam 0 1 ≤ 2 := by
    rw [hK, div_le_iff₀ hlam0]
    linarith
  have hK0 : 0 ≤ localizationConstant uniformDisorder 2 lam 0 1 := by
    rw [hK]
    positivity
  have h1 : 16 * localizationConstant uniformDisorder 2 lam 0 1 / (1 - q) ^ 2 ≤ 128 := by
    have h2 : 1 / 2 ≤ 1 - q := by linarith
    have h3 : 1 / 4 ≤ (1 - q) ^ 2 := by
      refine le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h2 2)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h3)]
    linarith
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    (norm_nonneg _)) (pow_le_pow_left₀ hq0 hq _) (pow_nonneg hq0 _)
    (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) (norm_nonneg _))

end PhysicsMath.QuantumMechanics.ManyBodyLocalization
