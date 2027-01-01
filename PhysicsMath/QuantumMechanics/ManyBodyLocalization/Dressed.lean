module

public import PhysicsMath.Mathematics.AnticommutingInvolutions
public import PhysicsMath.QuantumMechanics.ManyBody.LocalApproximation
public import PhysicsMath.QuantumMechanics.ManyBodyLocalization.LocalSpins.LightCone

/-!
# Conserved spins that are only quasi-local

The model of conserved local spins (`LocalSpins`), seen through a unitary `U` that keeps operators
almost local: `H = U H₀ U*`. The conserved quantities are the dressed spins `U σᶻ_i U*`; they
are sums of products of Pauli matrices on many sites, with small weight far from `i`. This is the
form in which local conserved quantities are expected in a localized phase.

## Physical assumptions
No new postulate. The form `H = U H₀ U*`, with the decay of the couplings of `H₀` and the
locality of `U`, describes the system (inputs).

## Not covered
**That a given interacting Hamiltonian with disorder has this form** (Imbrie's work gives such
`U` for one class of chains, under an assumption on the level statistics); rare regions and the
transition to a thermal phase; two dimensions; the entanglement for the dressed model.

## Main definitions
- `IsQuasiLocalUnitary U K ζ`: `U* A U` and `U A U*` are almost supported near the support of `A`
- `dressedHamiltonian U J`: `U H₀ U*`

## Main results
- `heisenberg_dressed_zString`: the dressed spins are constant in time
- `norm_commutator_dressed_le`: **the light cone is still logarithmic**
- `isQuasiLocalUnitary_noncommProd`: one layer of unitaries with disjoint supports of bounded
  size is quasi-local
- `pairUnitary_conj_sigmaZ`: such a unitary can turn `σᶻ_i` into `σˣ_i σˣ_j`

## References
- D. A. Huse, R. Nandkishore, V. Oganesyan, *Phenomenology of fully many-body-localized systems*,
  Phys. Rev. B **90**, 174202 (2014)
- M. Serbyn, Z. Papić, D. A. Abanin, *Local Conservation Laws and the Structure of the Many-Body
  Localized States*, Phys. Rev. Lett. **111**, 127201 (2013)
- J. Z. Imbrie, *On Many-Body Localization for Quantum Spin Chains*, J. Stat. Phys. **163**, 998
  (2016)
-/

@[expose] public section

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace PhysicsMath.QuantumMechanics.ManyBodyLocalization

open ManyBody ManyBody.Examples Mathematics

variable {N : ℕ}

/-- `U` keeps operators almost local: for an operator `A` of the sites `X` and every `r ≥ 0`, both
`U* A U` and `U A U*` are within `K ‖A‖ e^{-r/ζ}` of an operator of the sites within distance `r`
of `X`. -/
def IsQuasiLocalUnitary (U : unitary (Op (Spins N))) (K ζ : ℝ) : Prop :=
  ∀ (X : Finset (Site N)) (A : Op (Spins N)), IsSupportedOn X A → ∀ r : ℝ, 0 ≤ r →
    (∃ A', IsSupportedOn (neighbourhood X r) A' ∧
      ‖star (U : Op (Spins N)) * A * (U : Op (Spins N)) - A'‖ ≤ K * ‖A‖ * Real.exp (-r / ζ)) ∧
    (∃ A', IsSupportedOn (neighbourhood X r) A' ∧
      ‖(U : Op (Spins N)) * A * star (U : Op (Spins N)) - A'‖ ≤ K * ‖A‖ * Real.exp (-r / ζ))

/-- The Hamiltonian `U H₀ U*`, with `H₀` the Hamiltonian of the conserved local spins. -/
noncomputable def dressedHamiltonian (U : unitary (Op (Spins N))) (J : Finset (Site N) → ℝ) :
    selfAdjoint (Op (Spins N)) :=
  ⟨(U : Op (Spins N)) * (localSpins J).hamiltonian * star (U : Op (Spins N)),
    (localSpins J).hamiltonian.2.conjugate _⟩

/-- The evolution of the dressed model: `τ_t A = U τ⁰_t(U* A U) U*`. -/
theorem heisenberg_dressed (U : unitary (Op (Spins N))) (J : Finset (Site N) → ℝ) (t : ℝ)
    (A : Op (Spins N)) :
    heisenberg (dressedHamiltonian U J) t A
      = (U : Op (Spins N))
        * heisenberg (localSpins J).hamiltonian t
          (star (U : Op (Spins N)) * A * (U : Op (Spins N)))
        * star (U : Op (Spins N)) := by
  have hP : (propagator (dressedHamiltonian U J) t : Op (Spins N))
      = (U : Op (Spins N)) * (propagator (localSpins J).hamiltonian t : Op (Spins N))
        * star (U : Op (Spins N)) := by
    have h := Matrix.exp_units_conj (Unitary.toUnits U)
      (t • (Complex.I • ((localSpins J).hamiltonian : Op (Spins N))))
    have hv : ((Unitary.toUnits U : (Op (Spins N))ˣ) : Op (Spins N)) = (U : Op (Spins N)) := rfl
    have hi : (((Unitary.toUnits U)⁻¹ : (Op (Spins N))ˣ) : Op (Spins N))
        = star (U : Op (Spins N)) := rfl
    rw [hv, hi] at h
    rw [coe_propagator, coe_propagator, ← h]
    congr 1
    simp only [dressedHamiltonian, mul_smul_comm, smul_mul_assoc]
  simp only [heisenberg_apply, hP, star_mul, star_star, mul_assoc]

/-- **The dressed spins are conserved**: `τ_t (U σᶻ_S U*) = U σᶻ_S U*`, for one spin or a
product of several. -/
theorem heisenberg_dressed_zString (U : unitary (Op (Spins N))) (J : Finset (Site N) → ℝ)
    (S : Finset (Site N)) (t : ℝ) :
    heisenberg (dressedHamiltonian U J) t
        ((U : Op (Spins N)) * zString S * star (U : Op (Spins N)))
      = (U : Op (Spins N)) * zString S * star (U : Op (Spins N)) := by
  have h : star (U : Op (Spins N)) * ((U : Op (Spins N)) * zString S * star (U : Op (Spins N)))
      * (U : Op (Spins N)) = zString S := by
    simp only [mul_assoc, Unitary.coe_star_mul_self, mul_one]
    rw [← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  rw [heisenberg_dressed, h, heisenberg_zString]

/-- The number of sites within distance `ρ` of `X` on the chain. -/
private theorem card_neighbourhood_le (X : Finset (Site N)) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ((neighbourhood X ρ).card : ℝ) ≤ X.card * (2 * ρ + 1) := by
  classical
  set n := ⌊ρ⌋₊ with hn
  have hsub : (neighbourhood X ρ).image Subtype.val
      ⊆ X.biUnion fun x => Finset.Icc (x.1 - n) (x.1 + n) := by
    intro a ha
    obtain ⟨y, hy, rfl⟩ := mem_image.1 ha
    obtain ⟨x, hx, hxy⟩ := (mem_filter.1 hy).2
    refine mem_biUnion.2 ⟨x, hx, mem_Icc.2 ?_⟩
    rw [Subtype.dist_eq, Nat.dist_eq, abs_le] at hxy
    have h1 : x.1 ≤ y.1 + n := by
      have h : (x.1 : ℝ) - y.1 ≤ ρ := hxy.2
      have h' : ((x.1 - y.1 : ℕ) : ℝ) ≤ ρ := by
        rcases le_total y.1 x.1 with h2 | h2
        · rwa [Nat.cast_sub h2]
        · rwa [Nat.sub_eq_zero_of_le h2, Nat.cast_zero]
      have := Nat.le_floor h'
      omega
    have h2 : y.1 ≤ x.1 + n := by
      have h : -ρ ≤ (x.1 : ℝ) - y.1 := hxy.1
      have h' : ((y.1 - x.1 : ℕ) : ℝ) ≤ ρ := by
        rcases le_total x.1 y.1 with h2 | h2
        · rw [Nat.cast_sub h2]
          linarith
        · rwa [Nat.sub_eq_zero_of_le h2, Nat.cast_zero]
      have := Nat.le_floor h'
      omega
    omega
  have hcard : (neighbourhood X ρ).card ≤ X.card * (2 * n + 1) := by
    rw [← card_image_of_injective _ Subtype.val_injective]
    refine (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun x _ => ?_)
    rw [Nat.card_Icc]
    omega
  have hnρ : (n : ℝ) ≤ ρ := Nat.floor_le hρ
  refine (Nat.cast_le.2 hcard).trans ?_
  push_cast
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

/-- The couplings of the sets that meet both `X` and `Y`, which are at least `ρ` apart, are
counted by the couplings at the sites of `X` that reach to the distance `ρ`. -/
private theorem sum_abs_joining_le (J : Finset (Site N) → ℝ) {X Y : Finset (Site N)} {ρ : ℝ}
    (hfar : ∀ x ∈ X, ∀ y ∈ Y, ρ ≤ dist x y) :
    ∑ Z with ¬Disjoint Z X ∧ ¬Disjoint Z Y, |J Z|
      ≤ ∑ x ∈ X, ∑ Z with x ∈ Z ∧ ∃ z ∈ Z, ρ ≤ dist x z, |J Z| := by
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_le_sum fun Z _ => ?_
    have hnn : ∀ x ∈ X,
        (0 : ℝ) ≤ if x ∈ Z ∧ ∃ z ∈ Z, ρ ≤ dist x z then |J Z| else 0 :=
      fun _ _ => by
        split_ifs
        exacts [abs_nonneg _, le_rfl]
    split_ifs with h
    · obtain ⟨x, hxZ, hx⟩ := not_disjoint_iff.1 h.1
      obtain ⟨z, hzZ, hz⟩ := not_disjoint_iff.1 h.2
      refine le_trans (le_of_eq ?_) (single_le_sum hnn hx)
      rw [ite_eq_left ⟨hxZ, z, hzZ, hfar x hx z hz⟩]
    · exact sum_nonneg hnn

/-- A commutator of two operators that are close to `A'` and `B'`, relative to the norms of the
operators, is close to the commutator of `A'` and `B'`, also after an evolution. -/
private theorem norm_commutator_heisenberg_le_of_near (H : selfAdjoint (Op (Spins N))) (t : ℝ)
    {A B A' B' : Op (Spins N)} {δ : ℝ} (hδ : 0 ≤ δ) (hA : ‖A - A'‖ ≤ δ * ‖A‖)
    (hB : ‖B - B'‖ ≤ δ * ‖B‖) :
    ‖heisenberg H t A * B - B * heisenberg H t A‖
      ≤ 2 * δ * (2 + δ) * (‖A‖ * ‖B‖)
        + ‖heisenberg H t A' * B' - B' * heisenberg H t A'‖ := by
  set τ := heisenberg H t with hτ
  have hsplit : τ A * B - B * τ A
      = (τ (A - A') * B - B * τ (A - A')) + (τ A' * (B - B') - (B - B') * τ A')
        + (τ A' * B' - B' * τ A') := by
    rw [map_sub]
    noncomm_ring
  have h1 : ‖τ (A - A') * B - B * τ (A - A')‖ ≤ 2 * (δ * ‖A‖) * ‖B‖ := by
    refine (norm_commutator_le _ _).trans ?_
    rw [hτ, norm_heisenberg]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA zero_le_two) (norm_nonneg _)
  have h2 : ‖τ A' * (B - B') - (B - B') * τ A'‖ ≤ 2 * ((1 + δ) * ‖A‖) * (δ * ‖B‖) := by
    refine (norm_commutator_le _ _).trans ?_
    rw [hτ, norm_heisenberg]
    have hAδ : ‖A'‖ ≤ (1 + δ) * ‖A‖ := by
      have h := norm_le_norm_add_norm_sub A A'
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left hAδ zero_le_two) hB (norm_nonneg _)
      (mul_nonneg zero_le_two (mul_nonneg (by linarith) (norm_nonneg _)))
  rw [hsplit]
  refine (norm_add₃_le.trans (add_le_add (add_le_add h1 h2) le_rfl)).trans_eq ?_
  ring

/-- The commutator in the dressed model is that of the model of the conserved spins for the
operators `U* A U` and `U* B U`. -/
private theorem norm_commutator_dressed_eq (U : unitary (Op (Spins N)))
    (J : Finset (Site N) → ℝ) (t : ℝ) (A B : Op (Spins N)) :
    ‖heisenberg (dressedHamiltonian U J) t A * B - B * heisenberg (dressedHamiltonian U J) t A‖
      = ‖heisenberg (localSpins J).hamiltonian t
            (star (U : Op (Spins N)) * A * (U : Op (Spins N)))
          * (star (U : Op (Spins N)) * B * (U : Op (Spins N)))
        - (star (U : Op (Spins N)) * B * (U : Op (Spins N)))
          * heisenberg (localSpins J).hamiltonian t
            (star (U : Op (Spins N)) * A * (U : Op (Spins N)))‖ := by
  set B₁ := star (U : Op (Spins N)) * B * (U : Op (Spins N)) with hB₁
  have hB2 : B = (U : Op (Spins N)) * B₁ * star (U : Op (Spins N)) := by
    have h1 : (U : Op (Spins N)) * star (U : Op (Spins N)) = 1 :=
      Unitary.mul_star_self_of_mem U.2
    rw [hB₁]
    simp only [← mul_assoc, h1, one_mul]
    rw [mul_assoc, h1, mul_one]
  have hc : ∀ C D : Op (Spins N), (U : Op (Spins N)) * C * star (U : Op (Spins N))
        * ((U : Op (Spins N)) * D * star (U : Op (Spins N)))
      = (U : Op (Spins N)) * (C * D) * star (U : Op (Spins N)) := by
    intro C D
    simp only [mul_assoc]
    rw [← mul_assoc (star (U : Op (Spins N))) (U : Op (Spins N)), Unitary.coe_star_mul_self,
      one_mul]
  rw [heisenberg_dressed]
  conv_lhs => rw [hB2]
  rw [hc, hc, ← sub_mul, ← mul_sub, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul]

/-- **The light cone of the dressed model is still logarithmic.** Let `U` be quasi-local and let
the couplings of the sets that contain a site and reach to a distance `d` from it add up to at
most `J₀ e^{-d/ξ}`. For operators on sets at distance at least `r > 0`,
`‖[τ_t A, B]‖ ≤ ‖A‖ ‖B‖ (2K(2+K) e^{-r/(3ζ)} + 4(1+K)² |X| (2r/3 + 1) J₀ |t| e^{-r/(3ξ)})`.
The number of sites of `X` enters. -/
theorem norm_commutator_dressed_le (U : unitary (Op (Spins N))) (J : Finset (Site N) → ℝ)
    {K ζ J₀ ξ : ℝ} (hU : IsQuasiLocalUnitary U K ζ) (hζ : 0 < ζ)
    (hJ : ∀ (x : Site N) (d : ℝ), 0 ≤ d →
      ∑ Z with x ∈ Z ∧ ∃ z ∈ Z, d ≤ dist x z, |J Z| ≤ J₀ * Real.exp (-d / ξ))
    {X Y : Finset (Site N)} {r : ℝ} (hr : 0 < r) (hdist : ∀ x ∈ X, ∀ y ∈ Y, r ≤ dist x y)
    {A B : Op (Spins N)} (hA : IsSupportedOn X A) (hB : IsSupportedOn Y B) (t : ℝ) :
    ‖heisenberg (dressedHamiltonian U J) t A * B - B * heisenberg (dressedHamiltonian U J) t A‖
      ≤ ‖A‖ * ‖B‖ * (2 * K * (2 + K) * Real.exp (-r / (3 * ζ))
        + 4 * (1 + K) ^ 2 * X.card * (2 * r / 3 + 1) * J₀ * |t| * Real.exp (-r / (3 * ξ))) := by
  have hr3 : 0 ≤ r / 3 := by positivity
  have hK : 0 ≤ K := by
    obtain ⟨⟨A', _, h⟩, _⟩ := hU ∅ 1 ⟨1, (map_one (onSites (Q := Spins N) ∅)).symm⟩ 0 le_rfl
    simp only [neg_zero, zero_div, Real.exp_zero, CStarRing.norm_one, mul_one] at h
    exact (norm_nonneg _).trans h
  obtain ⟨⟨A', hA', hAA⟩, _⟩ := hU X A hA (r / 3) hr3
  obtain ⟨⟨B', hB', hBB⟩, _⟩ := hU Y B hB (r / 3) hr3
  set δ := K * Real.exp (-r / (3 * ζ)) with hδ
  have hexp : Real.exp (-(r / 3) / ζ) = Real.exp (-r / (3 * ζ)) := by
    congr 1
    ring
  have hδ0 : 0 ≤ δ := mul_nonneg hK (Real.exp_pos _).le
  have hδK : δ ≤ K := by
    refine mul_le_of_le_one_right hK (Real.exp_le_one_iff.2 ?_)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  rw [hexp, mul_right_comm, ← hδ] at hAA hBB
  set A₁ := star (U : Op (Spins N)) * A * (U : Op (Spins N)) with hA₁
  set B₁ := star (U : Op (Spins N)) * B * (U : Op (Spins N)) with hB₁
  have hnorm : ∀ C : Op (Spins N), ‖star (U : Op (Spins N)) * C * (U : Op (Spins N))‖ = ‖C‖ :=
    fun C => by
      rw [CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star, CStarRing.norm_coe_unitary_mul]
  have hAn : ‖A'‖ ≤ (1 + K) * ‖A‖ := by
    have h := norm_le_norm_add_norm_sub A₁ A'
    rw [hA₁, hnorm, ← hA₁] at h
    nlinarith [norm_nonneg A]
  have hBn : ‖B'‖ ≤ (1 + K) * ‖B‖ := by
    have h := norm_le_norm_add_norm_sub B₁ B'
    rw [hB₁, hnorm, ← hB₁] at h
    nlinarith [norm_nonneg B]
  -- the neighbourhoods of radius `r/3` are still far apart
  have hfar : ∀ x ∈ neighbourhood X (r / 3), ∀ y ∈ neighbourhood Y (r / 3), r / 3 ≤ dist x y := by
    intro x hx y hy
    obtain ⟨a, ha, hax⟩ := (mem_filter.1 hx).2
    obtain ⟨b, hb, hby⟩ := (mem_filter.1 hy).2
    have h1 := hdist a ha b hb
    have h2 := dist_triangle4 a x y b
    rw [dist_comm y b] at h2
    linarith
  have hdisj : Disjoint (neighbourhood X (r / 3)) (neighbourhood Y (r / 3)) := by
    refine disjoint_left.2 fun x hx hy => ?_
    have h := hfar x hx x hy
    rw [dist_self] at h
    linarith
  have hsum : ∑ Z with ¬Disjoint Z (neighbourhood X (r / 3))
        ∧ ¬Disjoint Z (neighbourhood Y (r / 3)), |J Z|
      ≤ X.card * (2 * r / 3 + 1) * (J₀ * Real.exp (-r / (3 * ξ))) := by
    have hd : Real.exp (-(r / 3) / ξ) = Real.exp (-r / (3 * ξ)) := by
      congr 1
      ring
    refine (sum_abs_joining_le J hfar).trans ?_
    rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, _⟩
    · have h : neighbourhood (∅ : Finset (Site N)) (r / 3) = ∅ :=
        filter_eq_empty_iff.2 fun y _ ⟨x, hx, _⟩ => notMem_empty x hx
      simp [h]
    have hJ0 : 0 ≤ J₀ * Real.exp (-r / (3 * ξ)) :=
      hd ▸ (sum_nonneg fun _ _ => abs_nonneg _).trans (hJ x₀ _ hr3)
    refine (sum_le_card_nsmul _ _ _ fun x _ => (hJ x _ hr3).trans_eq (by rw [hd])).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ((card_neighbourhood_le X hr3).trans_eq ?_) hJ0
    ring
  have hloc : ‖heisenberg (localSpins J).hamiltonian t A' * B'
        - B' * heisenberg (localSpins J).hamiltonian t A'‖
      ≤ 4 * |t| * ((1 + K) * ‖A‖) * ((1 + K) * ‖B‖)
        * (X.card * (2 * r / 3 + 1) * (J₀ * Real.exp (-r / (3 * ξ)))) := by
    refine (norm_commutator_localSpins_le J hdisj hA' hB' t).trans ?_
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hAn (by positivity)) hBn
      (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans hAn))) hsum
      (sum_nonneg fun _ _ => abs_nonneg _) ?_
    exact mul_nonneg (mul_nonneg (by positivity) ((norm_nonneg _).trans hAn))
      ((norm_nonneg _).trans hBn)
  rw [norm_commutator_dressed_eq, ← hA₁, ← hB₁]
  have hA₁n : ‖A₁‖ = ‖A‖ := hnorm A
  have hB₁n : ‖B₁‖ = ‖B‖ := hnorm B
  have hnear := norm_commutator_heisenberg_le_of_near (localSpins J).hamiltonian t
    (A := A₁) (B := B₁) (A' := A') (B' := B') (δ := δ) hδ0 (by rw [hA₁n]; exact hAA)
    (by rw [hB₁n]; exact hBB)
  rw [hA₁n, hB₁n] at hnear
  refine (hnear.trans (add_le_add le_rfl hloc)).trans ?_
  have hAB : 0 ≤ ‖A‖ * ‖B‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hδ2 : 2 * δ * (2 + δ) ≤ 2 * K * (2 + K) * Real.exp (-r / (3 * ζ)) := by
    have e : 2 * K * (2 + K) * Real.exp (-r / (3 * ζ)) = 2 * δ * (2 + K) := by
      rw [hδ]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_le_add hδ2 le_rfl) hAB)
  ring

/-- **One layer of a circuit is quasi-local**: a product of unitaries with pairwise disjoint
supports of diameter at most `d`. -/
theorem isQuasiLocalUnitary_noncommProd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → unitary (Op (Spins N))) (S : ι → Finset (Site N))
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) 
    (hu : ∀ i, IsSupportedOn (S i) (u i : Op (Spins N)))
    {d ζ : ℝ} (hd : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, dist a b ≤ d) (hζ : 0 < ζ)
    (hcomm : (↑(univ : Finset ι) : Set ι).Pairwise (Function.onFun Commute u)) :
    IsQuasiLocalUnitary (univ.noncommProd u hcomm) (Real.exp (d / ζ)) ζ := by
  intro X A hA r hr
  set I := univ.filter fun i => ¬Disjoint (S i) X with hI
  have hcI : (↑I : Set ι).Pairwise (Function.onFun Commute u) :=
    hcomm.mono (coe_subset.2 (subset_univ _))
  have hcJ : (↑(univ \ I) : Set ι).Pairwise (Function.onFun Commute u) :=
    hcomm.mono (coe_subset.2 (subset_univ _))
  set V := I.noncommProd u hcI with hV
  set W := (univ \ I).noncommProd u hcJ with hW
  have hdis : Disjoint (univ \ I) I := sdiff_disjoint
  have hUWV : univ.noncommProd u hcomm = W * V := by
    rw [hW, hV, ← noncommProd_union_of_disjoint hdis u]
    exact noncommProd_congr (sdiff_union_of_subset (subset_univ I)).symm (fun _ _ => rfl) _
  -- the factors far from `X` commute with everything that lives near `X`
  set T := X ∪ I.biUnion S with hT
  set P : Op (Spins N) := ((univ.noncommProd u hcomm : unitary (Op (Spins N))) : Op (Spins N))
    with hP
  have hPWV : P = W * V := by
    rw [hP, hUWV]
    rfl
  have hsupp : ∀ (s : Finset ι) (hs : (↑s : Set ι).Pairwise (Function.onFun Commute u)),
      (∀ i ∈ s, S i ⊆ T) → IsSupportedOn T
        ((s.noncommProd u hs : unitary (Op (Spins N))) : Op (Spins N)) := by
    intro s hs hsT
    refine noncommProd_induction s u hs (fun v => IsSupportedOn T (v : Op (Spins N)))
      (fun a b ha hb => ha.mul hb) ?_ fun i hi => (hu i).mono (hsT i hi)
    exact ⟨1, (map_one (onSites (Q := Spins N) T)).symm⟩
  have hVT : IsSupportedOn T (V : Op (Spins N)) :=
    hsupp I hcI fun i hi => subset_union_right.trans' (subset_biUnion_of_mem S hi)
  have hVsT : IsSupportedOn T (star (V : Op (Spins N))) := hVT.star
  have hWc : ∀ C, IsSupportedOn T C → Commute (W : Op (Spins N)) C := by
    intro C hC
    refine noncommProd_induction (univ \ I) u hcJ (fun v => Commute (v : Op (Spins N)) C)
      (fun a b ha hb => ha.mul_left hb) (Commute.one_left _) fun i hi => ?_
    have hiI : i ∉ I := (mem_sdiff.1 hi).2
    refine (hu i).commute hC (disjoint_union_right.2 ⟨?_, ?_⟩)
    · by_contra h
      exact hiI (mem_filter.2 ⟨mem_univ _, h⟩)
    · exact (disjoint_biUnion_right _ _ _).2 fun j hj => hS fun h => hiI (h ▸ hj)
  have hAT : IsSupportedOn T A := hA.mono subset_union_left
  have h1 : star P * A * P
      = star (V : Op (Spins N)) * A * V := by
    have h := hWc _ ((hVsT.mul hAT).mul hVT)
    have e : star P * A * P
        = star (V : Op (Spins N)) * (star (W : Op (Spins N)) * A * W) * V := by
      rw [hPWV]
      simp only [star_mul, mul_assoc]
    have hWA : star (W : Op (Spins N)) * A * W = A := by
      rw [mul_assoc, ← (hWc A hAT).eq, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
    rw [e, hWA]
  have h2 : P * A
        * star P
      = V * A * star (V : Op (Spins N)) := by
    have e : P * A
          * star P
        = W * (V * A * star (V : Op (Spins N))) * star (W : Op (Spins N)) := by
      rw [hPWV]
      simp only [star_mul, mul_assoc]
    rw [e, (hWc _ ((hVT.mul hAT).mul hVsT)).eq, mul_assoc, Unitary.mul_star_self_of_mem W.2,
      mul_one]
  have hKe : Real.exp (d / ζ) * ‖A‖ * Real.exp (-r / ζ) = Real.exp ((d - r) / ζ) * ‖A‖ := by
    rw [mul_right_comm, ← Real.exp_add]
    congr 2
    ring
  rw [h1, h2, hKe]
  by_cases hrd : d ≤ r
  · have hTn : T ⊆ neighbourhood X r := by
      intro y hy
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hy with hy | hy
      · exact ⟨y, hy, by rwa [dist_self]⟩
      obtain ⟨i, hi, hyi⟩ := mem_biUnion.1 hy
      obtain ⟨x, hxS, hx⟩ := not_disjoint_iff.1 (mem_filter.1 hi).2
      exact ⟨x, hx, (hd i x hxS y hyi).trans hrd⟩
    have h0 : 0 ≤ Real.exp ((d - r) / ζ) * ‖A‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    exact ⟨⟨_, ((hVsT.mul hAT).mul hVT).mono hTn, by rwa [sub_self, norm_zero]⟩,
      ⟨_, ((hVT.mul hAT).mul hVsT).mono hTn, by rwa [sub_self, norm_zero]⟩⟩
  · have hle : ‖A‖ ≤ Real.exp ((d - r) / ζ) * ‖A‖ :=
      le_mul_of_one_le_left (norm_nonneg _)
        (Real.one_le_exp (div_nonneg (by linarith [not_le.1 hrd]) hζ.le))
    have h0 : IsSupportedOn (neighbourhood X r) (0 : Op (Spins N)) :=
      ⟨0, (map_zero (onSites (Q := Spins N) _)).symm⟩
    refine ⟨⟨0, h0, ?_⟩, ⟨0, h0, ?_⟩⟩
    · rwa [sub_zero, CStarRing.norm_mul_coe_unitary, ← Unitary.coe_star,
        CStarRing.norm_coe_unitary_mul]
    · rwa [sub_zero, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
        CStarRing.norm_coe_unitary_mul]

section Pair

variable {i j : Site N}

private theorem pair_relations (h : i ≠ j) :
    (sigmaX i * sigmaX j : Op (Spins N)) * (sigmaX i * sigmaX j) = 1
      ∧ (sigmaX i * sigmaX j : Op (Spins N)) * sigmaZ i = -(sigmaZ i * (sigmaX i * sigmaX j))
      ∧ IsSelfAdjoint (sigmaX i * sigmaX j : Op (Spins N)) := by
  have hsq : ∀ k : Site N, (sigmaX k : Op (Spins N)) * sigmaX k = 1 := fun k => by
    have e : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![0, 1; 1, 0] = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e' := congrArg (onSite (Q := Spins N) k) e
    rw [map_mul, map_one] at e'
    exact e'
  have hz : (sigmaX i : Op (Spins N)) * sigmaZ i = -(sigmaZ i * sigmaX i) := by
    have e : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 0, -1]
        = -(!![1, 0; 0, -1] * !![0, 1; 1, 0]) := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have e' := congrArg (onSite (Q := Spins N) i) e
    rw [map_neg, map_mul, map_mul] at e'
    exact e'
  have hd : Disjoint ({i} : Finset (Site N)) {j} := by simpa using h
  have hxx : Commute (sigmaX i : Op (Spins N)) (sigmaX j) :=
    (isSupportedOn_sigmaX i).commute (isSupportedOn_sigmaX j) hd
  have hzx : Commute (sigmaZ i : Op (Spins N)) (sigmaX j) :=
    (isSupportedOn_sigmaZ i).commute (isSupportedOn_sigmaX j) hd
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc (sigmaX j), ← hxx.eq, mul_assoc, hsq, mul_one, hsq]
  · rw [mul_assoc, ← hzx.eq, ← mul_assoc, hz, neg_mul, mul_assoc]
  · exact ((isSelfAdjoint_sigmaX i).commute_iff (isSelfAdjoint_sigmaX j)).1 hxx

private theorem sigmaZ_mul_sigmaZ (i : Site N) : (sigmaZ i : Op (Spins N)) * sigmaZ i = 1 := by
  rw [← zString_singleton, zString_mul_self]

/-- The unitary `(σˣ_i σˣ_j + σᶻ_i)/√2` of two different sites. -/
noncomputable def pairUnitary (h : i ≠ j) : unitary (Op (Spins N)) :=
  ⟨hadamardSum (sigmaX i * sigmaX j) (sigmaZ i), by
    have hs : IsSelfAdjoint (hadamardSum (sigmaX i * sigmaX j : Op (Spins N)) (sigmaZ i)) :=
      isSelfAdjoint_hadamardSum (pair_relations h).2.2 (isSelfAdjoint_sigmaZ i)
    have h1 := hadamardSum_mul_self (pair_relations h).1 (sigmaZ_mul_sigmaZ i)
      (pair_relations h).2.1
    rw [Unitary.mem_iff, hs.star_eq]
    exact ⟨h1, h1⟩⟩

theorem isSupportedOn_pairUnitary (h : i ≠ j) :
    IsSupportedOn {i, j} (pairUnitary h : Op (Spins N)) := by
  have hi : ({i} : Finset (Site N)) ⊆ {i, j} := by simp
  have hj : ({j} : Finset (Site N)) ⊆ {i, j} := by simp
  have hsum := (((isSupportedOn_sigmaX i).mono hi).mul ((isSupportedOn_sigmaX j).mono hj)).add
    ((isSupportedOn_sigmaZ i).mono hi)
  obtain ⟨a, ha⟩ := hsum
  refine ⟨((Real.sqrt 2 : ℂ))⁻¹ • a, ?_⟩
  rw [map_smul, ← ha]
  rfl

/-- The dressed spin `U σᶻ_i U*` of the pair unitary is `σˣ_i σˣ_j`: it is not diagonal, and it
involves both sites. -/
theorem pairUnitary_conj_sigmaZ (h : i ≠ j) :
    (pairUnitary h : Op (Spins N)) * sigmaZ i * star (pairUnitary h : Op (Spins N))
      = sigmaX i * sigmaX j := by
  have hs : IsSelfAdjoint (hadamardSum (sigmaX i * sigmaX j : Op (Spins N)) (sigmaZ i)) :=
    isSelfAdjoint_hadamardSum (pair_relations h).2.2 (isSelfAdjoint_sigmaZ i)
  change hadamardSum _ _ * sigmaZ i * star (hadamardSum _ _) = _
  rw [hs.star_eq]
  exact hadamardSum_conj (pair_relations h).1 (sigmaZ_mul_sigmaZ i) (pair_relations h).2.1

end Pair

end PhysicsMath.QuantumMechanics.ManyBodyLocalization
