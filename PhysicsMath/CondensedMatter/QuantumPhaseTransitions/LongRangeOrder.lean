module

public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.EndCorrelation
public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.Griffiths

/-!
# Long-range order for `h < J`

In the ground state of the ring every correlation `⟨σᶻ_i σᶻ_j⟩` is at least the correlation
between the two ends of an open chain on the sites from `i` to `j`, by Griffiths' second
inequality. For `0 < h < J` it is therefore bounded below by a positive number that does not depend
on the length of the ring or on the two sites.

## Physical assumptions
Those of `Chain`, with `J > 0` and `h > 0`.

## Main results
- `polarCorner_le_ringCorrelation`
- `exists_pos_le_ringCorrelation`: **long-range order**

## Not covered
The value `(1 - (h/J)²)^(1/4)` of the order parameter (Pfeuty), which needs the asymptotics of
Toeplitz determinants; only the positive lower bound is proved.

## References
- P. Pfeuty, *The one-dimensional Ising model with a transverse field*, Ann. Phys. **57**, 79 (1970)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Filter PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.StatisticalMechanics.IsingModel
open scoped Topology symmDiff

/-- An eigenvector with positive entries is a ground state, if every field is positive. -/
theorem isChainGroundState_of_pos {N : ℕ} [NeZero N] {J h : Fin N → ℝ} (hh : ∀ j, 0 < h j)
    {φ : Finset (Fin N) → ℝ} (hφ : ∀ T, 0 < φ T) {μ : ℝ}
    (hμ : chainHamiltonian J h *ᵥ φ = μ • φ) : IsChainGroundState J h φ := by
  obtain ⟨ψ, hψ, hψg, -⟩ := exists_pos_groundState J hh
  have h1 : ψ ⬝ᵥ (chainHamiltonian J h *ᵥ φ) = (chainHamiltonian J h *ᵥ ψ) ⬝ᵥ φ := by
    rw [dotProduct_mulVec, ← mulVec_transpose, isSymm_chainHamiltonian.eq]
  rw [hμ, hψg.eigen, dotProduct_smul, smul_dotProduct] at h1
  have hpos : 0 < ψ ⬝ᵥ φ := sum_pos (fun T _ => mul_pos (hψ T) (hφ T)) univ_nonempty
  refine ⟨fun e => (hφ ∅).ne' (congrFun e ∅), ?_⟩
  rw [hμ, mul_right_cancel₀ hpos.ne' h1]

/-- The sum of a function of the spins at some of the sites: all fibers of the restriction have
the same size. -/
private theorem sum_comp_preimage {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] {e : α → β} (he : Function.Injective e) (g : Finset α → ℝ) :
    ∑ T : Finset β, g (univ.filter fun a => e a ∈ T)
      = (univ.filter fun T : Finset β => (univ.filter fun a => e a ∈ T) = ∅).card
        * ∑ U, g U := by
  set r : Finset β → Finset α := fun T => univ.filter fun a => e a ∈ T with hr
  have hrΔ : ∀ T U, r (T ∆ U.image e) = r T ∆ U := by
    intro T U
    ext a
    simp only [hr, mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, mem_image,
      he.eq_iff, exists_eq_right]
  have hcard : ∀ U, (univ.filter fun T => r T = U).card = (univ.filter fun T => r T = ∅).card := by
    intro U
    refine card_bij' (fun T _ => T ∆ U.image e) (fun T _ => T ∆ U.image e) ?_ ?_ ?_ ?_
    · intro T hT
      rw [mem_filter] at hT ⊢
      exact ⟨Finset.mem_univ _, by rw [hrΔ, hT.2, symmDiff_self, bot_eq_empty]⟩
    · intro T hT
      rw [mem_filter] at hT ⊢
      exact ⟨Finset.mem_univ _, by rw [hrΔ, hT.2, ← bot_eq_empty, bot_symmDiff]⟩
    · exact fun T _ => symmDiff_symmDiff_cancel_right _ _
    · exact fun T _ => symmDiff_symmDiff_cancel_right _ _
  rw [← sum_fiberwise_of_maps_to (g := r) (t := univ) (fun _ _ => Finset.mem_univ _), mul_sum]
  refine sum_congr rfl fun U _ => ?_
  rw [sum_congr rfl fun T hT => show g (r T) = g U by rw [(mem_filter.mp hT).2], sum_const,
    nsmul_eq_mul, hcard]

/-- The expectation of a function of the spins at some of the sites, in a state that depends
only on those spins, is the expectation in the smaller system. -/
private theorem diagonalExpect_comp_preimage {n N : ℕ} {e : Fin n → Fin N}
    (he : Function.Injective e) (χ f : Finset (Fin n) → ℝ) :
    diagonalExpect (fun T : Finset (Fin N) => χ (univ.filter fun a => e a ∈ T))
        (fun T => f (univ.filter fun a => e a ∈ T))
      = diagonalExpect χ f := by
  have hnum := sum_comp_preimage he fun U => f U * χ U ^ 2
  have hden := sum_comp_preimage he fun U => χ U ^ 2
  simp only [diagonalExpect]
  rw [hnum, hden, mul_div_mul_left]
  refine Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨∅, mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
  simp

variable {N : ℕ} [NeZero N] {J h : ℝ}

/-- The sites of the ring from `i` to `i + d`, as the sites of an open chain. -/
private def segment {d : ℕ} (hdN : d + 1 ≤ N) (i : Fin N) (m : Fin (d + 1)) : Fin N :=
  i + Fin.castLE hdN m

omit [NeZero N] in
private theorem segment_injective {d : ℕ} (hdN : d + 1 ≤ N) (i : Fin N) :
    Function.Injective (segment hdN i) := fun _ _ hab =>
  Fin.castLE_injective hdN (add_left_cancel hab)

/-- **The ring whose bonds outside a segment are removed** has the bond energy of the open chain
on the segment. -/
private theorem bondEnergy_cut {d : ℕ} (hdN : d + 1 ≤ N) (i : Fin N) (J : ℝ)
    (T : Finset (Fin N)) :
    bondEnergy (fun k => if (k - i).val < d then J else 0) T
      = bondEnergy (openCouplings (N := d + 1) J)
          (univ.filter fun m => segment hdN i m ∈ T) := by
  set e := segment hdN i with he
  have hinj : Function.Injective e := segment_injective hdN i
  have hspin : ∀ m, rowSpin (univ.filter fun m => e m ∈ T) m = rowSpin T (e m) := by
    intro m
    simp only [rowSpin, mem_filter, Finset.mem_univ, true_and]
  have hrange : ∀ k : Fin N, (k - i).val < d + 1 → ∃ m, e m = k := by
    intro k hk
    refine ⟨⟨(k - i).val, hk⟩, ?_⟩
    have : Fin.castLE hdN ⟨(k - i).val, hk⟩ = k - i := Fin.ext rfl
    rw [he, segment, this, add_sub_cancel]
  rw [bondEnergy, bondEnergy]
  congr 1
  have hsucc : ∀ m : Fin (d + 1), m ≠ Fin.last d → e (m + 1) = e m + 1 := by
    intro m hm
    have h1 : ((m + 1 : Fin (d + 1)) : ℕ) = m + 1 :=
      Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.mpr hm)
    have h2 : (m : ℕ) + 1 < N := by
      have := Fin.val_lt_last hm
      omega
    have : Fin.castLE hdN (m + 1) = Fin.castLE hdN m + 1 := by
      refine Fin.ext ?_
      rw [Fin.val_castLE, h1, Fin.val_add, Fin.val_castLE, Fin.val_one', Nat.add_mod_mod,
        Nat.mod_eq_of_lt h2]
    simp only [he, segment, this, add_assoc]
  have hval : ∀ m : Fin (d + 1), (e m - i).val = m := by
    intro m
    simp only [he, segment, add_sub_cancel_left, Fin.val_castLE]
  have hlt : ∀ m : Fin (d + 1), (m : ℕ) < d ↔ m ≠ Fin.last d := by
    intro m
    rw [Ne, Fin.ext_iff, Fin.val_last]
    have := m.isLt
    omega
  refine (Fintype.sum_of_injective e hinj _ _ (fun k hk => ?_) fun m => ?_).symm
  · have h1 : ¬(k - i).val < d := fun h1 => hk (hrange k (by omega))
    simp only [ite_eq_right h1, zero_mul]
  · by_cases hm : m = Fin.last d
    · have h1 : ¬(e m - i).val < d := by
        rw [hval, hlt]
        exact not_not_intro hm
      have h2 : openCouplings (N := d + 1) J m = 0 := by
        rw [openCouplings, hm, Fin.last_add_one, ite_eq_left rfl]
      simp only [ite_eq_right h1, h2, zero_mul]
    · have h1 : (e m - i).val < d := by rwa [hval, hlt]
      have h2 : m + 1 ≠ 0 := fun h0 => hm (by
        rw [← Fin.last_add_one d] at h0
        exact add_right_cancel h0)
      simp only [ite_eq_left h1, openCouplings, ite_eq_right h2, hspin, hsucc m hm]

/-- A positive ground state of the open chain on a segment, extended to the ring independently
of the other spins, is a ground state of the ring whose bonds outside the segment are removed. -/
private theorem isChainGroundState_cut {d : ℕ} (hdN : d + 1 ≤ N) (i : Fin N) (hh : 0 < h)
    {χ : Finset (Fin (d + 1)) → ℝ} (hχ : ∀ U, 0 < χ U)
    (hχg : IsChainGroundState (openCouplings J) (fun _ => h) χ) :
    IsChainGroundState (fun k : Fin N => if (k - i).val < d then J else 0) (fun _ => h)
      (fun T => χ (univ.filter fun m => segment hdN i m ∈ T)) := by
  set e := segment hdN i with he
  have hinj : Function.Injective e := segment_injective hdN i
  set r : Finset (Fin N) → Finset (Fin (d + 1)) := fun T => univ.filter fun m => e m ∈ T with hr
  set φs : Finset (Fin N) → ℝ := fun T => χ (r T) with hφs
  have hflipin : ∀ T m, r (flipSite (e m) T) = flipSite m (r T) := by
    intro T m
    ext a
    simp only [hr, mem_filter, Finset.mem_univ, true_and, mem_flipSite, hinj.eq_iff]
  have hflipout : ∀ T k, (∀ m, e m ≠ k) → r (flipSite k T) = r T := by
    intro T k hk
    ext a
    simp only [hr, mem_filter, Finset.mem_univ, true_and, mem_flipSite, ite_eq_right (hk a)]
  have hflipsum : ∀ T, ∑ k : Fin N, h * φs (flipSite k T)
      = (∑ m, h * χ (flipSite m (r T))) + ((N - (d + 1) : ℕ) : ℝ) * (h * φs T) := by
    intro T
    rw [← sum_add_sum_compl (univ.image e), sum_image fun a _ b _ hab => hinj hab]
    congr 1
    · exact sum_congr rfl fun m _ => by rw [hφs]; dsimp only; rw [hflipin]
    · rw [sum_congr rfl fun k hk => show h * φs (flipSite k T) = h * φs T by
        rw [hφs]
        dsimp only
        rw [hflipout T k fun m hm => (mem_compl.mp hk) (mem_image.mpr ⟨m, Finset.mem_univ m, hm⟩)],
        sum_const, nsmul_eq_mul, card_compl, card_image_of_injective _ hinj, card_univ,
        Fintype.card_fin, Fintype.card_fin]
  refine isChainGroundState_of_pos (fun _ => hh) (fun T => hχ _)
    (μ := chainGroundEnergy (openCouplings (N := d + 1) J) (fun _ => h)
      - ((N - (d + 1) : ℕ) : ℝ) * h) ?_
  funext T
  have h1 := congrFun hχg.eigen (r T)
  rw [chainHamiltonian_mulVec, Pi.smul_apply, smul_eq_mul] at h1
  rw [chainHamiltonian_mulVec, hflipsum, bondEnergy_cut hdN i, Pi.smul_apply, smul_eq_mul]
  simp only [hφs, hr, he] at h1 ⊢
  linear_combination h1

/-- **The correlation in the ring dominates the end-to-end correlation of the open chain** on the
sites from `i` to `j`. -/
theorem polarCorner_le_ringCorrelation (hh : 0 < h) (hJ : 0 ≤ J) {φ : Finset (Fin N) → ℝ}
    (hφ : IsChainGroundState (fun _ => J) (fun _ => h) φ) (i j : Fin N) :
    polarCorner h J ((j - i).val + 1)
      ≤ diagonalExpect φ (fun T => rowSpin T i * rowSpin T j) := by
  set d := (j - i).val with hd
  have hdN : d + 1 ≤ N := (j - i).isLt
  have he0 : segment hdN i 0 = i := by
    have : Fin.castLE hdN 0 = 0 := Fin.ext (by simp)
    rw [segment, this, add_zero]
  have helast : segment hdN i (Fin.last d) = j := by
    have : Fin.castLE hdN (Fin.last d) = j - i := Fin.ext (by simp [hd])
    rw [segment, this, add_sub_cancel]
  obtain ⟨χ, hχ, hχg, -⟩ := exists_pos_groundState (N := d + 1) (openCouplings J)
    (h := fun _ => h) fun _ => hh
  have hφsg := isChainGroundState_cut hdN i hh hχ hχg
  set φs : Finset (Fin N) → ℝ :=
    fun T => χ (univ.filter fun m => segment hdN i m ∈ T) with hφs
  have hexp : diagonalExpect φs (fun T => rowSpin T i * rowSpin T j) = polarCorner h J (d + 1) := by
    have hf : (fun T => rowSpin T i * rowSpin T j)
        = fun T => rowSpin (univ.filter fun m => segment hdN i m ∈ T) 0
          * rowSpin (univ.filter fun m => segment hdN i m ∈ T) (Fin.last d) := by
      funext T
      simp only [rowSpin, mem_filter, Finset.mem_univ, true_and, he0, helast]
    rw [← openChain_endCorrelation hh hχg, hf]
    exact diagonalExpect_comp_preimage (segment_injective hdN i) χ
      (fun U => rowSpin U 0 * rowSpin U (Fin.last d))
  rw [← hexp]
  by_cases hij : i = j
  · have h1 : ∀ (J' : Fin N → ℝ) (ψ : Finset (Fin N) → ℝ),
        IsChainGroundState J' (fun _ => h) ψ →
          diagonalExpect ψ (fun T => rowSpin T i * rowSpin T j) = 1 := by
      intro J' ψ hψ
      simp only [diagonalExpect, ← hij, rowSpin_mul_self, one_mul, div_self hψ.sum_sq_pos.ne']
    rw [h1 _ _ hφsg, h1 _ _ hφ]
  · have hpair : (fun T => rowSpin T i * rowSpin T j)
        = fun T => ∏ k ∈ ({i, j} : Finset (Fin N)), rowSpin T k := by
      funext T
      rw [prod_pair hij]
    rw [hpair]
    refine correlation_chain_mono (fun k => ?_) (fun k => ?_) (fun _ => hh) hφsg hφ _
    · split_ifs
      exacts [hJ, le_rfl]
    · split_ifs
      exacts [le_rfl, hJ]

/-- **Long-range order**: for `0 < h < J` the correlations in the ground state of the ring are
bounded below by a positive number, uniformly in the length of the ring and in the two sites. -/
theorem exists_pos_le_ringCorrelation (hh : 0 < h) (hlt : h < J) :
    ∃ c > 0, ∀ (N : ℕ) [NeZero N] (φ : Finset (Fin N) → ℝ),
      IsChainGroundState (fun _ => J) (fun _ => h) φ →
        ∀ i j : Fin N, c ≤ diagonalExpect φ (fun T => rowSpin T i * rowSpin T j) := by
  have hJ : 0 < J := hh.trans hlt
  have hlim := tendsto_polarCorner hh hJ
  have hm : 0 < max (1 - (h / J) ^ 2) 0 :=
    lt_max_of_lt_left (sub_pos.mpr
      (pow_lt_one₀ (div_nonneg hh.le hJ.le) ((div_lt_one hJ).mpr hlt) two_ne_zero))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp (hlim.eventually (eventually_gt_nhds (half_lt_self hm)))
  obtain ⟨n₁, -, hn₁⟩ := exists_min_image (range (n₀ + 1)) (fun n => polarCorner h J (n + 1))
    nonempty_range_add_one
  refine ⟨min (polarCorner h J (n₁ + 1)) (max (1 - (h / J) ^ 2) 0 / 2),
    lt_min (polarCorner_pos hh hJ (Nat.succ_ne_zero _)) (half_pos hm), ?_⟩
  intro N _ φ hφ i j
  refine le_trans ?_ (polarCorner_le_ringCorrelation hh hJ.le hφ i j)
  by_cases hn : (j - i).val ≤ n₀
  · exact (min_le_left _ _).trans (hn₁ _ (mem_range.mpr (Nat.lt_succ_of_le hn)))
  · exact (min_le_right _ _).trans (hn₀ _ (le_of_not_ge hn)).le

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
