module

public import PhysicsMath.CondensedMatter.LuttingerLiquid.NumberEnergy

/-!
# Kronig's identity: the energy of free fermions is that of density waves

For the fermions above a filled sea

`H₀ = N(N + 1)/2 + ∑_{q>0} ρ(q) ρ(-q)`,

with finitely many terms on every vector. Both sides have the same commutator with every `c'_k` and
`c_k`, and they agree on the filled sea, from which all vectors are made. So a fermion system with
linear dispersion is, in each sector of particle number, a system of oscillators: **bosonization**.

## Physical assumptions
Those of `NumberEnergy.lean`.

## Main results
- `wave_creation`: `[∑_q ρ(q)ρ(-q), c'_k] = k c'_k - c'_k (N + 1)`
- `particleHole`: exchanging particles and holes, `c_k ↔ c'_{1-k}`, gives a filled sea again
- `kronig_identity`

## References
- R. de L. Kronig, *Zur Neutrinotheorie des Lichtes III*, Physica **2**, 968 (1935)
- S. Tomonaga, *Remarks on Bloch's Method of Sound Waves applied to Many-Fermion Problems*,
  Prog. Theor. Phys. **5**, 544 (1950)
- D. C. Mattis, E. H. Lieb, *Exact Solution of a Many-Fermion System and Its Associated Boson
  Field*, J. Math. Phys. **6**, 304 (1965)
- J. von Delft, H. Schoeller, *Bosonization for beginners — refermionization for experts*,
  Ann. Phys. **510**, 225 (1998)
-/

@[expose] public section

open Filter Finset Function PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.LuttingerLiquid

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c c' : ℤ → Module.End ℂ V} {Ω v : V}
  {k q M Q : ℤ}

/-! ### The energy of the density waves -/

/-- For a window `M`, the densities `ρ(-q)` with `q > 2M` annihilate the vector. -/
theorem density_neg_eq_zero (h : IsSeaFermions c c') (hv : IsWindow c c' v M)
    (hq : 2 * M < q) (hq0 : 0 < q) : density h (-q) v = 0 := by
  rw [density_apply_eq_sum h hv (neg_ne_zero.2 hq0.ne') (a := -M) (b := M - q) le_rfl (by omega),
    Icc_eq_empty (by omega), sum_empty]

theorem IsSeaFermions.finite_wave (h : IsSeaFermions c c') (v : V) :
    (support fun q : ℤ => (if 0 < q then density h q * density h (-q) else 0) v).Finite := by
  obtain ⟨M, hw, hM⟩ := ((h.eventually_isWindow v).and (eventually_ge_atTop 0)).exists
  refine (Icc 1 (2 * M)).finite_toSet.subset fun q hq => ?_
  by_contra hmem
  rw [mem_coe, mem_Icc] at hmem
  refine hq ?_
  simp only
  split_ifs with h0
  · rw [mul_apply_eq_comp, density_neg_eq_zero h hw (by omega) h0, map_zero]
  · rw [LinearMap.zero_apply]

/-- The energy `∑_{q>0} ρ(q) ρ(-q)` of the density waves. -/
noncomputable def waveEnergy (h : IsSeaFermions c c') : Module.End ℂ V :=
  finsumEnd (fun q => if 0 < q then density h q * density h (-q) else 0) h.finite_wave

/-- For a window `M`, the momenta up to any `Q ≥ 2M` are enough. -/
theorem waveEnergy_eq_sum (h : IsSeaFermions c c') (hv : IsWindow c c' v M) (hQ : 2 * M ≤ Q) :
    waveEnergy h v = ∑ q ∈ Icc 1 Q, density h q (density h (-q) v) := by
  have key : ∀ q ∉ Icc 1 Q,
      (if 0 < q then density h q * density h (-q) else 0) v = 0 := by
    intro q hq
    rw [mem_Icc] at hq
    split_ifs with h0
    · rw [mul_apply_eq_comp, density_neg_eq_zero h hv (by omega) h0, map_zero]
    · rw [LinearMap.zero_apply]
  refine (finsumEnd_apply_eq_sum key).trans (sum_congr rfl fun q hq => ?_)
  rw [mem_Icc] at hq
  rw [ite_eq_left (by omega), mul_apply_eq_comp]

omit [Module ℂ V] in
private theorem sum_sub_add (g : ℤ → V) (k Q : ℤ) :
    ∑ q ∈ Icc 1 Q, (g (k - q) + g (k + q)) = ∑ a ∈ (Icc (k - Q) (k + Q)).erase k, g a := by
  have h1 : ∑ q ∈ Icc 1 Q, g (k - q) = ∑ a ∈ Ico (k - Q) k, g a := by
    refine sum_nbij' (fun q => k - q) (fun a => k - a) ?_ ?_ ?_ ?_ fun _ _ => rfl
    all_goals
      intro a ha
      simp only [mem_Icc, mem_Ico] at ha ⊢
      omega
  have h2 : ∑ q ∈ Icc 1 Q, g (k + q) = ∑ a ∈ Ioc k (k + Q), g a := by
    refine sum_nbij' (fun q => k + q) (fun a => a - k) ?_ ?_ ?_ ?_ fun _ _ => rfl
    all_goals
      intro a ha
      simp only [mem_Icc, mem_Ioc] at ha ⊢
      omega
  have h3 : (Icc (k - Q) (k + Q)).erase k = Ico (k - Q) k ∪ Ioc k (k + Q) := by
    ext a
    simp only [mem_erase, mem_union, mem_Icc, mem_Ico, mem_Ioc]
    omega
  have h4 : Disjoint (Ico (k - Q) k) (Ioc k (k + Q)) := disjoint_left.2 fun a h h' => by
    simp only [mem_Ico, mem_Ioc] at h h'
    omega
  rw [sum_add_distrib, h1, h2, h3, sum_union h4]

private theorem sum_antisymm (F : ℤ → ℤ → V) (hF : ∀ a b, F a b = -F b a) (s : Finset ℤ) :
    ∑ a ∈ s, ∑ b ∈ s, F a b = 0 := by
  have h : ∑ a ∈ s, ∑ b ∈ s, F a b = -∑ a ∈ s, ∑ b ∈ s, F a b := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun b _ => hF b a
  rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h
  exact (smul_eq_zero.1 h).resolve_left two_ne_zero

/-- `[∑_q ρ(q) ρ(-q), c'_k] = k c'_k - c'_k (N + 1)`. -/
theorem wave_creation (h : IsSeaFermions c c') (k : ℤ) (v : V) :
    waveEnergy h (c' k v)
      = c' k (waveEnergy h v) + (k : ℂ) • c' k v - (c' k (number h v) + c' k v) := by
  obtain ⟨M, ⟨⟨hv, hw⟩, hM⟩, hk⟩ := ((((h.eventually_isWindow v).and
    (h.eventually_isWindow (c' k v))).and (eventually_ge_atTop 0)).and
    (eventually_ge_atTop |k|)).exists
  have h1 := le_abs_self k
  have h2 := neg_abs_le k
  set Q := 2 * M + 1 with hQ
  set R := M + Q with hR
  -- the terms `F a b = c'_a c'_b c_{a+b-k} v`
  set F : ℤ → ℤ → V := fun a b => c' a (c' b (c (a + b - k) v)) with hF
  have hanti : ∀ a b, F a b = -F b a := fun a b => by
    simp only [hF]
    rw [h.c'_c', add_comm a b]
  have hrest : ∀ a ∈ (Icc (k - Q) (k + Q)).erase k,
      ∀ b ∈ Icc (-R) R \ Icc (k - Q) (k + Q), F a b = 0 := by
    intro a ha b hb
    rw [mem_erase, mem_Icc] at ha
    rw [Finset.mem_sdiff, mem_Icc, mem_Icc] at hb
    simp only [hF]
    by_cases hm : M < a + b - k
    · rw [hv.above _ hm, map_zero, map_zero]
    rcases lt_or_ge b (k - Q) with hlt | hge
    · rw [h.c'_c_of_ne (show a + b - k ≠ b by omega), hv.below b (by omega), map_zero, neg_zero,
        map_zero]
    · rw [h.c'_c', h.c'_c_of_ne (show a + b - k ≠ a by omega), hv.below a (by omega), map_zero,
        neg_zero, map_zero, neg_zero]
  have hk' : ∀ a ∈ (Icc (k - Q) (k + Q)).erase k, F a k = -c' k (occupation c c' a v) := by
    intro a _
    simp only [hF]
    rw [h.c'_c', occupation, mul_apply_eq_comp, show a + k - k = a by ring]
  -- one momentum
  have hterm : ∀ q ∈ Icc 1 Q, density h q (density h (-q) (c' k v))
      - c' k (density h q (density h (-q) v))
      = c' k v + ∑ b ∈ Icc (-R) R, (F (k - q) b + F (k + q) b) := by
    intro q hq
    rw [mem_Icc] at hq
    have hq0 : q ≠ 0 := by omega
    have e1 : density h q v = ∑ b ∈ Icc (-R) R, c' b (c (b - q) v) :=
      density_apply_eq_sum h hv hq0 (by omega) (by omega)
    have e2 : density h (-q) v = ∑ b ∈ Icc (-R) R, c' b (c (b - -q) v) :=
      density_apply_eq_sum h hv (neg_ne_zero.2 hq0) (by omega) (by omega)
    have s1 : c' (k - q) (density h q v) = ∑ b ∈ Icc (-R) R, F (k - q) b := by
      rw [e1, map_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [hF]
      rw [show k - q + b - k = b - q by ring]
    have s2 : c' (k + q) (density h (-q) v) = ∑ b ∈ Icc (-R) R, F (k + q) b := by
      rw [e2, map_sum]
      refine sum_congr rfl fun b _ => ?_
      simp only [hF]
      rw [show k + q + b - k = b - -q by ring]
    rw [density_creation h (neg_ne_zero.2 hq0), map_add, density_creation h hq0,
      ← sub_eq_add_neg k q, density_creation h hq0, sub_add_cancel, sum_add_distrib, ← s1, ← s2]
    abel
  -- all momenta together
  have hsum : ∑ q ∈ Icc 1 Q, ∑ b ∈ Icc (-R) R, (F (k - q) b + F (k + q) b)
      = -c' k (∑ a ∈ (Icc (k - Q) (k + Q)).erase k, occupation c c' a v) := by
    simp only [sum_add_distrib (s := Icc (-R) R)]
    rw [sum_sub_add (fun a => ∑ b ∈ Icc (-R) R, F a b), map_sum, ← sum_neg_distrib]
    have hsub : Icc (k - Q) (k + Q) ⊆ Icc (-R) R := Icc_subset_Icc (by omega) (by omega)
    have hkmem : k ∈ Icc (k - Q) (k + Q) := mem_Icc.2 (by omega)
    have split : ∀ a ∈ (Icc (k - Q) (k + Q)).erase k, ∑ b ∈ Icc (-R) R, F a b
        = F a k + ∑ b ∈ (Icc (k - Q) (k + Q)).erase k, F a b := by
      intro a ha
      rw [← sum_sdiff hsub, sum_eq_zero (hrest a ha), zero_add, add_sum_erase _ _ hkmem]
    rw [sum_congr rfl split, sum_add_distrib, sum_antisymm F hanti, add_zero]
    exact sum_congr rfl hk'
  have hocc : ∑ a ∈ (Icc (k - Q) (k + Q)).erase k, occupation c c' a v
      = number h v + ((1 - (k - Q) : ℤ) : ℂ) • v - occupation c c' k v := by
    rw [sum_erase_eq_sub (mem_Icc.2 (by omega)),
      sum_occupation_eq_number h hv hM (by omega) (by omega)]
  have hzero : c' k (occupation c c' k v) = 0 := by
    rw [occupation, mul_apply_eq_comp, h.c'_self]
  have total : waveEnergy h (c' k v) - c' k (waveEnergy h v)
      = (k : ℂ) • c' k v - (c' k (number h v) + c' k v) := by
    rw [waveEnergy_eq_sum h hw (Q := Q) (by omega), waveEnergy_eq_sum h hv (Q := Q) (by omega),
      map_sum, ← sum_sub_distrib, sum_congr rfl hterm, sum_add_distrib, hsum, sum_const,
      Int.card_Icc, hocc, map_sub, map_add, map_smul, hzero, sub_zero,
      ← Nat.cast_smul_eq_nsmul ℂ]
    have hc : (((Q + 1 - 1).toNat : ℕ) : ℂ) = (Q : ℂ) := by
      exact_mod_cast (show ((Q + 1 - 1).toNat : ℤ) = Q by omega)
    rw [hc]
    push_cast
    module
  rw [add_sub_assoc, ← total, add_sub_cancel]

/-! ### Particles and holes -/

/-- **Exchanging particles and holes**, `c_l ↔ c'_{1-l}`, turns a filled sea into a filled sea. -/
theorem particleHole (h : IsFilledSea c c' Ω) :
    IsFilledSea (fun l => c' (1 - l)) (fun l => c (1 - l)) Ω where
  anticomm_c k l := h.anticomm_c' _ _
  anticomm_c' k l := h.anticomm_c _ _
  anticomm k l := by
    rw [add_comm, h.anticomm]
    simp [eq_comm]
  finite_above v := by
    obtain ⟨B, hB⟩ := eventually_atBot.1 (h.finite_below v)
    filter_upwards [eventually_ge_atTop (1 - B)] with l hl
    exact hB _ (by omega)
  finite_below v := by
    obtain ⟨A, hA⟩ := eventually_atTop.1 (h.finite_above v)
    filter_upwards [eventually_le_atBot (1 - A)] with l hl
    exact hA _ (by omega)
  vacuum_c l hl := h.vacuum_c' _ (by omega)
  vacuum_c' l hl := h.vacuum_c _ (by omega)
  cyclic W hΩ hc hc' := h.cyclic W hΩ
    (fun l w hw => by simpa using hc' (1 - l) w hw)
    (fun l w hw => by simpa using hc (1 - l) w hw)

section ParticleHole

variable (h : IsSeaFermions c c')
  (h' : IsSeaFermions (fun l => c' (1 - l)) (fun l => c (1 - l)))

/-- The densities change their sign. -/
theorem density_particleHole (q : ℤ) (v : V) : density h' q v = -density h q v := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rw [density, density, dite_eq_left hq, dite_eq_left hq, finsumEnd_apply, finsumEnd_apply,
    ← finsum_neg_distrib,
    ← finsum_comp_equiv (Equiv.subLeft (1 - q))]
  refine finsum_congr fun m => ?_
  simp only [Equiv.subLeft_apply, mul_apply_eq_comp]
  rw [show 1 - (1 - q - m + q) = m by ring, show 1 - (1 - q - m) = m + q by ring,
    h.c_c' m (m + q), ite_eq_right (by omega), zero_sub]

theorem waveEnergy_particleHole (v : V) : waveEnergy h' v = waveEnergy h v := by
  rw [waveEnergy, waveEnergy, finsumEnd_apply, finsumEnd_apply]
  refine finsum_congr fun q => ?_
  split_ifs
  · rw [mul_apply_eq_comp, mul_apply_eq_comp, density_particleHole h h',
      density_particleHole h h', map_neg, neg_neg]
  · rfl

private theorem normalOccupation_particleHole (h : IsSeaFermions c c') (l : ℤ) (v : V) :
    normalOccupation (fun l => c' (1 - l)) (fun l => c (1 - l)) l v
      = -normalOccupation c c' (1 - l) v := by
  have e : occupation (fun l => c' (1 - l)) (fun l => c (1 - l)) l v
      = v - occupation c c' (1 - l) v := by
    simp only [occupation, mul_apply_eq_comp]
    rw [h.c_c', ite_eq_left rfl]
  rw [normalOccupation_apply, normalOccupation_apply, e]
  by_cases hl : l ≤ 0
  · rw [ite_eq_left hl, ite_eq_right (show ¬1 - l ≤ 0 by omega)]
    abel
  · rw [ite_eq_right hl, ite_eq_left (show 1 - l ≤ 0 by omega)]
    abel

/-- The number of particles changes its sign. -/
theorem number_particleHole (v : V) : number h' v = -number h v := by
  rw [number, number, finsumEnd_apply, finsumEnd_apply, ← finsum_neg_distrib,
    ← finsum_comp_equiv (Equiv.subLeft (1 : ℤ))]
  refine finsum_congr fun m => ?_
  rw [Equiv.subLeft_apply, normalOccupation_particleHole h, sub_sub_cancel]

end ParticleHole

/-- `[∑_q ρ(q) ρ(-q), c_k] = -k c_k + c_k N`, from `wave_creation` by particle-hole symmetry. -/
theorem wave_annihilation (h : IsFilledSea c c' Ω) (k : ℤ) (v : V) :
    waveEnergy h.toIsSeaFermions (c k v)
      = c k (waveEnergy h.toIsSeaFermions v) - (k : ℂ) • c k v
        + c k (number h.toIsSeaFermions v) := by
  have h' := (particleHole h).toIsSeaFermions
  have e := wave_creation h' (1 - k) v
  simp only [sub_sub_cancel] at e
  rw [waveEnergy_particleHole h.toIsSeaFermions h', waveEnergy_particleHole h.toIsSeaFermions h',
    number_particleHole h.toIsSeaFermions h', map_neg] at e
  rw [e]
  push_cast
  module

/-! ### Kronig's identity -/

/-- **Kronig's identity**: `H₀ = N(N + 1)/2 + ∑_{q>0} ρ(q) ρ(-q)`. -/
theorem kronig_identity (h : IsFilledSea c c' Ω) (v : V) :
    energy h.toIsSeaFermions v
      = (2 : ℂ)⁻¹ • (number h.toIsSeaFermions (number h.toIsSeaFermions v)
          + number h.toIsSeaFermions v) + waveEnergy h.toIsSeaFermions v := by
  set s := h.toIsSeaFermions with hs
  set K : Module.End ℂ V := energy s - (2 : ℂ)⁻¹ • (number s * number s + number s)
    - waveEnergy s with hK
  have hKv : ∀ w, K w = energy s w - (2 : ℂ)⁻¹ • (number s (number s w) + number s w)
      - waveEnergy s w := fun w => rfl
  have hΩ : IsWindow c c' Ω 0 := ⟨h.vacuum_c, fun l hl => h.vacuum_c' l (by omega)⟩
  have hzero : ∀ l ∈ Icc (-(0 : ℤ)) 0, normalOccupation c c' l Ω = 0 := by
    intro l hl
    have h0 : l = 0 := by
      rw [mem_Icc] at hl
      omega
    rw [h0, normalOccupation_apply, s.occupation_of_c'_eq_zero (h.vacuum_c' 0 le_rfl),
      ite_eq_left le_rfl, sub_self]
  have hN : number s Ω = 0 := by
    rw [number_eq_sum s hΩ le_rfl Subset.rfl, sum_eq_zero hzero]
  have hH : energy s Ω = 0 := by
    rw [energy_eq_sum s hΩ le_rfl Subset.rfl]
    exact sum_eq_zero fun l hl => by rw [hzero l hl, smul_zero]
  have hW : waveEnergy s Ω = 0 := by
    rw [waveEnergy_eq_sum s hΩ (Q := 0) (by omega), Icc_eq_empty (by omega), sum_empty]
  have hΩK : Ω ∈ LinearMap.ker K := by
    rw [LinearMap.mem_ker, hKv, hH, hN, hW, map_zero, add_zero, smul_zero, sub_zero, sub_zero]
  have hcK : ∀ k w, K (c k w) = c k (K w) := by
    intro k w
    have e : number s (number s (c k w))
        = c k (number s (number s w)) - (2 : ℂ) • c k (number s w) + c k w := by
      rw [number_annihilation s, map_sub, number_annihilation s, number_annihilation s]
      module
    rw [hKv, hKv, e, energy_annihilation s, number_annihilation s, wave_annihilation h, map_sub,
      map_sub, map_smul, map_add]
    module
  have hc'K : ∀ k w, K (c' k w) = c' k (K w) := by
    intro k w
    have e : number s (number s (c' k w))
        = c' k (number s (number s w)) + (2 : ℂ) • c' k (number s w) + c' k w := by
      rw [number_creation s, map_add, number_creation s, number_creation s]
      module
    rw [hKv, hKv, e, energy_creation s, number_creation s, wave_creation s, map_sub, map_sub,
      map_smul, map_add]
    module
  have htop := h.cyclic (LinearMap.ker K) hΩK
    (fun l w hw => by
      rw [LinearMap.mem_ker] at hw ⊢
      rw [hcK, hw, map_zero])
    (fun l w hw => by
      rw [LinearMap.mem_ker] at hw ⊢
      rw [hc'K, hw, map_zero])
  have hv : v ∈ LinearMap.ker K := htop ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, hKv, sub_sub, sub_eq_zero] at hv
  exact hv

end PhysicsMath.CondensedMatter.LuttingerLiquid
