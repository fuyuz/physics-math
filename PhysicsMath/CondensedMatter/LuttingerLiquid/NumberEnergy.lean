module

public import PhysicsMath.CondensedMatter.LuttingerLiquid.Densities

/-!
# The particle number and the energy above a filled sea

The number of particles and the energy of the fermions of `FilledSea.lean` relative to the filled
sea are the normal ordered sums `N = ∑_l (n_l - [l ≤ 0])` and `H₀ = ∑_l l (n_l - [l ≤ 0])`, that is
`N = ∑_{l>0} n_l - ∑_{l≤0} (1 - n_l)` and `H₀ = ∑_{l>0} l n_l + ∑_{l≤0} |l| (1 - n_l)`. The energy
is in units of `v 2π/L`.

## Physical assumptions
Those of `FilledSea.lean`. The **linear dispersion** `v · 2πl/L` of right movers is an input; for
electrons in a band it is an approximation near the Fermi surface, and the sea without a bottom is
part of this approximation.

## Main results
- `number_eq_sum`, `energy_eq_sum`: finitely many terms on every vector
- `number_creation`, `energy_creation` and the analogues for `c_k`
- `number_density_comm`: `[N, ρ(q)] = 0`
- `energy_density_commutator`: `[H₀, ρ(q)] = q ρ(q)`, the density wave of momentum `q` carries the
  energy `q`

## References
- J. M. Luttinger, *An Exactly Soluble Model of a Many-Fermion System*, J. Math. Phys. **4**,
  1154 (1963)
- D. C. Mattis, E. H. Lieb, *Exact Solution of a Many-Fermion System and Its Associated Boson
  Field*, J. Math. Phys. **6**, 304 (1965)
-/

@[expose] public section

open Filter Finset Function PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.LuttingerLiquid

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c c' : ℤ → Module.End ℂ V} {v : V}
  {k l q M : ℤ}

/-- The normal ordered occupation number `n_l - [l ≤ 0]`: the number of particles at a level above
zero, minus the number of holes at a level below. -/
def normalOccupation (c c' : ℤ → Module.End ℂ V) (l : ℤ) : Module.End ℂ V :=
  occupation c c' l - if l ≤ 0 then 1 else 0

theorem normalOccupation_apply (l : ℤ) (x : V) :
    normalOccupation c c' l x = occupation c c' l x - if l ≤ 0 then x else 0 := by
  rw [normalOccupation, LinearMap.sub_apply]
  split_ifs <;> rfl

theorem normalOccupation_eq_zero (h : IsSeaFermions c c') (hv : IsWindow c c' v M) (hM : 0 ≤ M)
    (hl : l ∉ Icc (-M) M) : normalOccupation c c' l v = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hl
  rw [normalOccupation_apply]
  rcases hl with hl | hl
  · rw [h.occupation_of_c'_eq_zero (hv.below l hl), ite_eq_left (by omega), sub_self]
  · rw [IsSeaFermions.occupation_of_c_eq_zero (hv.above l hl), ite_eq_right (by omega), sub_zero]

theorem IsSeaFermions.finite_normalOccupation (h : IsSeaFermions c c') (v : V) :
    (support fun l => normalOccupation c c' l v).Finite := by
  obtain ⟨M, hw, hM⟩ := ((h.eventually_isWindow v).and (eventually_ge_atTop 0)).exists
  refine (Icc (-M) M).finite_toSet.subset fun l hl => ?_
  by_contra hmem
  exact hl (normalOccupation_eq_zero h hw hM (by simpa using hmem))

theorem IsSeaFermions.finite_weighted (h : IsSeaFermions c c') (v : V) :
    (support fun l : ℤ => ((l : ℂ) • normalOccupation c c' l) v).Finite :=
  (h.finite_normalOccupation v).subset fun l hl h0 => hl (by simp [h0])

/-- The **number of particles** relative to the filled sea, `N = ∑_l (n_l - [l ≤ 0])`. -/
noncomputable def number (h : IsSeaFermions c c') : Module.End ℂ V :=
  finsumEnd (normalOccupation c c') h.finite_normalOccupation

/-- The **energy** relative to the filled sea, `H₀ = ∑_l l (n_l - [l ≤ 0])`, in units of
`v 2π/L`. -/
noncomputable def energy (h : IsSeaFermions c c') : Module.End ℂ V :=
  finsumEnd (fun l : ℤ => (l : ℂ) • normalOccupation c c' l) h.finite_weighted

theorem number_eq_sum (h : IsSeaFermions c c') (hv : IsWindow c c' v M) (hM : 0 ≤ M)
    {s : Finset ℤ} (hs : Icc (-M) M ⊆ s) :
    number h v = ∑ l ∈ s, normalOccupation c c' l v :=
  finsumEnd_apply_eq_sum fun _ hl =>
    normalOccupation_eq_zero h hv hM fun hmem => hl (hs hmem)

theorem energy_eq_sum (h : IsSeaFermions c c') (hv : IsWindow c c' v M) (hM : 0 ≤ M)
    {s : Finset ℤ} (hs : Icc (-M) M ⊆ s) :
    energy h v = ∑ l ∈ s, (l : ℂ) • normalOccupation c c' l v :=
  finsumEnd_apply_eq_sum fun l hl => by
    rw [LinearMap.smul_apply, normalOccupation_eq_zero h hv hM fun hmem => hl (hs hmem),
      smul_zero]

/-- The number of occupied levels of a large interval `[a, b]` is `N + 1 - a`. -/
theorem sum_occupation_eq_number (h : IsSeaFermions c c') (hv : IsWindow c c' v M) (hM : 0 ≤ M)
    {a b : ℤ} (ha : a ≤ -M) (hb : M ≤ b) :
    ∑ l ∈ Icc a b, occupation c c' l v = number h v + ((1 - a : ℤ) : ℂ) • v := by
  have hf : (Icc (-M) M).filter (· ≤ 0) = Icc (-M) 0 := by
    ext l
    simp only [mem_filter, mem_Icc]
    omega
  have hN : number h v
      = (∑ l ∈ Icc (-M) M, occupation c c' l v) - ((M + 1 : ℤ) : ℂ) • v := by
    rw [number_eq_sum h hv hM Subset.rfl]
    simp only [normalOccupation_apply, sum_sub_distrib]
    rw [← sum_filter, sum_const, hf, Int.card_Icc, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 2
    exact_mod_cast (show ((0 + 1 - -M).toNat : ℤ) = M + 1 by omega)
  rw [h.sum_occupation_eq hv hM ha hb, hN]
  push_cast
  module

theorem normalOccupation_creation (h : IsSeaFermions c c') (l k : ℤ) (v : V) :
    normalOccupation c c' l (c' k v)
      = c' k (normalOccupation c c' l v) + if l = k then c' k v else 0 := by
  have e : occupation c c' l (c' k v)
      = c' k (occupation c c' l v) + if l = k then c' k v else 0 := by
    simp only [occupation, mul_apply_eq_comp]
    rw [h.c_c', map_sub, h.c'_c' l k, sub_neg_eq_add, add_comm, apply_ite (c' l), map_zero]
    congr 1
    split_ifs with hlk
    · rw [hlk]
    · rfl
  rw [normalOccupation_apply, normalOccupation_apply, e, map_sub, apply_ite (c' k), map_zero]
  abel

theorem normalOccupation_annihilation (h : IsSeaFermions c c') (l k : ℤ) (v : V) :
    normalOccupation c c' l (c k v)
      = c k (normalOccupation c c' l v) - if l = k then c k v else 0 := by
  have e : occupation c c' l (c k v)
      = c k (occupation c c' l v) - if l = k then c k v else 0 := by
    simp only [occupation, mul_apply_eq_comp]
    rw [h.c_c l k, map_neg, h.c_c' k l]
    simp only [eq_comm (a := k)]
    split_ifs with hlk
    · rw [hlk]
      abel
    · abel
  rw [normalOccupation_apply, normalOccupation_apply, e, map_sub, apply_ite (c k), map_zero]
  abel

private theorem exists_window₂ (h : IsSeaFermions c c') (v w : V) (k : ℤ) :
    ∃ M, IsWindow c c' v M ∧ IsWindow c c' w M ∧ 0 ≤ M ∧ |k| ≤ M := by
  obtain ⟨M, ⟨⟨hv, hw⟩, hM⟩, hk⟩ := ((((h.eventually_isWindow v).and
    (h.eventually_isWindow w)).and (eventually_ge_atTop 0)).and
    (eventually_ge_atTop |k|)).exists
  exact ⟨M, hv, hw, hM, hk⟩

/-- `[N, c'_k] = c'_k`. -/
theorem number_creation (h : IsSeaFermions c c') (k : ℤ) (v : V) :
    number h (c' k v) = c' k (number h v) + c' k v := by
  obtain ⟨M, hv, hw, hM, hk⟩ := exists_window₂ h v (c' k v) k
  have hmem : k ∈ Icc (-M) M := mem_Icc.2 (abs_le.1 hk)
  rw [number_eq_sum h hv hM Subset.rfl, number_eq_sum h hw hM Subset.rfl, map_sum]
  simp only [normalOccupation_creation h, sum_add_distrib, sum_ite_eq', ite_eq_left hmem]

/-- `[N, c_k] = -c_k`. -/
theorem number_annihilation (h : IsSeaFermions c c') (k : ℤ) (v : V) :
    number h (c k v) = c k (number h v) - c k v := by
  obtain ⟨M, hv, hw, hM, hk⟩ := exists_window₂ h v (c k v) k
  have hmem : k ∈ Icc (-M) M := mem_Icc.2 (abs_le.1 hk)
  rw [number_eq_sum h hv hM Subset.rfl, number_eq_sum h hw hM Subset.rfl, map_sum]
  simp only [normalOccupation_annihilation h, sum_sub_distrib, sum_ite_eq', ite_eq_left hmem]

/-- `[H₀, c'_k] = k c'_k`. -/
theorem energy_creation (h : IsSeaFermions c c') (k : ℤ) (v : V) :
    energy h (c' k v) = c' k (energy h v) + (k : ℂ) • c' k v := by
  obtain ⟨M, hv, hw, hM, hk⟩ := exists_window₂ h v (c' k v) k
  have hmem : k ∈ Icc (-M) M := mem_Icc.2 (abs_le.1 hk)
  rw [energy_eq_sum h hv hM Subset.rfl, energy_eq_sum h hw hM Subset.rfl, map_sum]
  simp only [normalOccupation_creation h, smul_add, smul_ite, smul_zero, sum_add_distrib,
    sum_ite_eq', ite_eq_left hmem, map_smul]

/-- `[H₀, c_k] = -k c_k`. -/
theorem energy_annihilation (h : IsSeaFermions c c') (k : ℤ) (v : V) :
    energy h (c k v) = c k (energy h v) - (k : ℂ) • c k v := by
  obtain ⟨M, hv, hw, hM, hk⟩ := exists_window₂ h v (c k v) k
  have hmem : k ∈ Icc (-M) M := mem_Icc.2 (abs_le.1 hk)
  rw [energy_eq_sum h hv hM Subset.rfl, energy_eq_sum h hw hM Subset.rfl, map_sum]
  simp only [normalOccupation_annihilation h, smul_sub, smul_ite, smul_zero, sum_sub_distrib,
    sum_ite_eq', ite_eq_left hmem, map_smul]

/-- `[N, ρ(q)] = 0`: a density wave does not change the number of particles. -/
theorem number_density_comm (h : IsSeaFermions c c') (q : ℤ) (v : V) :
    number h (density h q v) = density h q (number h v) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  obtain ⟨M, hv, hw, hM, -⟩ := exists_window₂ h v (number h v) 0
  have h1 := le_abs_self q
  have h2 := abs_nonneg q
  rw [density_apply_eq_sum h hv hq (a := -M) (b := M + |q|) le_rfl (by omega),
    density_apply_eq_sum h hw hq (a := -M) (b := M + |q|) le_rfl (by omega), map_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [number_creation h, number_annihilation h, map_sub]
  abel

/-- **`[H₀, ρ(q)] = q ρ(q)`**: a density wave of momentum `q` has the energy `q`. -/
theorem energy_density_commutator (h : IsSeaFermions c c') (q : ℤ) (v : V) :
    energy h (density h q v) - density h q (energy h v) = (q : ℂ) • density h q v := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  obtain ⟨M, hv, hw, hM, -⟩ := exists_window₂ h v (energy h v) 0
  have h1 := le_abs_self q
  have h2 := abs_nonneg q
  rw [density_apply_eq_sum h hv hq (a := -M) (b := M + |q|) le_rfl (by omega),
    density_apply_eq_sum h hw hq (a := -M) (b := M + |q|) le_rfl (by omega), map_sum,
    smul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [energy_creation h, energy_annihilation h, map_sub, map_smul]
  push_cast
  module

end PhysicsMath.CondensedMatter.LuttingerLiquid
