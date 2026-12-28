module

public import PhysicsMath.GaugeTheory.Lattice.TwoDimensions.Peeling

/-!
# Two dimensions: the Wilson loop at every coupling

For a representation whose commutant consists of the scalars (an irreducible one) the rectangle of
area `A` in a planar box has

`⟨W_C⟩ = N · c(β)^A`, with `c(β) = ∫ tr ρ(g) w(g) dg / (N ∫ w(g) dg)`,

where `w` is the Boltzmann factor of one plaquette. This holds at every `β` and in every box that
contains the loop. The charges are confined whenever `|c(β)| < 1`.

The plaquettes of the rectangle are integrated out row by row from above; each one moves the loop
down across it and gives a factor `c(β)`.

## Physical assumptions
Those of `Lattice/Basic.lean`.

## Main results
- `expectation_wilsonLoop_rectangle`: `⟨W_C⟩ = N c(β)^(R T)`

## References
- K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10, 2445 (1974)
- R. Balian, J. M. Drouffe, C. Itzykson, *Gauge fields on a lattice. II. Gauge-invariant Ising
  model*, Phys. Rev. D 11, 2098 (1975)
-/

@[expose] public section

open Real MeasureTheory Matrix Finset PhysicsMath.Mathematics

namespace PhysicsMath.GaugeTheory.Lattice.Box

variable {G : Type*} [Group G] {N : ℕ} {ρ : G →* unitaryGroup (Fin N) ℂ} {β : ℝ} {L : ℕ}

/-! ### The links of the rectangle -/

section Links

variable (a : Site 2 L) (U : Edge 2 L → G)

/-- The horizontal link from `a + (i, j)`, and `1` if it leaves the box. -/
private def hLink (i j : ℕ) : G :=
  if h : (corner a 0 1 i j 0 : ℕ) < L then U ⟨(corner a 0 1 i j, 0), h⟩ else 1

/-- The vertical link from `a + (i, j)`, and `1` if it leaves the box. -/
private def vLink (i j : ℕ) : G :=
  if h : (corner a 0 1 i j 1 : ℕ) < L then U ⟨(corner a 0 1 i j, 1), h⟩ else 1

/-- The product of the `n` horizontal links from `a + (m, j)` on. -/
private def hRun (j m n : ℕ) : G := ((List.range' m n).map fun i => hLink a U i j).prod

/-- The product of the `n` vertical links from `a + (i, 0)` on. -/
private def vRun (i n : ℕ) : G := ((List.range n).map (vLink a U i)).prod

private theorem hRun_succ_right (j n : ℕ) :
    hRun a U j 0 (n + 1) = hRun a U j 0 n * hLink a U n j := by
  simp [hRun, List.range'_concat]

private theorem hRun_succ_left (j m n : ℕ) :
    hRun a U j m (n + 1) = hLink a U m j * hRun a U j (m + 1) n := by
  simp [hRun, List.range'_succ]

private theorem vRun_succ (i n : ℕ) : vRun a U i (n + 1) = vRun a U i n * vLink a U i n := by
  simp [vRun, List.range_succ]

/-- The loop of width `R` whose upper side is at height `t + 1` to the right of `k` and at height
`t` to the left of it. -/
private def stair (R t k : ℕ) : G :=
  hRun a U 0 0 R * vRun a U R (t + 1) * (hRun a U (t + 1) k (R - k))⁻¹ * (vLink a U k t)⁻¹
    * (hRun a U t 0 k)⁻¹ * (vRun a U 0 t)⁻¹

/-- The boundary of the rectangle of width `R` and height `t`. -/
private def loop (R t : ℕ) : G :=
  hRun a U 0 0 R * vRun a U R t * (hRun a U t 0 R)⁻¹ * (vRun a U 0 t)⁻¹

private theorem stair_zero (R t : ℕ) : stair a U R t 0 = loop a U R (t + 1) := by
  simp only [stair, loop, Nat.sub_zero, vRun_succ a U 0, _root_.mul_inv_rev, mul_assoc]
  simp [hRun]

private theorem stair_self (R t : ℕ) : stair a U R t R = loop a U R t := by
  simp only [stair, loop, Nat.sub_self, vRun_succ a U R]
  simp [hRun, mul_assoc]

private theorem loop_zero (R : ℕ) : loop a U R 0 = 1 := by simp [loop, vRun]

private theorem holonomy_rectangle {R T : ℕ} (hR : (a 0 : ℕ) + R ≤ L) (hT : (a 1 : ℕ) + T ≤ L) :
    holonomy U (rectangle a (μ := 0) (ν := 1) zero_ne_one hR hT) = loop a U R T := by
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  have hh : ∀ j, j ≤ T → holonomy U (sideμ a h01 hR j) = hRun a U j 0 R := fun j hj => by
    rw [hRun, ← List.range_eq_range', holonomy, sideμ, List.map_ofFn, ← List.ofFn_getElem_eq_map]
    refine congrArg List.prod (List.ext_getElem (by simp) fun i hi _ => ?_)
    have hiR : i < R := by simpa using hi
    have h : (corner a 0 1 i j 0 : ℕ) < L := by
      rw [val_corner_left a h01 (by omega)]; omega
    simp [stepValue, hLink, h]
  have hv : ∀ i, holonomy U (sideν a (0 : Fin 2) (ν := 1) hT i) = vRun a U i T := fun i => by
    rw [vRun, holonomy, sideν, List.map_ofFn, ← List.ofFn_getElem_eq_map]
    refine congrArg List.prod (List.ext_getElem (by simp) fun j hj _ => ?_)
    have hjT : j < T := by simpa using hj
    have h : (corner a 0 1 i j 1 : ℕ) < L := by
      rw [val_corner_right a (by omega)]; omega
    simp [stepValue, vLink, h]
  rw [rectangle, holonomy_append, holonomy_append, holonomy_append, holonomy_reversePath,
    holonomy_reversePath, hh 0 (Nat.zero_le _), hh T le_rfl, hv, hv, loop]

end Links

/-! ### Which links a product depends on -/

section Update

variable (a : Site 2 L) (U : Edge 2 L → G) {R T k t : ℕ} (hR : (a 0 : ℕ) + R ≤ L)
  (hT : (a 1 : ℕ) + T ≤ L) {e : Edge 2 L} (he : e.1 = (corner a 0 1 k (t + 1), 0)) (x : G)

include he in
private theorem vLink_update (i j : ℕ) : vLink a (Function.update U e x) i j = vLink a U i j := by
  unfold vLink
  split
  · refine Function.update_of_ne (fun h => ?_) _ _
    have h' := congrArg (fun e : Edge 2 L => e.1.2) h
    simp [he] at h'
  · rfl

include he in
private theorem vRun_update (i n : ℕ) : vRun a (Function.update U e x) i n = vRun a U i n :=
  congrArg List.prod (List.map_congr_left fun j _ => vLink_update a U he x i j)

include hR hT he in
private theorem hLink_update {i j : ℕ} (hk : k < R) (ht : t < T) (hi : i < R) (hj : j ≤ T)
    (h : j ≠ t + 1 ∨ i ≠ k) : hLink a (Function.update U e x) i j = hLink a U i j := by
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  unfold hLink
  split
  · refine Function.update_of_ne (fun h' => ?_) _ _
    have h'' : corner a 0 1 i j = corner a 0 1 k (t + 1) := by
      have := congrArg (fun e : Edge 2 L => e.1.1) h'
      simpa [he] using this
    have h0 := congrArg (fun y : Site 2 L => (y 0 : ℕ)) h''
    have h1 := congrArg (fun y : Site 2 L => (y 1 : ℕ)) h''
    simp only [val_corner_left a h01 (show (a 0 : ℕ) + i ≤ L by omega),
      val_corner_left a h01 (show (a 0 : ℕ) + k ≤ L by omega)] at h0
    simp only [val_corner_right a (show (a 1 : ℕ) + j ≤ L by omega),
      val_corner_right a (show (a 1 : ℕ) + (t + 1) ≤ L by omega)] at h1
    omega
  · rfl

include hR hT he in
private theorem hRun_update {j m n : ℕ} (hk : k < R) (ht : t < T) (hmn : m + n ≤ R) (hj : j ≤ T)
    (h : j ≠ t + 1 ∨ k < m) : hRun a (Function.update U e x) j m n = hRun a U j m n :=
  congrArg List.prod <| List.map_congr_left fun i hi => by
    rw [List.mem_range'_1] at hi
    exact hLink_update a U hR hT he x hk ht (by omega) hj (by omega)

end Update

/-! ### One plaquette of the rectangle -/

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [SecondCountableTopology G]

/-- The mean of the representation matrix over a link next to `α` and `γ`, with a class function
weight: the free link only contributes the factor of one plaquette. -/
private theorem integral_free_repMatrix (hρ : Continuous ρ)
    (hirr : ∀ M : Matrix (Fin N) (Fin N) ℂ, (∀ g, M * repMatrix ρ g = repMatrix ρ g * M) →
      ∃ c : ℂ, M = c • 1) (A B : G) (i j : Fin N) :
    ∫ g, (boltzmann ρ β g : ℂ) * repMatrix ρ (A * g * B) i j ∂haarProb G
      = plaquetteRatio ρ β * plaquetteIntegral ρ β * repMatrix ρ (A * B) i j := by
  have hint : ∀ k l, Integrable (fun g => (boltzmann ρ β g : ℂ) * repMatrix ρ g k l)
      (haarProb G) := fun k l =>
    ((Complex.continuous_ofReal.comp (continuous_boltzmann ρ hρ β)).mul
      ((continuous_repMatrix ρ hρ).matrix_elem k l)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hexp : ∀ g, (boltzmann ρ β g : ℂ) * repMatrix ρ (A * g * B) i j
      = ∑ l, ∑ k, (repMatrix ρ A i k * repMatrix ρ B l j)
          * ((boltzmann ρ β g : ℂ) * repMatrix ρ g k l) := fun g => by
    simp only [repMatrix_mul, Matrix.mul_apply, sum_mul, mul_sum]
    exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
  simp only [hexp]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun k _ => (hint k l).const_mul _]
  have hl : ∀ l, ∫ g, ∑ k, (repMatrix ρ A i k * repMatrix ρ B l j)
        * ((boltzmann ρ β g : ℂ) * repMatrix ρ g k l) ∂haarProb G
      = plaquetteRatio ρ β * plaquetteIntegral ρ β
        * (repMatrix ρ A i l * repMatrix ρ B l j) := fun l => by
    rw [integral_finsetSum _ fun k _ => (hint k l).const_mul _]
    simp only [integral_const_mul, integral_boltzmann_mul_repMatrix hρ hirr, mul_ite, mul_zero,
      sum_ite_eq', mem_univ, ite_true]
    ring
  simp only [hl, ← mul_sum, repMatrix_mul, Matrix.mul_apply]

/-- A free link that enters both the loop and the weight of one plaquette is integrated out: the
loop loses the plaquette and gains the factor `c(β) z`. -/
private theorem integral_free_loop (hρ : Continuous ρ)
    (hirr : ∀ M : Matrix (Fin N) (Fin N) ℂ, (∀ g, M * repMatrix ρ g = repMatrix ρ g * M) →
      ∃ c : ℂ, M = c • 1) {E : Type*} [Fintype E] [DecidableEq E] (e : E)
    {F : (E → G) → ℂ} (hF : Continuous F) (hFe : ∀ U x, F (Function.update U e x) = F U)
    {α γ A B : (E → G) → G} (hα : Continuous α) (hγ : Continuous γ) (hA : Continuous A)
    (hB : Continuous B) (hαe : ∀ U x, α (Function.update U e x) = α U)
    (hγe : ∀ U x, γ (Function.update U e x) = γ U)
    (hAe : ∀ U x, A (Function.update U e x) = A U)
    (hBe : ∀ U x, B (Function.update U e x) = B U) (i j : Fin N) :
    ∫ U, F U * ((boltzmann ρ β (α U * (U e)⁻¹ * γ U) : ℂ)
        * repMatrix ρ (A U * (α U * (U e)⁻¹ * γ U) * B U) i j) ∂haarPi G E
      = plaquetteRatio ρ β * plaquetteIntegral ρ β
        * ∫ U, repMatrix ρ (A U * B U) i j * F U ∂haarPi G E := by
  set Φ : (E → G) → G → ℂ := fun U g =>
    (boltzmann ρ β g : ℂ) * repMatrix ρ (A U * g * B U) i j with hΦ
  have hΦc : Continuous fun q : (E → G) × G => Φ q.1 q.2 :=
    (Complex.continuous_ofReal.comp ((continuous_boltzmann ρ hρ β).comp continuous_snd)).mul
      (((continuous_repMatrix ρ hρ).comp (((hA.comp continuous_fst).mul continuous_snd).mul
        (hB.comp continuous_fst))).matrix_elem i j)
  have hΦe : ∀ U x, Φ (Function.update U e x) = Φ U := fun U x => by
    funext g
    simp only [hΦ, hAe, hBe]
  refine (integral_free_coordinate e hF hFe hα hγ hαe hγe hΦc hΦe).trans ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [hΦ, integral_free_repMatrix hρ hirr]
  ring

/-- The plaquettes of the rectangle of width `R` that are left after the first `k` plaquettes of
the row `t` and everything above it have been removed. -/
private def remaining (a : Site 2 L) (R t k : ℕ) : Finset (Plaquette 2 L) :=
  (inside a R (t + 1)).filter fun q => (q.1.1 1 : ℕ) = a 1 + t → (a 0 : ℕ) + k ≤ q.1.1 0

private theorem remaining_zero (a : Site 2 L) (R t : ℕ) : remaining a R t 0 = inside a R (t + 1) :=
  filter_true_of_mem fun q hq _ => by
    rw [mem_inside] at hq
    omega

private theorem remaining_self (a : Site 2 L) (R t : ℕ) : remaining a R t R = inside a R t := by
  ext q
  simp only [remaining, mem_filter, mem_inside]
  omega

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
private theorem continuous_hLink (a : Site 2 L) (i j : ℕ) :
    Continuous fun U : Edge 2 L → G => hLink a U i j := by
  unfold hLink
  split
  exacts [continuous_apply _, continuous_const]

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
private theorem continuous_vLink (a : Site 2 L) (i j : ℕ) :
    Continuous fun U : Edge 2 L → G => vLink a U i j := by
  unfold vLink
  split
  exacts [continuous_apply _, continuous_const]

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem continuous_hRun (a : Site 2 L) (j m n : ℕ) :
    Continuous fun U : Edge 2 L → G => hRun a U j m n :=
  continuous_list_prod _ fun i _ => continuous_hLink a i j

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
private theorem continuous_vRun (a : Site 2 L) (i n : ℕ) :
    Continuous fun U : Edge 2 L → G => vRun a U i n :=
  continuous_list_prod _ fun j _ => continuous_vLink a i j

/-- Removing the plaquette `k` of the row `t` moves the loop down across it. -/
private theorem integral_stair (hρ : Continuous ρ)
    (hirr : ∀ M : Matrix (Fin N) (Fin N) ℂ, (∀ g, M * repMatrix ρ g = repMatrix ρ g * M) →
      ∃ c : ℂ, M = c • 1) (a : Site 2 L) {R T k t : ℕ} (hR : (a 0 : ℕ) + R ≤ L)
    (hT : (a 1 : ℕ) + T ≤ L) (hk : k < R) (ht : t < T) (i j : Fin N) :
    ∫ U, repMatrix ρ (stair a U R t k) i j * weightOn ρ β (remaining a R t k) U
        ∂haarPi G (Edge 2 L)
      = plaquetteRatio ρ β * plaquetteIntegral ρ β
        * ∫ U, repMatrix ρ (stair a U R t (k + 1)) i j
            * weightOn ρ β (remaining a R t (k + 1)) U ∂haarPi G (Edge 2 L) := by
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  have h10 : (1 : Fin 2) ≠ 0 := one_ne_zero
  -- The plaquette and its upper edge.
  have hx0 : (corner a 0 1 k t 0 : ℕ) = a 0 + k := val_corner_left a h01 (by omega)
  have hx1 : (corner a 0 1 k t 1 : ℕ) = a 1 + t := val_corner_right a (by omega)
  set p : Plaquette 2 L := ⟨(corner a 0 1 k t, 0, 1), Fin.zero_lt_one, by dsimp only; omega,
    by dsimp only; omega⟩ with hp
  have htop : (corner a 0 1 k (t + 1) 0 : ℕ) < L := by
    rw [val_corner_left a h01 (by omega)]; omega
  set e : Edge 2 L := ⟨(corner a 0 1 k (t + 1), 0), htop⟩ with he
  have hsx : shift (corner a 0 1 k t) 0 = corner a 0 1 (k + 1) t :=
    shift_corner_left a h01 (by omega)
  have hsy : shift (corner a 0 1 k t) 1 = corner a 0 1 k (t + 1) :=
    shift_corner_right a (by omega)
  have hpS : p ∈ remaining a R t k := by
    simp only [remaining, mem_filter, mem_inside, hp]
    omega
  have herase : (remaining a R t k).erase p = remaining a R t (k + 1) := by
    ext q
    have hqp : q = p ↔ (q.1.1 0 : ℕ) = a 0 + k ∧ (q.1.1 1 : ℕ) = a 1 + t := by
      refine ⟨fun h => h ▸ ⟨hx0, hx1⟩, fun h => Subtype.ext (Prod.ext (funext fun i => Fin.ext ?_)
        (Prod.ext (dir_eq q).1 (dir_eq q).2))⟩
      exact (Fin.forall_fin_two (p := fun i => (q.1.1 i : ℕ) = corner a 0 1 k t i)).mpr
        ⟨h.1.trans hx0.symm, h.2.trans hx1.symm⟩ i
    simp only [remaining, mem_erase, mem_filter, mem_inside, Ne, hqp]
    omega
  have hfree : ∀ q ∈ remaining a R t (k + 1), e ∉ pathSupport ((boxLattice 2 L).boundary q) :=
    fun q hq h => by
      have h1 := (mem_boundary_coords h).1 rfl
      simp only [he, val_corner_left a h01 (show (a 0 : ℕ) + k ≤ L by omega),
        val_corner_right a (show (a 1 : ℕ) + (t + 1) ≤ L by omega)] at h1
      simp only [remaining, mem_filter, mem_inside] at hq
      omega
  -- Split off the factor of the plaquette and integrate over the upper edge.
  set α : (Edge 2 L → G) → G := fun U => hLink a U k t * vLink a U (k + 1) t with hα
  set γ : (Edge 2 L → G) → G := fun U => (vLink a U k t)⁻¹ with hγ
  set A : (Edge 2 L → G) → G := fun U => hRun a U 0 0 R * vRun a U R (t + 1)
    * (hRun a U (t + 1) (k + 1) (R - (k + 1)))⁻¹ * (α U)⁻¹ with hA
  set B : (Edge 2 L → G) → G := fun U => (hRun a U t 0 k)⁻¹ * (vRun a U 0 t)⁻¹ with hB
  have hUe : ∀ U : Edge 2 L → G, hLink a U k (t + 1) = U e := fun U => dite_eq_left htop
  have hP : ∀ U : Edge 2 L → G,
      holonomy U ((boxLattice 2 L).boundary p) = α U * (U e)⁻¹ * γ U := fun U => by
    have h1 : (corner a 0 1 (k + 1) t 1 : ℕ) < L := by
      rw [val_corner_right a (by omega)]; omega
    have h2 : (corner a 0 1 k t 0 : ℕ) < L := by omega
    have h3 : (corner a 0 1 k t 1 : ℕ) < L := by omega
    simp [boxLattice, plaquetteBoundary, hp, stepValue, hα, hγ, hLink, vLink, h1, h2, h3, hsx,
      hsy, he, mul_assoc]
  have hstair : ∀ U, stair a U R t k = A U * holonomy U ((boxLattice 2 L).boundary p) * B U := by
    intro U
    have hrk : R - k = (R - (k + 1)) + 1 := by omega
    rw [hP, ← hUe U, stair, hrk, hRun_succ_left]
    simp only [hA, hB, hα, hγ, _root_.mul_inv_rev]
    group
  have hstair' : ∀ U, stair a U R t (k + 1) = A U * B U := fun U => by
    simp only [stair, hA, hB, hα, hRun_succ_right, _root_.mul_inv_rev]
    group
  have hvL : ∀ (U : Edge 2 L → G) x i j, vLink a (Function.update U e x) i j = vLink a U i j :=
    fun U x => vLink_update a U (k := k) (t := t) (e := e) rfl x
  have hvR : ∀ (U : Edge 2 L → G) x i n, vRun a (Function.update U e x) i n = vRun a U i n :=
    fun U x => vRun_update a U (k := k) (t := t) (e := e) rfl x
  have hhL : ∀ (U : Edge 2 L → G) x, hLink a (Function.update U e x) k t = hLink a U k t :=
    fun U x => hLink_update a U hR hT (e := e) rfl x hk ht hk (by omega) (.inl (by omega))
  have hhR : ∀ (U : Edge 2 L → G) x j m n, m + n ≤ R → j ≤ T → j ≠ t + 1 ∨ k < m →
      hRun a (Function.update U e x) j m n = hRun a U j m n := fun U x _ _ _ h1 h2 h3 =>
    hRun_update a U hR hT (e := e) rfl x hk ht h1 h2 h3
  have hαe : ∀ U x, α (Function.update U e x) = α U := fun U x => by simp only [hα, hhL, hvL]
  have hγe : ∀ U x, γ (Function.update U e x) = γ U := fun U x => by simp only [hγ, hvL]
  have hAe : ∀ U x, A (Function.update U e x) = A U := fun U x => by
    simp only [hA, hvR, hαe,
      hhR U x 0 0 R (by omega) (Nat.zero_le _) (.inl (by omega)),
      hhR U x (t + 1) (k + 1) (R - (k + 1)) (by omega) (by omega) (.inr (by omega))]
  have hBe : ∀ U x, B (Function.update U e x) = B U := fun U x => by
    simp only [hB, hvR, hhR U x t 0 k (by omega) (by omega) (.inl (by omega))]
  have hαc : Continuous α := (continuous_hLink a k t).mul (continuous_vLink a (k + 1) t)
  have hγc : Continuous γ := (continuous_vLink a k t).inv
  have hAc : Continuous A := (((continuous_hRun a 0 0 R).mul (continuous_vRun a R (t + 1))).mul
    (continuous_hRun a (t + 1) (k + 1) (R - (k + 1))).inv).mul hαc.inv
  have hBc : Continuous B := (continuous_hRun a t 0 k).inv.mul (continuous_vRun a 0 t).inv
  have hsplit : ∀ U, repMatrix ρ (stair a U R t k) i j * weightOn ρ β (remaining a R t k) U
      = weightOn ρ β (remaining a R t (k + 1)) U
        * ((boltzmann ρ β (α U * (U e)⁻¹ * γ U) : ℂ)
          * repMatrix ρ (A U * (α U * (U e)⁻¹ * γ U) * B U) i j) := fun U => by
    rw [hstair, weightOn, ← mul_prod_erase _ _ hpS, herase, ← weightOn, ← hP]
    ring
  rw [integral_congr_ae (ae_of_all _ hsplit), integral_free_loop hρ hirr e
    (continuous_weightOn hρ _) (weightOn_update hfree) hαc hγc hAc hBc hαe hγe hAe hBe]
  simp only [hstair']

/-! ### The loop -/

/-- The integral of the loop against the plaquettes of the rectangle. -/
private theorem integral_loop (hρ : Continuous ρ)
    (hirr : ∀ M : Matrix (Fin N) (Fin N) ℂ, (∀ g, M * repMatrix ρ g = repMatrix ρ g * M) →
      ∃ c : ℂ, M = c • 1) (a : Site 2 L) {R T : ℕ} (hR : (a 0 : ℕ) + R ≤ L)
    (hT : (a 1 : ℕ) + T ≤ L) (i j : Fin N) {t : ℕ} (ht : t ≤ T) :
    ∫ U, repMatrix ρ (loop a U R t) i j * weightOn ρ β (inside a R t) U ∂haarPi G (Edge 2 L)
      = (plaquetteRatio ρ β * plaquetteIntegral ρ β) ^ (R * t) * (1 : Matrix _ _ ℂ) i j := by
  induction t with
  | zero =>
    have h : inside a R 0 = ∅ := eq_empty_of_forall_notMem fun q hq => by
      rw [mem_inside] at hq
      omega
    simp [loop_zero, h, weightOn]
  | succ t ih =>
    have hrow : ∀ k ≤ R, ∫ U, repMatrix ρ (stair a U R t 0) i j
          * weightOn ρ β (remaining a R t 0) U ∂haarPi G (Edge 2 L)
        = (plaquetteRatio ρ β * plaquetteIntegral ρ β) ^ k
          * ∫ U, repMatrix ρ (stair a U R t k) i j * weightOn ρ β (remaining a R t k) U
              ∂haarPi G (Edge 2 L) := by
      intro k hk
      induction k with
      | zero => rw [pow_zero, one_mul]
      | succ k ihk =>
        rw [ihk (by omega), integral_stair hρ hirr a hR hT (by omega) (by omega : t < T)]
        ring
    have h := hrow R le_rfl
    simp only [stair_zero, stair_self, remaining_zero, remaining_self] at h
    rw [h, ih (by omega), ← mul_assoc, ← pow_add, Nat.mul_succ, add_comm R]

/-- The rectangle of width `R` and height `T` contains `R T` plaquettes. -/
private theorem card_inside (a : Site 2 L) {R T : ℕ} (hR : (a 0 : ℕ) + R ≤ L)
    (hT : (a 1 : ℕ) + T ≤ L) : (inside a R T).card = R * T := by
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  have h0 : ∀ i < R, ∀ j < T, (corner a 0 1 i j 0 : ℕ) = a 0 + i
      ∧ (corner a 0 1 i j 1 : ℕ) = a 1 + j := fun i hi j hj =>
    ⟨val_corner_left a h01 (by omega), val_corner_right a (by omega)⟩
  set f : Fin R × Fin T → Plaquette 2 L := fun q =>
    ⟨(corner a 0 1 q.1 q.2, 0, 1), Fin.zero_lt_one,
      by dsimp only; rw [(h0 _ q.1.2 _ q.2.2).1]; omega,
      by dsimp only; rw [(h0 _ q.1.2 _ q.2.2).2]; omega⟩ with hf
  have himage : inside a R T = univ.image f := by
    ext p
    simp only [mem_inside, mem_image, mem_univ, true_and]
    constructor
    · intro hp
      refine ⟨(⟨p.1.1 0 - a 0, by omega⟩, ⟨p.1.1 1 - a 1, by omega⟩), Subtype.ext
        (Prod.ext (funext fun i => Fin.ext ?_) (Prod.ext (dir_eq p).1.symm (dir_eq p).2.symm))⟩
      have h := h0 (p.1.1 0 - a 0) (by omega) (p.1.1 1 - a 1) (by omega)
      exact (Fin.forall_fin_two (p := fun i => (corner a 0 1 (p.1.1 0 - a 0) (p.1.1 1 - a 1) i : ℕ)
        = p.1.1 i)).mpr ⟨by omega, by omega⟩ i
    · rintro ⟨q, rfl⟩
      have h := h0 _ q.1.2 _ q.2.2
      simp only [hf, h.1, h.2]
      omega
  have hinj : Function.Injective f := fun q q' h => by
    have h1 := congrArg (fun p : Plaquette 2 L => (p.1.1 0 : ℕ)) h
    have h2 := congrArg (fun p : Plaquette 2 L => (p.1.1 1 : ℕ)) h
    simp only [hf, (h0 _ q.1.2 _ q.2.2).1, (h0 _ q'.1.2 _ q'.2.2).1] at h1
    simp only [hf, (h0 _ q.1.2 _ q.2.2).2, (h0 _ q'.1.2 _ q'.2.2).2] at h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  rw [himage, card_image_of_injective _ hinj]
  simp

/-- **The Wilson loop in two dimensions**: for a representation whose commutant consists of the
scalars, a rectangle of area `R T` has `⟨W_C⟩ = N c(β)^(R T)`, at every coupling and in every box
that contains it. -/
theorem expectation_wilsonLoop_rectangle (hρ : Continuous ρ)
    (hirr : ∀ M : Matrix (Fin N) (Fin N) ℂ, (∀ g, M * repMatrix ρ g = repMatrix ρ g * M) →
      ∃ c : ℂ, M = c • 1) (a : Site 2 L) {R T : ℕ} (hR : (a 0 : ℕ) + R ≤ L)
    (hT : (a 1 : ℕ) + T ≤ L) :
    expectation ρ (boxLattice 2 L) β
        (wilsonLoop ρ (rectangle a (μ := 0) (ν := 1) zero_ne_one hR hT))
      = N * plaquetteRatio ρ β ^ (R * T) := by
  set z := plaquetteIntegral ρ β with hz
  set C := rectangle a (μ := 0) (ν := 1) zero_ne_one hR hT with hC
  have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast (plaquetteIntegral_pos hρ).ne'
  have hentc : ∀ i : Fin N, Continuous fun U : Edge 2 L → G =>
      repMatrix ρ (holonomy U C) i i := fun i =>
    ((continuous_repMatrix ρ hρ).comp (continuous_holonomy _)).matrix_elem i i
  -- The plaquettes outside the rectangle give one factor each, those inside move the loop.
  have hdiag : ∀ i : Fin N, ∫ U, repMatrix ρ (holonomy U C) i i * weightOn ρ β univ U
        ∂haarPi G (Edge 2 L)
      = (z : ℂ) ^ (univ \ inside a R T).card * (plaquetteRatio ρ β * z) ^ (R * T) := fun i => by
    rw [integral_outside a hR hT hρ (hentc i) (fun e he U x => by
      rw [holonomy_eq_of_eqOn_pathSupport (U' := U) fun e' he' =>
        Function.update_of_ne (ne_of_mem_of_not_mem he' he) _ _]) univ (subset_univ _)]
    simp only [hC, holonomy_rectangle]
    rw [integral_loop hρ hirr a hR hT i i le_rfl, one_apply_eq, mul_one]
  have hnum : ∫ U, weight ρ (boxLattice 2 L) β U • wilsonLoop ρ C U ∂haarPi G (Edge 2 L)
      = N * ((z : ℂ) ^ (univ \ inside a R T).card * (plaquetteRatio ρ β * z) ^ (R * T)) := by
    have h : ∀ U, weight ρ (boxLattice 2 L) β U • wilsonLoop ρ C U
        = ∑ i, repMatrix ρ (holonomy U C) i i * weightOn ρ β univ U := fun U => by
      rw [wilsonLoop, character, Matrix.trace, Complex.real_smul, weight, weightOn,
        Complex.ofReal_prod, mul_comm, sum_mul]
      rfl
    simp only [h]
    rw [integral_finsetSum _ fun i _ => ((hentc i).fun_mul
      (continuous_weightOn hρ _)).integrable_of_hasCompactSupport (.of_compactSpace _)]
    simp [hdiag]
  have hcard : (univ \ inside a R T).card + R * T = Fintype.card (Plaquette 2 L) := by
    rw [← card_inside a hR hT, card_sdiff_add_card_eq_card (subset_univ _), card_univ]
  rw [expectation, hnum, partition_eq_pow hρ, ← hcard, ← hz, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow, pow_add, mul_pow]
  field_simp

end PhysicsMath.GaugeTheory.Lattice.Box
