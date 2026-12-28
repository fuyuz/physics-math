module

public import PhysicsMath.GaugeTheory.Lattice.Box
public import PhysicsMath.GaugeTheory.Lattice.StrongCoupling

/-!
# Two dimensions: integrating out the plaquettes one after the other

In a planar box with free boundary conditions there is always a plaquette with an edge that belongs
to no other one that is left. Its integral can be done first.

## Physical assumptions
Those of `Lattice/Basic.lean`.

## Main results
- `integral_peel`: a plaquette with a free edge is integrated out
- `integral_outside`: the plaquettes outside a rectangle give one factor each
- `partition_eq_pow`: `Z = z^(number of plaquettes)`, with `z` the integral for one plaquette

## References
- K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10, 2445 (1974)
- R. Balian, J. M. Drouffe, C. Itzykson, *Gauge fields on a lattice. II. Gauge-invariant Ising
  model*, Phys. Rev. D 11, 2098 (1975)
-/

@[expose] public section

open Real MeasureTheory Matrix Finset PhysicsMath.Mathematics

namespace PhysicsMath.GaugeTheory.Lattice.Box

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {N : ℕ} {ρ : G →* unitaryGroup (Fin N) ℂ} {β : ℝ} {L : ℕ}

/-! ### One plaquette -/

variable (ρ β) in
/-- The integral of the Boltzmann factor of one plaquette. -/
noncomputable def plaquetteIntegral : ℝ := ∫ g, boltzmann ρ β g ∂haarProb G

variable (ρ β) in
/-- The mean of `tr ρ / N` in the state of a single plaquette. -/
noncomputable def plaquetteRatio : ℂ :=
  (∫ g, (boltzmann ρ β g : ℂ) * character ρ g ∂haarProb G) / (N * plaquetteIntegral ρ β)

omit [SecondCountableTopology G] in
theorem plaquetteIntegral_pos (hρ : Continuous ρ) : 0 < plaquetteIntegral ρ β :=
  integral_exp_pos
    ((continuous_boltzmann ρ hρ β).integrable_of_hasCompactSupport (.of_compactSpace _))

/-- The matrix `∫ w(g) ρ(g) dg` is a multiple of the unit matrix. -/
theorem integral_boltzmann_mul_repMatrix (hρ : Continuous ρ)
    (hirr : ∀ M : Matrix (Fin N) (Fin N) ℂ, (∀ g, M * repMatrix ρ g = repMatrix ρ g * M) →
      ∃ c : ℂ, M = c • 1) (k l : Fin N) :
    ∫ g, (boltzmann ρ β g : ℂ) * repMatrix ρ g k l ∂haarProb G
      = if k = l then plaquetteRatio ρ β * plaquetteIntegral ρ β else 0 := by
  have hint : ∀ f : G → ℂ, Continuous f → Integrable f (haarProb G) := fun f hf =>
    hf.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw : Continuous fun g => (boltzmann ρ β g : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_boltzmann ρ hρ β)
  have hent : ∀ k l, Continuous fun g => repMatrix ρ g k l := fun k l =>
    (continuous_repMatrix ρ hρ).matrix_elem k l
  set M : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun k l => ∫ g, (boltzmann ρ β g : ℂ) * repMatrix ρ g k l ∂haarProb G with hM
  have hcomm : ∀ h, M * repMatrix ρ h = repMatrix ρ h * M := fun h => by
    ext i j
    have h1 : (M * repMatrix ρ h) i j
        = ∫ g, (boltzmann ρ β g : ℂ) * repMatrix ρ (g * h) i j ∂haarProb G := by
      simp only [repMatrix_mul, Matrix.mul_apply (M := repMatrix ρ _), mul_sum, hM,
        Matrix.mul_apply, of_apply, ← mul_assoc, ← integral_mul_const]
      exact (integral_finsetSum _ fun m _ => hint _ ((hw.mul (hent i m)).mul_const _)).symm
    have h2 : (repMatrix ρ h * M) i j
        = ∫ g, (boltzmann ρ β g : ℂ) * repMatrix ρ (h * g) i j ∂haarProb G := by
      simp only [repMatrix_mul, Matrix.mul_apply, mul_sum, hM, of_apply, mul_left_comm,
        ← integral_const_mul]
      exact (integral_finsetSum _ fun m _ => hint _
        (hw.mul (continuous_const.mul (hent m j)))).symm
    rw [h1, h2, ← integral_mul_left_eq_self
      (fun g => (boltzmann ρ β g : ℂ) * repMatrix ρ (g * h) i j) h,
      ← integral_mul_right_eq_self
      (fun g => (boltzmann ρ β (h * g) : ℂ) * repMatrix ρ (h * g * h) i j) h⁻¹]
    refine integral_congr_ae (ae_of_all _ fun g => ?_)
    simp only [← mul_assoc, boltzmann_conj, inv_mul_cancel_right]
  obtain ⟨c, hc⟩ := hirr M hcomm
  have htr : M.trace = plaquetteRatio ρ β * plaquetteIntegral ρ β * N := by
    have h1 : M.trace = ∫ g, (boltzmann ρ β g : ℂ) * character ρ g ∂haarProb G := by
      simp only [Matrix.trace, diag_apply, hM, of_apply, character, mul_sum]
      exact (integral_finsetSum _ fun m _ => hint _ (hw.mul (hent m m))).symm
    rcases eq_or_ne N 0 with hN | hN
    · subst hN
      simp [Matrix.trace]
    have hz : (plaquetteIntegral ρ β : ℂ) ≠ 0 := by
      exact_mod_cast (plaquetteIntegral_pos hρ).ne'
    have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    rw [h1, plaquetteRatio]
    field_simp
  change M k l = _
  rcases eq_or_ne N 0 with hN | hN
  · exact absurd k.isLt (by omega)
  have hcv : c = plaquetteRatio ρ β * plaquetteIntegral ρ β := by
    rw [hc, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at htr
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr hN) htr
  rw [hc, hcv, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-! ### Integrating out one edge -/

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- If `P` contains the link `U_e` once, inverted, and `F` does not contain it, then `P` is
distributed like a single link and independently of `F`. -/
theorem integral_free_edge (e : E) {F : (E → G) → ℂ} (hF : Continuous F)
    (hFe : ∀ U x, F (Function.update U e x) = F U) {α γ : (E → G) → G} (hα : Continuous α)
    (hγ : Continuous γ) (hαe : ∀ U x, α (Function.update U e x) = α U)
    (hγe : ∀ U x, γ (Function.update U e x) = γ U) {Φ : (E → G) → G → ℂ}
    (hΦ : Continuous fun p : (E → G) × G => Φ p.1 p.2)
    (hΦe : ∀ U x, Φ (Function.update U e x) = Φ U) :
    ∫ U, F U * Φ U (α U * (U e)⁻¹ * γ U) ∂haarPi G E
      = ∫ U, F U * ∫ g, Φ U g ∂haarProb G ∂haarPi G E := by
  have hP : Continuous fun U : E → G => α U * (U e)⁻¹ * γ U := by fun_prop
  rw [integral_update e (f := fun U => F U * Φ U (α U * (U e)⁻¹ * γ U))
    (hF.mul (hΦ.comp (continuous_id.prodMk hP)))]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  simp only [hFe, hαe, hγe, hΦe, Function.update_self]
  rw [integral_const_mul,
    integral_inv_eq_self (fun x => Φ U (α U * x * γ U)) (haarProb G)]
  simp only [mul_assoc]
  rw [integral_mul_right_eq_self (fun x => Φ U (α U * x)) (γ U),
    integral_mul_left_eq_self (Φ U) (α U)]

/-! ### The planar box -/

theorem dir_eq (q : Plaquette 2 L) : q.1.2.1 = 0 ∧ q.1.2.2 = 1 := by
  have h := q.2.1
  omega

theorem nodup_boundary (p : Plaquette 2 L) :
    (((boxLattice 2 L).boundary p).map Prod.fst).Nodup := by
  have hshift : ∀ κ : Fin 2, (p.1.1 κ : ℕ) < L → shift p.1.1 κ ≠ p.1.1 := fun κ h h' => by
    have h1 := val_shift_apply_self p.1.1 h
    rw [h'] at h1
    omega
  obtain ⟨h0, h1⟩ := dir_eq p
  have hx0 := hshift 0 (h0 ▸ p.2.2.1)
  have hx1 := hshift 1 (h1 ▸ p.2.2.2)
  simp [boxLattice, plaquetteBoundary, Subtype.ext_iff, Prod.ext_iff, h0, h1, hx0, hx1.symm]

/-- The plaquettes that contain a horizontal edge lie above or below it, those that contain a
vertical edge to its right or left. -/
theorem mem_boundary_coords {e : Edge 2 L} {q : Plaquette 2 L}
    (h : e ∈ pathSupport ((boxLattice 2 L).boundary q)) :
    (e.1.2 = 0 → (e.1.1 0 : ℕ) = q.1.1 0
        ∧ ((e.1.1 1 : ℕ) = q.1.1 1 ∨ (e.1.1 1 : ℕ) = q.1.1 1 + 1))
      ∧ (e.1.2 = 1 → (e.1.1 1 : ℕ) = q.1.1 1
        ∧ ((e.1.1 0 : ℕ) = q.1.1 0 ∨ (e.1.1 0 : ℕ) = q.1.1 0 + 1)) := by
  obtain ⟨h0, h1⟩ := dir_eq q
  have hq0 : (q.1.1 0 : ℕ) < L := h0 ▸ q.2.2.1
  have hq1 : (q.1.1 1 : ℕ) < L := h1 ▸ q.2.2.2
  have h10 : (1 : Fin 2) ≠ 0 := one_ne_zero
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  simp only [pathSupport, boxLattice, plaquetteBoundary, List.map_cons, List.map_nil,
    List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [h0, h1, val_shift_apply_self, shift_apply_of_ne, hq0, hq1, h10, h01]

/-- The product of the Boltzmann factors of the plaquettes in `S`. -/
noncomputable def weightOn (ρ : G →* unitaryGroup (Fin N) ℂ) (β : ℝ)
    (S : Finset (Plaquette 2 L)) (U : Edge 2 L → G) : ℂ :=
  ∏ p ∈ S, (boltzmann ρ β (holonomy U ((boxLattice 2 L).boundary p)) : ℂ)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem continuous_weightOn (hρ : Continuous ρ) (S : Finset (Plaquette 2 L)) :
    Continuous (weightOn ρ β S) :=
  continuous_finsetProd _ fun _ _ => Complex.continuous_ofReal.comp
    ((continuous_boltzmann ρ hρ β).comp (continuous_holonomy _))

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
theorem weightOn_update {S : Finset (Plaquette 2 L)} {e : Edge 2 L}
    (h : ∀ q ∈ S, e ∉ pathSupport ((boxLattice 2 L).boundary q)) (U : Edge 2 L → G) (x : G) :
    weightOn ρ β S (Function.update U e x) = weightOn ρ β S U :=
  prod_congr rfl fun q hq => by
    rw [holonomy_eq_of_eqOn_pathSupport (U' := U)
      fun e' he' => Function.update_of_ne (ne_of_mem_of_not_mem he' (h q hq)) _ _]

/-- A plaquette with a link that no other factor contains is integrated out. -/
theorem integral_peel (hρ : Continuous ρ) {S : Finset (Plaquette 2 L)}
    {p : Plaquette 2 L} (hp : p ∈ S) {e : Edge 2 L}
    (he : e ∈ pathSupport ((boxLattice 2 L).boundary p))
    (hS : ∀ q ∈ S.erase p, e ∉ pathSupport ((boxLattice 2 L).boundary q))
    {Ψ : (Edge 2 L → G) → ℂ} (hΨ : Continuous Ψ) (hΨe : ∀ U x, Ψ (Function.update U e x) = Ψ U) :
    ∫ U, Ψ U * weightOn ρ β S U ∂haarPi G (Edge 2 L)
      = plaquetteIntegral ρ β
        * ∫ U, Ψ U * weightOn ρ β (S.erase p) U ∂haarPi G (Edge 2 L) := by
  -- The four edges of a plaquette are distinct, so `e` occurs once in its boundary.
  obtain ⟨⟨e', b⟩, hmem, h⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  dsimp only at h
  subst e'
  obtain ⟨l₁, l₂, hb⟩ := List.append_of_mem hmem
  have hnd := nodup_boundary p
  rw [hb, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons,
    List.mem_append, not_or] at hnd
  have h1 : e ∉ pathSupport l₁ := mt List.mem_toFinset.mp hnd.1.1
  have h2 : e ∉ pathSupport l₂ := mt List.mem_toFinset.mp hnd.1.2
  have hupd : ∀ (l : List (Edge 2 L × Bool)), e ∉ pathSupport l → ∀ (U : Edge 2 L → G) x,
      holonomy (Function.update U e x) l = holonomy U l := fun l hl U x =>
    holonomy_eq_of_eqOn_pathSupport fun e' he' =>
      Function.update_of_ne (ne_of_mem_of_not_mem he' hl) _ _
  set F : (Edge 2 L → G) → ℂ := fun U => Ψ U * weightOn ρ β (S.erase p) U with hF
  have hFc : Continuous F := hΨ.mul (continuous_weightOn hρ _)
  have hFe : ∀ U x, F (Function.update U e x) = F U := fun U x => by
    simp only [hF, hΨe, weightOn_update hS]
  have hsplit : ∀ U, Ψ U * weightOn ρ β S U
      = F U * (boltzmann ρ β (holonomy U ((boxLattice 2 L).boundary p)) : ℂ) := fun U => by
    simp only [hF, weightOn]
    rw [← mul_prod_erase _ _ hp]
    ring
  -- Put the free link in the form `α U_e⁻¹ γ`.
  set w : G → ℂ := fun g => (boltzmann ρ β g : ℂ) with hw
  have hwc : Continuous w := Complex.continuous_ofReal.comp (continuous_boltzmann ρ hρ β)
  have key : ∀ α γ : (Edge 2 L → G) → G, Continuous α → Continuous γ →
      (∀ U x, α (Function.update U e x) = α U) → (∀ U x, γ (Function.update U e x) = γ U) →
      (∀ U, w (holonomy U ((boxLattice 2 L).boundary p)) = w (α U * (U e)⁻¹ * γ U)) →
      ∫ U, Ψ U * weightOn ρ β S U ∂haarPi G (Edge 2 L)
        = plaquetteIntegral ρ β * ∫ U, F U ∂haarPi G (Edge 2 L) := fun α γ hα hγ hαe hγe h => by
    rw [integral_congr_ae (ae_of_all _ fun U => (hsplit U).trans (congrArg (F U * ·) (h U))),
      integral_free_edge e hFc hFe hα hγ hαe hγe (Φ := fun _ => w)
        (hwc.comp continuous_snd) (fun _ _ => rfl), integral_mul_const, mul_comm,
      plaquetteIntegral, ← integral_complex_ofReal]
  have hl₁ := continuous_holonomy (G := G) l₁
  have hl₂ := continuous_holonomy (G := G) l₂
  cases b
  · refine key (holonomy · l₁) (holonomy · l₂) hl₁ hl₂ (hupd l₁ h1) (hupd l₂ h2) fun U => ?_
    rw [hb, holonomy_append, holonomy_cons, ← mul_assoc]
    simp [stepValue]
  · -- The link enters directly: use the inverse, which has the same Boltzmann factor.
    have hinv : ∀ g : G, w g⁻¹ = w g := fun g => by
      have h : (character ρ g⁻¹).re = (character ρ g).re := by
        have h1 : repMatrix ρ g⁻¹ = (repMatrix ρ g)ᴴ := by
          simp [repMatrix, ← star_eq_conjTranspose]
        rw [character, h1, trace_conjTranspose, ← starRingEnd_apply, Complex.conj_re, character]
      simp only [hw, boltzmann, h]
    refine key (fun U => (holonomy U l₂)⁻¹) (fun U => (holonomy U l₁)⁻¹) hl₂.inv hl₁.inv
      (fun U x => by rw [hupd l₂ h2]) (fun U x => by rw [hupd l₁ h1]) fun U => ?_
    rw [← hinv, hb, holonomy_append, holonomy_cons]
    simp [stepValue, _root_.mul_inv_rev]

/-! ### The plaquettes outside the rectangle -/

section Rectangle

variable (a : Site 2 L) {R T : ℕ} (hR : (a 0 : ℕ) + R ≤ L) (hT : (a 1 : ℕ) + T ≤ L)

/-- The plaquettes in the rectangle of width `R` and height `T` with corner `a`. -/
def inside (a : Site 2 L) (R T : ℕ) : Finset (Plaquette 2 L) :=
  univ.filter fun q => ((a 0 : ℕ) ≤ q.1.1 0 ∧ (q.1.1 0 : ℕ) < a 0 + R)
    ∧ (a 1 : ℕ) ≤ q.1.1 1 ∧ (q.1.1 1 : ℕ) < a 1 + T

theorem mem_inside {q : Plaquette 2 L} {R T : ℕ} :
    q ∈ inside a R T ↔ ((a 0 : ℕ) ≤ q.1.1 0 ∧ (q.1.1 0 : ℕ) < a 0 + R)
      ∧ (a 1 : ℕ) ≤ q.1.1 1 ∧ (q.1.1 1 : ℕ) < a 1 + T := by
  simp [inside]

/-- Where the edges of the boundary of the rectangle are. -/
theorem mem_rectangle_coords {e : Edge 2 L}
    (h : e ∈ pathSupport (rectangle a (μ := 0) (ν := 1) zero_ne_one hR hT)) :
    (e.1.2 = 0 → ((e.1.1 1 : ℕ) = a 1 ∨ (e.1.1 1 : ℕ) = a 1 + T)
        ∧ (a 0 : ℕ) ≤ e.1.1 0 ∧ (e.1.1 0 : ℕ) < a 0 + R)
      ∧ (e.1.2 = 1 → ((e.1.1 0 : ℕ) = a 0 ∨ (e.1.1 0 : ℕ) = a 0 + R)) := by
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  have hμ : ∀ j i, j ≤ T → i < R →
      (corner a 0 1 i j 1 : ℕ) = a 1 + j ∧ (corner a 0 1 i j 0 : ℕ) = a 0 + i := fun j i hj hi =>
    ⟨val_corner_right a (by omega), val_corner_left a h01 (by omega)⟩
  simp only [pathSupport, rectangle, sideμ, sideν, reversePath, List.mem_toFinset,
    List.map_append, List.mem_append, List.map_reverse, List.mem_reverse,
    List.map_ofFn, List.mem_ofFn, Function.comp_def] at h
  rcases h with ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) | ⟨j, rfl⟩
  · have := hμ 0 i (by omega) i.2
    simp only [h01, IsEmpty.forall_iff, and_true]
    omega
  · simp [h01.symm, val_corner_left a h01 hR]
  · have := hμ T i le_rfl i.2
    simp only [h01, IsEmpty.forall_iff, and_true]
    omega
  · simp [h01.symm, val_corner_left a h01 (show (a 0 : ℕ) + 0 ≤ L by omega)]

/-- A plaquette outside the rectangle with a free edge that is not on its boundary: the outermost
plaquette above, below, left or right of the rectangle. -/
theorem exists_free_plaquette {S : Finset (Plaquette 2 L)}
    (hne : ¬S ⊆ inside a R T) :
    ∃ p ∈ S, p ∉ inside a R T ∧ ∃ e ∈ pathSupport ((boxLattice 2 L).boundary p),
      (∀ q ∈ S.erase p, e ∉ pathSupport ((boxLattice 2 L).boundary q))
      ∧ e ∉ pathSupport (rectangle a (μ := 0) (ν := 1) zero_ne_one hR hT) := by
  have h01 : (0 : Fin 2) ≠ 1 := zero_ne_one
  have h10 : (1 : Fin 2) ≠ 0 := one_ne_zero
  have hpq : ∀ p q : Plaquette 2 L, (q.1.1 0 : ℕ) = p.1.1 0 → (q.1.1 1 : ℕ) = p.1.1 1 → q = p := by
    intro p q h0 h1
    refine Subtype.ext (Prod.ext (funext fun i => Fin.ext ?_)
      (Prod.ext ((dir_eq q).1.trans (dir_eq p).1.symm) ((dir_eq q).2.trans (dir_eq p).2.symm)))
    exact (Fin.forall_fin_two (p := fun i => (q.1.1 i : ℕ) = p.1.1 i)).mpr ⟨h0, h1⟩ i
  have hbd : ∀ p : Plaquette 2 L, (p.1.1 0 : ℕ) < L ∧ (p.1.1 1 : ℕ) < L := fun p =>
    ⟨(dir_eq p).1 ▸ p.2.2.1, (dir_eq p).2 ▸ p.2.2.2⟩
  -- The four edges of a plaquette `p`.
  have hedge : ∀ p : Plaquette 2 L, ∀ s ∈ (boxLattice 2 L).boundary p,
      s.1 ∈ pathSupport ((boxLattice 2 L).boundary p) := fun p s hs => mem_pathSupport hs
  have key : ∀ p ∈ S, p ∉ inside a R T → ∀ e ∈ pathSupport ((boxLattice 2 L).boundary p),
      (∀ q ∈ S, e ∈ pathSupport ((boxLattice 2 L).boundary q) → q = p) →
      e ∉ pathSupport (rectangle a (μ := 0) (ν := 1) zero_ne_one hR hT) →
      ∃ p ∈ S, p ∉ inside a R T ∧ ∃ e ∈ pathSupport ((boxLattice 2 L).boundary p),
        (∀ q ∈ S.erase p, e ∉ pathSupport ((boxLattice 2 L).boundary q))
        ∧ e ∉ pathSupport (rectangle a (μ := 0) (ν := 1) zero_ne_one hR hT) :=
    fun p hp hpi e he hfree hC => ⟨p, hp, hpi, e, he, fun q hq h =>
      (mem_erase.mp hq).1 (hfree q (mem_erase.mp hq).2 h), hC⟩
  obtain ⟨p₀, hp₀, hp₀i⟩ := not_subset.mp hne
  by_cases htop : ∃ q ∈ S, (a 1 : ℕ) + T ≤ q.1.1 1
  · obtain ⟨p, hp, hmax⟩ := exists_max_image (S.filter fun q => (a 1 : ℕ) + T ≤ q.1.1 1)
      (fun q => (q.1.1 1 : ℕ)) (htop.imp fun q hq => mem_filter.mpr hq)
    rw [mem_filter] at hp
    have he := hedge p (⟨(shift p.1.1 1, 0), (dir_eq p).1 ▸ (dir_eq p).2 ▸
      (shift_apply_lt p).2⟩, false) (by simp [boxLattice, plaquetteBoundary, dir_eq p])
    refine key p hp.1 (by rw [mem_inside]; omega) _ he (fun q hq h => ?_) fun h => ?_
    · have := (mem_boundary_coords h).1 rfl
      simp only [shift_apply_of_ne _ h01, val_shift_apply_self _ (hbd p).2] at this
      refine hpq p q this.1.symm ?_
      by_contra
      have := hmax q (mem_filter.mpr ⟨hq, by omega⟩)
      omega
    · have := (mem_rectangle_coords a hR hT h).1 rfl
      simp only [val_shift_apply_self _ (hbd p).2] at this
      omega
  by_cases hbot : ∃ q ∈ S, (q.1.1 1 : ℕ) < a 1
  · obtain ⟨p, hp, hmin⟩ := exists_min_image S (fun q => (q.1.1 1 : ℕ)) ⟨p₀, hp₀⟩
    have hpa : (p.1.1 1 : ℕ) < a 1 := by
      obtain ⟨q, hq, h⟩ := hbot
      exact (hmin q hq).trans_lt h
    have he := hedge p (⟨(p.1.1, 0), (dir_eq p).1 ▸ p.2.2.1⟩, true)
      (by simp [boxLattice, plaquetteBoundary, dir_eq p])
    refine key p hp (by rw [mem_inside]; omega) _ he (fun q hq h => ?_) fun h => ?_
    · have := (mem_boundary_coords h).1 rfl
      dsimp only at this
      have := hmin q hq
      exact hpq p q (by omega) (by omega)
    · have := (mem_rectangle_coords a hR hT h).1 rfl
      dsimp only at this
      omega
  push Not at htop hbot
  by_cases hleft : ∃ q ∈ S, (q.1.1 0 : ℕ) < a 0
  · obtain ⟨p, hp, hmin⟩ := exists_min_image S (fun q => (q.1.1 0 : ℕ)) ⟨p₀, hp₀⟩
    have hpa : (p.1.1 0 : ℕ) < a 0 := by
      obtain ⟨q, hq, h⟩ := hleft
      exact (hmin q hq).trans_lt h
    have he := hedge p (⟨(p.1.1, 1), (dir_eq p).2 ▸ p.2.2.2⟩, false)
      (by simp [boxLattice, plaquetteBoundary, dir_eq p])
    refine key p hp (by rw [mem_inside]; omega) _ he (fun q hq h => ?_) fun h => ?_
    · have := (mem_boundary_coords h).2 rfl
      dsimp only at this
      have := hmin q hq
      exact hpq p q (by omega) (by omega)
    · have := (mem_rectangle_coords a hR hT h).2 rfl
      dsimp only at this
      omega
  push Not at hleft
  have hright : (a 0 : ℕ) + R ≤ p₀.1.1 0 := by
    have h1 := htop p₀ hp₀
    have h2 := hbot p₀ hp₀
    have h3 := hleft p₀ hp₀
    rw [mem_inside] at hp₀i
    omega
  obtain ⟨p, hp, hmax⟩ := exists_max_image S (fun q => (q.1.1 0 : ℕ)) ⟨p₀, hp₀⟩
  have hpa : (a 0 : ℕ) + R ≤ p.1.1 0 := hright.trans (hmax p₀ hp₀)
  have he := hedge p (⟨(shift p.1.1 0, 1), (dir_eq p).1 ▸ (dir_eq p).2 ▸
    (shift_apply_lt p).1⟩, true) (by simp [boxLattice, plaquetteBoundary, dir_eq p])
  refine key p hp (by rw [mem_inside]; omega) _ he (fun q hq h => ?_) fun h => ?_
  · have := (mem_boundary_coords h).2 rfl
    simp only [shift_apply_of_ne _ h10, val_shift_apply_self _ (hbd p).1] at this
    have := hmax q hq
    exact hpq p q (by omega) (by omega)
  · have := (mem_rectangle_coords a hR hT h).2 rfl
    simp only [val_shift_apply_self _ (hbd p).1] at this
    omega

/-- The plaquettes outside the rectangle integrate to one factor each, if the observable depends
only on the links of its boundary. -/
theorem integral_outside (hρ : Continuous ρ) {Ψ : (Edge 2 L → G) → ℂ}
    (hΨ : Continuous Ψ)
    (hΨe : ∀ e ∉ pathSupport (rectangle a (μ := 0) (ν := 1) zero_ne_one hR hT),
      ∀ U x, Ψ (Function.update U e x) = Ψ U)
    (S : Finset (Plaquette 2 L)) (hS : inside a R T ⊆ S) :
    ∫ U, Ψ U * weightOn ρ β S U ∂haarPi G (Edge 2 L)
      = plaquetteIntegral ρ β ^ (S \ inside a R T).card
        * ∫ U, Ψ U * weightOn ρ β (inside a R T) U ∂haarPi G (Edge 2 L) := by
  induction S using Finset.strongInduction with
  | _ S ih =>
    by_cases hsub : S ⊆ inside a R T
    · rw [hsub.antisymm hS, sdiff_self, bot_eq_empty, card_empty, pow_zero, one_mul]
    obtain ⟨p, hp, hpi, e, he, hfree, hC⟩ := exists_free_plaquette a hR hT hsub
    have hS' : inside a R T ⊆ S.erase p := subset_erase.mpr ⟨hS, hpi⟩
    have hcard : ((S.erase p) \ inside a R T).card + 1 = (S \ inside a R T).card := by
      rw [erase_sdiff_comm, card_erase_add_one (mem_sdiff.mpr ⟨hp, hpi⟩)]
    rw [integral_peel hρ hp he hfree hΨ (hΨe e hC), ih _ (erase_ssubset hp) hS', ← hcard,
      pow_succ']
    ring

/-- The partition function of the planar box: one factor for every plaquette. -/
theorem partition_eq_pow (hρ : Continuous ρ) :
    partition ρ (boxLattice 2 L) β
      = plaquetteIntegral ρ β ^ Fintype.card (Plaquette 2 L) := by
  set o : Site 2 L := 0 with ho
  have h0 : ∀ i, (o i : ℕ) + 0 ≤ L := fun i => by simp [ho]
  have hin : inside o 0 0 = ∅ := eq_empty_of_forall_notMem fun q hq => by
    rw [mem_inside] at hq
    omega
  have h := integral_outside (ρ := ρ) (β := β) o (h0 0) (h0 1) hρ (Ψ := fun _ => 1)
    continuous_const (fun _ _ _ _ => rfl) univ (subset_univ _)
  simp only [hin, sdiff_empty, one_mul, weightOn, prod_empty, integral_const, probReal_univ,
    one_smul, mul_one, card_univ] at h
  apply Complex.ofReal_injective
  rw [partition, ← integral_complex_ofReal, Complex.ofReal_pow, ← h]
  exact integral_congr_ae (ae_of_all _ fun U => by simp [weight])

end Rectangle

end PhysicsMath.GaugeTheory.Lattice.Box
