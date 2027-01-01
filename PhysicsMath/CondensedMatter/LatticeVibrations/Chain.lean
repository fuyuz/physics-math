module

public import PhysicsMath.CondensedMatter.LatticeVibrations.MinMax

/-!
# Rings of masses and springs, and their duality

A ring of `N` masses `a j` joined by springs `k j` (between the masses `j` and `j+1`), neither
necessarily periodic in `j` with a smaller period. Its variables can be exchanged for the forces in
the springs, which are the displacements of a ring with masses `1/k` and springs `1/a` (shifted by
one site): **the dual ring has at least as many modes below every frequency.** That the nonzero
frequencies of the two rings are the same is not proved here.

## Physical assumptions
- The principle of stationary action (through `OscillatingSystem`).

## Main results
- `chainCount_eq_modes`
- `chainCount_shift_le`: shifting the springs, with equal masses
- `chainCount_le_chainCount_dual`: the duality of masses and springs

## References
- F. J. Dyson, *The dynamics of a disordered linear chain*, Phys. Rev. 92 (1953) 1331
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Oscillations

namespace PhysicsMath.CondensedMatter.LatticeVibrations

variable {N : ℕ}

/-- The site `j` of the ring. -/
def ringSite (j : ZMod N) : Site 1 N := fun _ => j

theorem ringSite_add_step (j : ZMod N) : ringSite j + step 0 = ringSite (j + 1) := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [ringSite, step, Mathematics.torusStep]

theorem ringSite_apply_zero (x : Site 1 N) : ringSite (x 0) = x := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

theorem sum_site_one [NeZero N] (f : Site 1 N → ℝ) : ∑ x, f x = ∑ j : ZMod N, f (ringSite j) :=
  Fintype.sum_equiv (Equiv.funUnique (Fin 1) (ZMod N)) f (fun j => f (ringSite j))
    fun x => (congrArg f (ringSite_apply_zero x)).symm

/-- `∑ⱼ aⱼ qⱼ²`, twice the kinetic energy of the velocities `q`. -/
noncomputable def ringMass [NeZero N] (a : ZMod N → ℝ) (q : Site 1 N → ℝ) : ℝ :=
  ∑ j, a j * q (ringSite j) ^ 2

/-- `∑ⱼ kⱼ (qⱼ₊₁ - qⱼ)²`, twice the potential energy. -/
noncomputable def ringStiffness [NeZero N] (k : ZMod N → ℝ) (q : Site 1 N → ℝ) : ℝ :=
  ∑ j, k j * (q (ringSite (j + 1)) - q (ringSite j)) ^ 2

/-- The number of modes with `ω² ≤ t` of the ring with masses `a` and springs `k`
(`formCount_eq_modes`). -/
noncomputable def chainCount [NeZero N] (a k : ZMod N → ℝ) (t : ℝ) : ℕ :=
  formCount (ringMass a) (ringStiffness k) t

/-- The ring as an oscillating system. -/
noncomputable def ringSystem [NeZero N] (a : ZMod N → ℝ) (ha : ∀ j, 0 < a j) (k : ZMod N → ℝ) :
    OscillatingSystem (Site 1 N → ℝ) :=
  latticeSystem (fun x => a (x 0)) (fun x => ha (x 0)) fun x _ => k (x 0)

variable [NeZero N] {a k : ZMod N → ℝ}

theorem ringSystem_mass (ha : ∀ j, 0 < a j) (q : Site 1 N → ℝ) :
    (ringSystem a ha k).mass q q = ringMass a q := by
  rw [ringSystem, latticeSystem_mass_apply, sum_site_one]
  exact Finset.sum_congr rfl fun j _ => by
    change a j * q (ringSite j) * q (ringSite j) = _
    ring

theorem ringSystem_stiffness (ha : ∀ j, 0 < a j) (q : Site 1 N → ℝ) :
    (ringSystem a ha k).stiffness q q = ringStiffness k q := by
  rw [ringSystem, latticeSystem_stiffness_apply, sum_site_one]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_one, ringSite_add_step]
  change k j * _ * _ = _
  ring

/-- `chainCount` counts the normal modes. -/
theorem chainCount_eq_modes (ha : ∀ j, 0 < a j) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : NormalModes (ringSystem a ha k) ι) (t : ℝ) :
    chainCount a k t = Nat.card {i // n.eigenvalue i ≤ t} := by
  have h1 : ringMass a = fun q => (ringSystem a ha k).mass q q :=
    funext fun q => (ringSystem_mass ha q).symm
  have h2 : ringStiffness k = fun q => (ringSystem a ha k).stiffness q q :=
    funext fun q => (ringSystem_stiffness ha q).symm
  rw [chainCount, h1, h2, formCount_eq_modes n]

@[simp] theorem ringMass_zero : ringMass a (0 : Site 1 N → ℝ) = 0 := by simp [ringMass]

@[simp] theorem ringStiffness_zero : ringStiffness k (0 : Site 1 N → ℝ) = 0 := by
  simp [ringStiffness]

/-- Shifting the springs by one site, with equal masses, does not increase the number of modes
below `t`. -/
theorem chainCount_shift_le (b : ℝ) (k : ZMod N → ℝ) (t : ℝ) :
    chainCount (fun _ => b) (fun j => k (j + 1)) t ≤ chainCount (fun _ => b) k t := by
  set P : (Site 1 N → ℝ) →ₗ[ℝ] (Site 1 N → ℝ) :=
    LinearMap.funLeft ℝ ℝ fun x => x - step 0 with hP
  have hPq : ∀ (q : Site 1 N → ℝ) (j : ZMod N), P q (ringSite j) = q (ringSite (j - 1)) := by
    intro q j
    change q (ringSite j - step 0) = q (ringSite (j - 1))
    congr 1
    rw [sub_eq_iff_eq_add, ringSite_add_step, sub_add_cancel]
  have hinj : Function.Injective P := by
    refine LinearMap.funLeft_injective_of_surjective ℝ ℝ _ fun x => ⟨x + step 0, ?_⟩
    exact add_sub_cancel_right x (step 0)
  have hM : ∀ q : Site 1 N → ℝ, ringMass (fun _ => b) (P q) = ringMass (fun _ => b) q := by
    intro q
    simp only [ringMass, hPq]
    exact Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) fun j => b * q (ringSite j) ^ 2
  have hK : ∀ q : Site 1 N → ℝ,
      ringStiffness k (P q) = ringStiffness (fun j => k (j + 1)) q := by
    intro q
    simp only [ringStiffness, hPq, add_sub_cancel_right]
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      fun j => k j * (q (ringSite j) - q (ringSite (j - 1))) ^ 2]
    simp [add_sub_cancel_right]
  refine formCount_le_of_injective ringMass_zero ringStiffness_zero P hinj fun q hq => ?_
  rw [hK, hM]
  exact hq

/-- The forces `kⱼ (qⱼ₊₁ - qⱼ)` of the springs. -/
private def ringForce (k : ZMod N → ℝ) : (Site 1 N → ℝ) →ₗ[ℝ] (Site 1 N → ℝ) where
  toFun q x := k (x 0) * (q (x + step 0) - q x)
  map_add' q r := funext fun x => by simp only [Pi.add_apply]; ring
  map_smul' s q := funext fun x => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [NeZero N] in
private theorem ringForce_apply (q : Site 1 N → ℝ) (j : ZMod N) :
    ringForce k q (ringSite j) = k j * (q (ringSite (j + 1)) - q (ringSite j)) := by
  change k j * (q (ringSite j + step 0) - q (ringSite j)) = _
  rw [ringSite_add_step]

/-- With the masses `1/kⱼ`, the kinetic energy of the shifted forces is the energy of the springs
plus that of the shift. -/
private theorem ringMass_inv_ringForce_add (hk : ∀ j, k j ≠ 0) (q : Site 1 N → ℝ) (s : ℝ) :
    ringMass (fun j => (k j)⁻¹) (fun x => ringForce k q x + s)
      = ringStiffness k q + s ^ 2 * ∑ j, (k j)⁻¹ := by
  have hcross : ∑ j : ZMod N, (q (ringSite (j + 1)) - q (ringSite j)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) fun j => q (ringSite j)
  have e : ∀ j, (k j)⁻¹ * (ringForce k q (ringSite j) + s) ^ 2
      = k j * (q (ringSite (j + 1)) - q (ringSite j)) ^ 2
        + 2 * s * (q (ringSite (j + 1)) - q (ringSite j)) + s ^ 2 * (k j)⁻¹ := by
    intro j
    have := hk j
    rw [ringForce_apply]
    field_simp
    ring
  simp only [ringMass, ringStiffness, e]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hcross, mul_zero, add_zero]

/-- With the springs `1/aⱼ₊₁`, the energy of the shifted forces is that of the net forces. -/
private theorem ringStiffness_ringForce_add (q : Site 1 N → ℝ) (s : ℝ) :
    ringStiffness (fun j => (a (j + 1))⁻¹) (fun x => ringForce k q x + s)
      = ∑ j, (a j)⁻¹
          * (ringForce k q (ringSite j) - ringForce k q (ringSite (j - 1))) ^ 2 := by
  simp only [ringStiffness, add_sub_add_right_eq_sub]
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
    fun j => (a j)⁻¹ * (ringForce k q (ringSite j) - ringForce k q (ringSite (j - 1))) ^ 2]
  simp [add_sub_cancel_right]

/-- **The equation of motion at one site** in normal coordinates: the net force on the site `j` is
`-aⱼ ∑ᵢ μᵢ qᵢ eᵢ(j)`. -/
private theorem ringForce_sub_ringForce (ha : ∀ j, 0 < a j) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : NormalModes (ringSystem a ha k) ι) (q : Site 1 N → ℝ) (j : ZMod N) :
    ringForce k q (ringSite j) - ringForce k q (ringSite (j - 1))
      = -(a j * ∑ i, n.basis.repr q i * n.eigenvalue i * n.basis i (ringSite j)) := by
  -- test the equation `K q = ∑ μᵢ qᵢ M eᵢ` on the displacement of the site `j` alone
  set δ : Site 1 N → ℝ := Pi.single (ringSite j) 1 with hδ
  have hinj : ∀ i : ZMod N, ringSite i = ringSite j ↔ i = j := fun i =>
    ⟨fun h => congrFun h 0, congrArg _⟩
  have h1 : (ringSystem a ha k).stiffness q δ
      = -(ringForce k q (ringSite j) - ringForce k q (ringSite (j - 1))) := by
    rw [ringSystem, latticeSystem_stiffness_apply, sum_site_one]
    have e : ∀ i : ZMod N, ∑ d : Fin 1, k (ringSite i 0)
          * (q (ringSite i + step d) - q (ringSite i))
          * (δ (ringSite i + step d) - δ (ringSite i))
        = ringForce k q (ringSite i)
          * ((if i + 1 = j then 1 else 0) - if i = j then 1 else 0) := by
      intro i
      rw [Fin.sum_univ_one, ringSite_add_step, ringForce_apply]
      simp only [hδ, Pi.single_apply, hinj]
      rfl
    rw [Finset.sum_congr rfl fun i _ => e i]
    simp only [mul_sub, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j]
    have : ∑ i : ZMod N, (if i + 1 = j then ringForce k q (ringSite i) else 0)
        = ringForce k q (ringSite (j - 1)) := by
      simp only [← eq_sub_iff_add_eq]
      rw [Finset.sum_ite_eq' Finset.univ (j - 1)]
      simp
    rw [this]
    simp
  have h2 : (ringSystem a ha k).stiffness q δ
      = a j * ∑ i, n.basis.repr q i * n.eigenvalue i * n.basis i (ringSite j) := by
    have hM : ∀ i, (ringSystem a ha k).mass (n.basis i) δ = a j * n.basis i (ringSite j) := by
      intro i
      change ∑ x : Site 1 N, a (x 0) * n.basis i x * δ x = _
      rw [sum_site_one]
      change ∑ i' : ZMod N, a i' * n.basis i (ringSite i') * δ (ringSite i') = _
      simp only [hδ, Pi.single_apply, hinj, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ j]
      simp
    conv_lhs => rw [← n.basis.sum_repr q]
    rw [map_sum, _root_.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, _root_.smul_apply, n.stiffness_basis, _root_.smul_apply, hM]
    simp only [smul_eq_mul]
    ring
  rw [← h2, h1, neg_neg]

/-- **A ring with positive springs has at most one zero mode**: a zero mode is a constant. -/
private theorem zeroMode_unique (ha : ∀ j, 0 < a j) (hk : ∀ j, 0 < k j) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : NormalModes (ringSystem a ha k) ι) {i j : ι} (hi : n.eigenvalue i = 0)
    (hj : n.eigenvalue j = 0) : i = j := by
  have hval : ∀ i, n.eigenvalue i = 0 → ∀ x, n.basis i x = n.basis i (ringSite 0) := by
    intro i hi x
    have h := n.stiffness_eq i i
    rw [ite_eq_left rfl, ringSystem_stiffness, hi] at h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hk j).le (sq_nonneg _)).1 h
    have hstep : ∀ j : ZMod N,
        n.basis i (ringSite (j + 1)) = n.basis i (ringSite j) := fun j => by
      have := h' j (Finset.mem_univ j)
      rw [mul_eq_zero, or_iff_right (hk j).ne', sq_eq_zero_iff, sub_eq_zero] at this
      exact this
    have hnat : ∀ m : ℕ, n.basis i (ringSite (m : ZMod N)) = n.basis i (ringSite 0) := by
      intro m
      induction m with
      | zero => rw [Nat.cast_zero]
      | succ m ih => rw [Nat.cast_succ, hstep, ih]
    obtain ⟨m, hm⟩ := ZMod.natCast_zmod_surjective (x 0)
    rw [← ringSite_apply_zero x, ← hm, hnat m]
  by_contra hij
  have hne : n.basis i (ringSite 0) ≠ 0 := fun h => n.basis.ne_zero i <| funext fun x => by
    rw [hval i hi, h, Pi.zero_apply]
  have e : n.basis j (ringSite 0) • n.basis i = n.basis i (ringSite 0) • n.basis j :=
    funext fun x => by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hval i hi x, hval j hj x,
        mul_comm]
  have h := congrArg (fun v => n.basis.repr v j) e
  simp only [map_smul, n.basis.repr_self, _root_.smul_apply, Finsupp.single_eq_of_ne' hij,
    Finsupp.single_eq_same, smul_eq_mul, mul_zero, mul_one] at h
  exact hne h.symm

/-- A ring with nonnegative springs has no negative `ω²`. -/
private theorem eigenvalue_ringSystem_nonneg (ha : ∀ j, 0 < a j) (hk : ∀ j, 0 ≤ k j) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (n : NormalModes (ringSystem a ha k) ι) (i : ι) :
    0 ≤ n.eigenvalue i := by
  have h := n.stiffness_eq i i
  rw [ite_eq_left rfl, ringSystem_stiffness] at h
  rw [← h]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hk j) (sq_nonneg _)

/-- The modes with `ω² ≤ t` are at most one more than those among them with `ω² ≠ 0`. -/
private theorem card_modes_le_succ (ha : ∀ j, 0 < a j) (hk : ∀ j, 0 < k j) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : NormalModes (ringSystem a ha k) ι) (t : ℝ) :
    chainCount a k t
      ≤ Nat.card {i // n.eigenvalue i ≤ t ∧ n.eigenvalue i ≠ 0} + 1 := by
  classical
  rw [chainCount_eq_modes ha n, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h1 : Fintype.card {i // n.eigenvalue i = 0} ≤ 1 :=
    Fintype.card_le_one_iff.2 fun x y => Subtype.ext (zeroMode_unique ha hk n x.2 y.2)
  have h2 : Fintype.card {i // n.eigenvalue i ≤ t}
      ≤ Fintype.card {i // (n.eigenvalue i ≤ t ∧ n.eigenvalue i ≠ 0) ∨ n.eigenvalue i = 0} :=
    Fintype.card_subtype_mono _ _ fun i hi => by
      rcases eq_or_ne (n.eigenvalue i) 0 with h | h
      · exact Or.inr h
      · exact Or.inl ⟨hi, h⟩
  have h3 : Fintype.card
        {i // (n.eigenvalue i ≤ t ∧ n.eigenvalue i ≠ 0) ∨ n.eigenvalue i = 0}
      ≤ Fintype.card {i // n.eigenvalue i ≤ t ∧ n.eigenvalue i ≠ 0}
        + Fintype.card {i // n.eigenvalue i = 0} := by
    convert Fintype.card_subtype_or (fun i => n.eigenvalue i ≤ t ∧ n.eigenvalue i ≠ 0)
      fun i => n.eigenvalue i = 0
  omega

/-- **The potential energy of the dual ring** on the forces of `q`, in the normal coordinates `rᵢ`
of `q`, is `∑ᵢ μᵢ² rᵢ²`. -/
private theorem ringStiffness_dual_eq_sum (ha : ∀ j, 0 < a j) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (n : NormalModes (ringSystem a ha k) ι) (q : Site 1 N → ℝ) (s : ℝ) :
    ringStiffness (fun j => (a (j + 1))⁻¹) (fun x => ringForce k q x + s)
      = ∑ i, n.eigenvalue i ^ 2 * n.basis.repr q i ^ 2 := by
  set w : Site 1 N → ℝ := ∑ i, (n.basis.repr q i * n.eigenvalue i) • n.basis i with hw
  have hwx : ∀ x, w x = ∑ i, n.basis.repr q i * n.eigenvalue i * n.basis i x := fun x => by
    simp [hw, Finset.sum_apply]
  have hwr : ∀ i, n.basis.repr w i = n.basis.repr q i * n.eigenvalue i := fun i => by
    rw [hw, n.basis.repr_sum_self]
  have h : ringMass a w = ∑ i, n.eigenvalue i ^ 2 * n.basis.repr q i ^ 2 := by
    rw [← ringSystem_mass (k := k) ha, mass_self_eq_sum n]
    exact Finset.sum_congr rfl fun i _ => by rw [hwr]; ring
  rw [ringStiffness_ringForce_add, ← h, ringMass]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := (ha j).ne'
  rw [ringForce_sub_ringForce ha n, hwx]
  field_simp

/-- **Duality of masses and springs**: the ring with masses `a` and springs `k` has at most as many
modes below any `t` as the ring with masses `1/kⱼ` and springs `1/aⱼ₊₁`, whose displacements
are the forces `kⱼ (qⱼ₊₁ - qⱼ)` of the first. -/
theorem chainCount_le_chainCount_dual (ha : ∀ j, 0 < a j) (hk : ∀ j, 0 < k j) (t : ℝ) :
    chainCount a k t ≤ chainCount (fun j => (k j)⁻¹) (fun j => (a (j + 1))⁻¹) t := by
  classical
  obtain ⟨n⟩ := exists_normalModes (ringSystem a ha k)
  set ι := Fin (Module.finrank ℝ (Site 1 N → ℝ))
  set μ := n.eigenvalue with hμ
  have hμ0 : ∀ i, 0 ≤ μ i := eigenvalue_ringSystem_nonneg ha (fun j => (hk j).le) n
  -- below zero there is no mode
  rcases lt_or_ge t 0 with ht | ht
  · have : IsEmpty {i // μ i ≤ t} := ⟨fun i => (i.2.trans_lt ht).not_ge (hμ0 i)⟩
    rw [chainCount_eq_modes ha n, ← hμ, Nat.card_of_isEmpty]
    exact Nat.zero_le _
  -- the span of the modes with `0 < μ ≤ t`
  set p : ι → Prop := fun i => μ i ≤ t ∧ μ i ≠ 0 with hp
  set V : Submodule ℝ (Site 1 N → ℝ) := Submodule.span ℝ (n.basis '' {i | p i}) with hV
  have hdimV : Module.finrank ℝ V = Fintype.card {i // p i} := by
    have hli : LinearIndependent ℝ fun i : {i // p i} => n.basis i :=
      n.basis.linearIndependent.comp _ Subtype.val_injective
    have hr : Set.range (fun i : {i // p i} => n.basis i) = n.basis '' {i | p i} :=
      (Set.image_eq_range n.basis {i | p i}).symm
    rw [hV, ← hr, finrank_span_eq_card hli]
  have hsupp : ∀ v ∈ V, ∀ i, ¬p i → n.basis.repr v i = 0 := fun v hv i hi =>
    Finsupp.notMem_support_iff.1 fun h => hi (n.basis.repr_support_subset_of_mem_span _ hv h)
  have hcount : chainCount a k t ≤ Fintype.card {i // p i} + 1 :=
    (card_modes_le_succ ha hk n t).trans_eq (by rw [Nat.card_eq_fintype_card])
  -- the forces, shifted by a constant
  set F := ringForce (N := N) k with hF
  set T : V × ℝ →ₗ[ℝ] (Site 1 N → ℝ) :=
    (F.comp V.subtype).coprod (LinearMap.toSpanSingleton ℝ _ 1) with hT
  have hTv : ∀ (v : V) (s : ℝ), T (v, s) = fun x => F v x + s := fun v s =>
    funext fun x => by simp [hT]
  have hM : ∀ (v : V) (s : ℝ), ringMass (fun j => (k j)⁻¹) (T (v, s))
      = ringStiffness k v + s ^ 2 * ∑ j, (k j)⁻¹ := fun v s => by
    rw [hTv]
    exact ringMass_inv_ringForce_add (fun j => (hk j).ne') v.1 s
  -- in normal coordinates
  have hKv : ∀ v : V, ringStiffness k v = ∑ i, μ i * n.basis.repr v.1 i ^ 2 := fun v => by
    rw [← ringSystem_stiffness ha, stiffness_self_eq_sum n]
  have hKsum : ∀ (v : V) (s : ℝ), ringStiffness (fun j => (a (j + 1))⁻¹) (T (v, s))
      = ∑ i, μ i ^ 2 * n.basis.repr v.1 i ^ 2 := fun v s => by
    rw [hTv]
    exact ringStiffness_dual_eq_sum ha n v.1 s
  -- `T` is injective
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, s⟩ h
    have h0 : ringStiffness k v + s ^ 2 * ∑ j, (k j)⁻¹ = 0 := by
      rw [← hM, h]
      exact ringMass_zero
    have hS : 0 < ∑ j, (k j)⁻¹ :=
      Finset.sum_pos (fun j _ => inv_pos.2 (hk j)) Finset.univ_nonempty
    have h1 : 0 ≤ ringStiffness k v :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hk j).le (sq_nonneg _)
    have h2 : 0 ≤ s ^ 2 * ∑ j, (k j)⁻¹ := mul_nonneg (sq_nonneg _) hS.le
    have hs : s = 0 := by
      have : s ^ 2 * ∑ j, (k j)⁻¹ = 0 := by linarith
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_right hS.ne')
    have hv : ∑ i, μ i * n.basis.repr v.1 i ^ 2 = 0 := by
      rw [← hKv]
      linarith
    have hr : ∀ i, n.basis.repr v.1 i = 0 := fun i => by
      by_cases hi : p i
      · have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
          mul_nonneg (hμ0 i) (sq_nonneg _)).1 hv i (Finset.mem_univ i)
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.1 this).resolve_left hi.2)
      · exact hsupp v.1 v.2 i hi
    have hv0 : v = 0 := Subtype.ext <| n.basis.ext_elem fun i => by
      rw [hr i, ZeroMemClass.coe_zero, map_zero, _root_.zero_apply]
    rw [hv0, hs]
    rfl
  have hdim : Module.finrank ℝ (LinearMap.range T) = Fintype.card {i // p i} + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, hdimV, Module.finrank_self]
  refine hcount.trans (hdim ▸ le_formCount _ fun w hw => ?_)
  obtain ⟨⟨v, s⟩, rfl⟩ := hw
  have h1 : ∑ i, μ i ^ 2 * n.basis.repr v.1 i ^ 2 ≤ t * ∑ i, μ i * n.basis.repr v.1 i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : p i
    · rw [sq (μ i), mul_assoc]
      exact mul_le_mul_of_nonneg_right hi.1 (mul_nonneg (hμ0 i) (sq_nonneg _))
    · rw [hsupp v.1 v.2 i hi]
      simp
  rw [hKsum, hM]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ ht)
  rw [hKv]
  exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun j _ => (inv_pos.2 (hk j)).le))

end PhysicsMath.CondensedMatter.LatticeVibrations
