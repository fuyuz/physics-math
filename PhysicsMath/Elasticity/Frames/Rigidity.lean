module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import PhysicsMath.Elasticity.Frames.Basic
public import PhysicsMath.Mathematics.SkewMaps

/-!
# Infinitesimal rigidity and Maxwell's rule

Translations and infinitesimal rotations, `u i = a + Ω (p i)` with a skew map `Ω`, change no
length. A frame is **infinitesimally rigid** if it has no other zero modes. If the joints span the
space affinely, the rigid motions form a space of dimension `d (d + 1) / 2`. Hence an
infinitesimally rigid frame has at least `d N - d (d + 1) / 2` bars (Maxwell's rule), with equality
exactly if it has no state of self-stress. In a rigid frame without self-stress every load with
zero total force and zero total torque is balanced by exactly one set of tensions.

The torque of a load `f` is described by its work `∑ i, ⟪f i, Ω (p i)⟫` in the infinitesimal
rotations `Ω`; in three dimensions these numbers are the components of `∑ p i × f i`.

## Physical assumptions
Those of `Frames/Basic.lean`.

## Main definitions
- `Frame.rigidMotion`, `Frame.IsRigid`, `Frame.IsBalancedLoad`

## Main results
- `Frame.compat_rigidMotion`: rigid motions are zero modes
- `Frame.finrank_range_rigidMotion`: they form a space of dimension `d (d + 1) / 2`
- `Frame.IsRigid.card_bars_ge`: **Maxwell's rule**
- `Frame.IsRigid.card_bars_add_eq`, `Frame.IsRigid.card_bars_eq_iff`
- `Frame.IsRigid.existsUnique_forces_eq`: the tensions that balance a load

## Not covered
Rigidity of finite displacements (an infinitesimally rigid frame is also rigid, but this is not
proved here), generic rigidity.

## References
- J. C. Maxwell, *On the calculation of the equilibrium and stiffness of frames*,
  Phil. Mag. **27**, 294 (1864)
- C. R. Calladine, *Buckminster Fuller's "Tensegrity" structures and Clerk Maxwell's rules for the
  construction of stiff frames*, Int. J. Solids Struct. **14**, 161 (1978)
-/

@[expose] public section

open Module PhysicsMath.Mathematics
open scoped InnerProductSpace

namespace PhysicsMath.Elasticity.Frames.Frame

variable {E ι β : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (F : Frame E ι β)

/-- The **rigid motion** to first order, `u i = a + Ω (p i)`, with the translation `a` and the
infinitesimal rotation `Ω`. -/
def rigidMotion : E × skewMaps E →ₗ[ℝ] (ι → E) where
  toFun m i := m.1 + m.2.1 (F.pos i)
  map_add' x y := by
    ext i
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, LinearMap.add_apply, Pi.add_apply]
    abel
  map_smul' c x := by
    ext i
    simp [smul_add]

theorem rigidMotion_apply (m : E × skewMaps E) (i : ι) :
    F.rigidMotion m i = m.1 + m.2.1 (F.pos i) := rfl

/-- **Translations and infinitesimal rotations are zero modes.** -/
theorem compat_rigidMotion (m : E × skewMaps E) : F.compat (F.rigidMotion m) = 0 := by
  ext b
  rw [Pi.zero_apply, compat_apply_eq_zero_iff, rigidMotion_apply, rigidMotion_apply,
    add_sub_add_left_eq_sub, ← map_sub]
  exact inner_apply_self_of_mem_skewMaps m.2.2 _

/-- A frame is **infinitesimally rigid** if all its zero modes are rigid motions. -/
def IsRigid : Prop := LinearMap.ker F.compat ≤ LinearMap.range F.rigidMotion

theorem range_rigidMotion_le_ker : LinearMap.range F.rigidMotion ≤ LinearMap.ker F.compat := by
  rintro _ ⟨m, rfl⟩
  exact F.compat_rigidMotion m

theorem IsRigid.ker_eq {F : Frame E ι β} (h : F.IsRigid) :
    LinearMap.ker F.compat = LinearMap.range F.rigidMotion :=
  le_antisymm h F.range_rigidMotion_le_ker

/-- Adding bars keeps a frame rigid: if a rigid frame has the same joints and all its bars are
bars of `G`, then `G` is rigid. -/
theorem IsRigid.of_bars {β' : Type*} {F : Frame E ι β} {G : Frame E ι β'} (h : F.IsRigid)
    (hpos : G.pos = F.pos) (e : β → β') (hs : ∀ b, G.src (e b) = F.src b)
    (ht : ∀ b, G.tgt (e b) = F.tgt b) : G.IsRigid := by
  intro u hu
  have h1 : u ∈ LinearMap.ker F.compat := by
    ext b
    have h2 := (G.compat_apply_eq_zero_iff u (e b)).1 (congrFun hu (e b))
    rw [Pi.zero_apply, compat_apply_eq_zero_iff]
    simpa only [edge, hpos, hs, ht] using h2
  obtain ⟨m, rfl⟩ := h h1
  exact ⟨m, funext fun i => by simp only [rigidMotion_apply, hpos]⟩

/-- If there is a joint and the joints span the space affinely, different rigid motions displace
the joints differently. -/
theorem rigidMotion_injective (h : affineSpan ℝ (Set.range F.pos) = ⊤) :
    Function.Injective F.rigidMotion := by
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at h
    exact bot_ne_top h
  obtain ⟨i₀⟩ := this
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a, Ω⟩ hm
  have h0 : ∀ i, a + Ω.1 (F.pos i) = 0 := fun i => congrFun hm i
  have hΩ : Ω.1 = 0 := by
    have hv := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E h
    rw [vectorSpan_range_eq_span_range_vsub_right ℝ F.pos i₀] at hv
    refine LinearMap.ext_on_range hv fun i => ?_
    rw [vsub_eq_sub, map_sub, LinearMap.zero_apply, sub_eq_zero]
    exact add_left_cancel ((h0 i).trans (h0 i₀).symm)
  have ha := h0 i₀
  rw [hΩ, LinearMap.zero_apply, add_zero] at ha
  exact Prod.ext ha (Subtype.ext hΩ)

variable [FiniteDimensional ℝ E]

private theorem add_choose (d : ℕ) : d + d.choose 2 = d * (d + 1) / 2 := by
  have h : d + d.choose 2 = (d + 1).choose 2 := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
  rw [h, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem finrank_prod_skewMaps :
    finrank ℝ (E × skewMaps E) = finrank ℝ E * (finrank ℝ E + 1) / 2 := by
  rw [finrank_prod, finrank_skewMaps, add_choose]

/-- **The rigid motions form a space of dimension `d (d + 1) / 2`** if the joints span the space
affinely. -/
theorem finrank_range_rigidMotion (h : affineSpan ℝ (Set.range F.pos) = ⊤) :
    finrank ℝ (LinearMap.range F.rigidMotion) = finrank ℝ E * (finrank ℝ E + 1) / 2 := by
  rw [LinearMap.finrank_range_of_inj (F.rigidMotion_injective h), finrank_prod_skewMaps]

section Counting

variable [Fintype ι] [Fintype β] [DecidableEq ι]

/-- **Maxwell's rule**: an infinitesimally rigid frame in `d` dimensions with `N` joints has
`B ≥ d N - d (d + 1) / 2` bars. -/
theorem IsRigid.card_bars_ge {F : Frame E ι β} (h : F.IsRigid) :
    finrank ℝ E * Fintype.card ι ≤ Fintype.card β + finrank ℝ E * (finrank ℝ E + 1) / 2 := by
  have h1 := F.maxwell_calladine
  have h2 : finrank ℝ (LinearMap.ker F.compat) ≤ finrank ℝ E * (finrank ℝ E + 1) / 2 := by
    rw [h.ker_eq, ← finrank_prod_skewMaps]
    exact F.rigidMotion.finrank_range_le
  omega

/-- For a rigid frame whose joints span the space, `B + d (d + 1) / 2 = d N + N_s`. -/
theorem IsRigid.card_bars_add_eq {F : Frame E ι β} (h : F.IsRigid)
    (hs : affineSpan ℝ (Set.range F.pos) = ⊤) :
    Fintype.card β + finrank ℝ E * (finrank ℝ E + 1) / 2
      = finrank ℝ E * Fintype.card ι + finrank ℝ (LinearMap.ker F.forces) := by
  have h1 := F.maxwell_calladine
  rw [h.ker_eq, F.finrank_range_rigidMotion hs] at h1
  omega

/-- A rigid frame whose joints span the space has `B = d N - d (d + 1) / 2` bars exactly if it has
no state of self-stress. -/
theorem IsRigid.card_bars_eq_iff {F : Frame E ι β} (h : F.IsRigid)
    (hs : affineSpan ℝ (Set.range F.pos) = ⊤) :
    Fintype.card β + finrank ℝ E * (finrank ℝ E + 1) / 2 = finrank ℝ E * Fintype.card ι
      ↔ LinearMap.ker F.forces = ⊥ := by
  rw [h.card_bars_add_eq hs, ← Submodule.finrank_eq_zero (R := ℝ)]
  omega

/-- A load on the joints is **balanced** if it has no total force and no total torque: it does no
work in translations and in infinitesimal rotations. -/
def IsBalancedLoad (f : ι → E) : Prop :=
  ∑ i, f i = 0 ∧ ∀ Ω ∈ skewMaps E, ∑ i, ⟪f i, Ω (F.pos i)⟫_ℝ = 0

omit [FiniteDimensional ℝ E] [Fintype β] [DecidableEq ι] in
theorem isBalancedLoad_iff (f : ι → E) :
    F.IsBalancedLoad f ↔ ∀ m : E × skewMaps E, ∑ i, ⟪f i, F.rigidMotion m i⟫_ℝ = 0 := by
  simp only [rigidMotion_apply, inner_add_right, Finset.sum_add_distrib, ← sum_inner,
    Prod.forall, Subtype.forall]
  constructor
  · rintro ⟨h1, h2⟩ a Ω hΩ
    rw [h1, inner_zero_left, h2 Ω hΩ, add_zero]
  · intro h
    have h1 : ∑ i, f i = 0 := by
      have h0 := h (∑ i, f i) 0 (zero_mem _)
      simpa using h0
    exact ⟨h1, fun Ω hΩ => by simpa [h1] using h 0 Ω hΩ⟩

omit [FiniteDimensional ℝ E] in
/-- The loads that the bars of a rigid frame can carry are the balanced loads. -/
theorem IsRigid.mem_range_forces_iff {F : Frame E ι β} (h : F.IsRigid) (f : ι → E) :
    f ∈ LinearMap.range F.forces ↔ F.IsBalancedLoad f := by
  rw [F.range_forces, F.isBalancedLoad_iff]
  constructor
  · exact fun H m => H _ (F.compat_rigidMotion m)
  · intro H u hu
    obtain ⟨m, rfl⟩ := h hu
    exact H m

omit [FiniteDimensional ℝ E] in
/-- **In a rigid frame without self-stress every balanced load is carried by exactly one set of
tensions.** -/
theorem IsRigid.existsUnique_forces_eq {F : Frame E ι β} (h : F.IsRigid)
    (hs : LinearMap.ker F.forces = ⊥) {f : ι → E} (hf : F.IsBalancedLoad f) :
    ∃! t, F.forces t = f := by
  obtain ⟨t, ht⟩ := (h.mem_range_forces_iff f).2 hf
  exact ⟨t, ht, fun s hs' => LinearMap.ker_eq_bot.1 hs (hs'.trans ht.symm)⟩

end Counting

end PhysicsMath.Elasticity.Frames.Frame
