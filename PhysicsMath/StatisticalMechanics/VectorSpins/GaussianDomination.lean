module

public import PhysicsMath.Mathematics.GaussianKernelPositivity
public import PhysicsMath.Mathematics.TorusReflection
public import PhysicsMath.StatisticalMechanics.VectorSpins.Basic

/-!
# Reflection positivity and Gaussian domination

For `h : (ℤ/L)^d → ℝ^N` let

`Z(h) = ∫ exp (-(β/2) ∑_{x,i} ‖(φ_x - h_x) - (φ_{x+e_i} - h_{x+e_i})‖²) ∏ dν(φ_x)`.

A pair of planes between the sites cuts the torus with `L` even into two halves that a reflection
exchanges. The bonds across the planes join a site to its mirror image, and the Gaussian is a
positive kernel, so that `Z(h)² ≤ Z(h₋) Z(h₊)` for the two foldings `h₋`, `h₊` of `h`. It follows
that **`Z(h) ≤ Z(0)`** (Gaussian domination, Fröhlich, Simon and Spencer).

The measure `ν` is any finite measure here; unit length of the spins is not needed.

## Physical assumptions
None beyond those of `Basic.lean`: the energy of nearest neighbours and the measure `ν` are an
input that describes the system.

## Main definitions
- `bondSpread φ`: `∑_{x,i} ‖φ_x - φ_{x+e_i}‖²`
- `shiftedPartition ν β h`: `Z(h)`

## Main results
- `sq_shiftedPartition_le`: reflection positivity, `Z(h)² ≤ Z(h₋) Z(h₊)`
- `shiftedPartition_le`: Gaussian domination, `Z(h) ≤ Z(0)`

## Not covered
The quantum case (Dyson, Lieb and Simon).

## References
- J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry
  breaking*, Commun. Math. Phys. **50**, 79 (1976)
- J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, *Phase transitions and reflection positivity. I.
  General theory and long range lattice models*, Commun. Math. Phys. **62**, 1 (1978)
-/

@[expose] public section

open MeasureTheory Real Finset

namespace PhysicsMath.StatisticalMechanics.VectorSpins

open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.LatticeVibrations

variable {d L N : ℕ} [NeZero L]

/-- The sum `∑_{x,i} ‖φ_x - φ_{x+e_i}‖²` over the bonds of the torus. -/
noncomputable def bondSpread (φ : Site d L → Spin N) : ℝ :=
  ∑ b : Site d L × Fin d, ‖φ b.1 - φ (b.1 + step b.2)‖ ^ 2

/-- The partition function `Z(h)` of the Gaussian form of the energy, with the spins displaced by
`h`. -/
noncomputable def shiftedPartition (ν : Measure (Spin N)) (β : ℝ) (h : Site d L → Spin N) : ℝ :=
  ∫ φ, exp (-(β / 2) * bondSpread (φ - h)) ∂Measure.pi fun _ : Site d L => ν

theorem bondSpread_nonneg (φ : Site d L → Spin N) : 0 ≤ bondSpread φ :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_bondSpread : Continuous (bondSpread : (Site d L → Spin N) → ℝ) := by
  unfold bondSpread
  fun_prop

theorem shiftedPartition_nonneg (ν : Measure (Spin N)) (β : ℝ) (h : Site d L → Spin N) :
    0 ≤ shiftedPartition ν β h :=
  integral_nonneg fun _ => (exp_pos _).le

/-! ### The two halves -/

variable (i₀ : Fin d) (c : ZMod L)

/-- The sites of one half. -/
private abbrev Half := {x : Site d L // InHalf i₀ c x}

variable {i₀ c}

/-- The configuration that is `u` on the half and the mirror image of `v` outside. -/
private def glue (u v : Half i₀ c → Spin N) (hL : Even L) : Site d L → Spin N := fun x =>
  if h : InHalf i₀ c x then u ⟨x, h⟩
  else v ⟨torusReflect i₀ c x, (inHalf_torusReflect hL x).2 h⟩

private theorem glue_of_inHalf (hL : Even L) (u v : Half i₀ c → Spin N) {x : Site d L}
    (hx : InHalf i₀ c x) : glue u v hL x = u ⟨x, hx⟩ :=
  dite_eq_left hx

private theorem glue_reflect (hL : Even L) (u v : Half i₀ c → Spin N) {x : Site d L}
    (hx : InHalf i₀ c x) : glue u v hL (torusReflect i₀ c x) = v ⟨x, hx⟩ := by
  rw [glue, dite_eq_right (by rw [inHalf_torusReflect hL]; exact not_not.2 hx)]
  simp only [torusReflect_torusReflect]

/-- The part of `bondSpread` from the bonds inside the half, for spins `w` given on the half. -/
private noncomputable def inner (hL : Even L) (w : Half i₀ c → Spin N) : ℝ :=
  ∑ b ∈ halfBonds i₀ c,
    ‖glue w w hL b.1 - glue w w hL (b.1 + torusStep b.2)‖ ^ 2

/-- The displacements at the crossing bonds, as one vector. -/
private noncomputable def boundary (β : ℝ) (w : Half i₀ c → Spin N) :
    PiLp 2 fun _ : {b : Site d L × Fin d // b ∈ crossingBonds i₀ c} => Spin N :=
  WithLp.toLp 2 fun b => √β • w ⟨nearEnd i₀ c b.1, inHalf_nearEnd b.2⟩

/-- The Boltzmann factor of the bonds inside a half. -/
private noncomputable def halfWeight (hL : Even L) (β : ℝ) (w : Half i₀ c → Spin N) : ℝ :=
  exp (-(β / 2) * inner hL w)

private theorem measurable_halfWeight (hL : Even L) (β : ℝ) :
    Measurable (halfWeight hL β : (Half i₀ c → Spin N) → ℝ) := by
  have : Continuous (inner hL : (Half i₀ c → Spin N) → ℝ) := by
    have hg : ∀ x : Site d L, Continuous fun w : Half i₀ c → Spin N => glue w w hL x := by
      intro x
      unfold glue
      split_ifs <;> exact continuous_apply _
    unfold inner
    exact continuous_finsetSum _ fun b _ => ((hg _).sub (hg _)).norm.pow 2
  unfold halfWeight
  fun_prop

/-- `Z` as a coupling of the two halves. -/
private noncomputable def coupled (hL : Even L) (ν : Measure (Spin N)) (β : ℝ)
    (h₁ h₂ : Half i₀ c → Spin N) : ℝ :=
  ∫ u, ∫ v, halfWeight hL β (u - h₁) * halfWeight hL β (v - h₂)
      * exp (-‖boundary β (u - h₁) - boundary β (v - h₂)‖ ^ 2 / 2)
    ∂(Measure.pi fun _ : Half i₀ c => ν) ∂(Measure.pi fun _ : Half i₀ c => ν)

/-- The sites are those of the half and their mirror images. -/
private noncomputable def halves (hL : Even L) : Half i₀ c ⊕ Half i₀ c ≃ Site d L :=
  Equiv.ofBijective (Sum.elim (fun x => x.1) fun x => torusReflect i₀ c x.1) <| by
    constructor
    · rintro (x | x) (y | y) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · rw [Subtype.ext h]
      · exact absurd (h ▸ x.2) (by rw [inHalf_torusReflect hL]; exact not_not.2 y.2)
      · exact absurd (h.symm ▸ y.2) (by rw [inHalf_torusReflect hL]; exact not_not.2 x.2)
      · have := congrArg (torusReflect i₀ c) h
        simp only [torusReflect_torusReflect] at this
        rw [Subtype.ext this]
    · intro x
      by_cases hx : InHalf i₀ c x
      · exact ⟨.inl ⟨x, hx⟩, rfl⟩
      · exact ⟨.inr ⟨torusReflect i₀ c x, (inHalf_torusReflect hL x).2 hx⟩,
          torusReflect_torusReflect x⟩

private theorem integral_eq_integral_halves (hL : Even L) (ν : Measure (Spin N)) [IsFiniteMeasure ν]
    {f : (Site d L → Spin N) → ℝ} (hf : Integrable f (Measure.pi fun _ : Site d L => ν)) :
    ∫ φ, f φ ∂(Measure.pi fun _ : Site d L => ν)
      = ∫ u, ∫ v, f (glue u v hL) ∂(Measure.pi fun _ : Half i₀ c => ν)
          ∂(Measure.pi fun _ : Half i₀ c => ν) := by
  have h1 := measurePreserving_piCongrLeft (fun _ : Site d L => ν) (halves (i₀ := i₀) (c := c) hL)
  have h2 := (measurePreserving_sumPiEquivProdPi_symm
    fun _ : Half i₀ c ⊕ Half i₀ c => ν)
  have h := h2.trans h1
  have happ : ∀ p : (Half i₀ c → Spin N) × (Half i₀ c → Spin N),
      (MeasurableEquiv.piCongrLeft (fun _ : Site d L => Spin N) (halves hL))
        ((MeasurableEquiv.sumPiEquivProdPi fun _ : Half i₀ c ⊕ Half i₀ c => Spin N).symm p)
        = glue p.1 p.2 hL := by
    intro p
    funext x
    obtain ⟨s, rfl⟩ := (halves (i₀ := i₀) (c := c) hL).surjective x
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
    rcases s with s | s
    · exact (glue_of_inHalf hL p.1 p.2 s.2).symm
    · exact (glue_reflect hL p.1 p.2 s.2).symm
  have hcomp := h.integrable_comp_of_integrable hf
  rw [← h.integral_comp' f, integral_prod]
  · exact integral_congr_ae (.of_forall fun u => integral_congr_ae (.of_forall fun v =>
      congrArg f (happ (u, v))))
  · exact hcomp

private theorem integrable_weight (ν : Measure (Spin N)) [IsFiniteMeasure ν] {β : ℝ} (hβ : 0 ≤ β)
    (h : Site d L → Spin N) :
    Integrable (fun φ => exp (-(β / 2) * bondSpread (φ - h)))
      (Measure.pi fun _ : Site d L => ν) := by
  have hc : Continuous fun φ : Site d L → Spin N => exp (-(β / 2) * bondSpread (φ - h)) :=
    continuous_exp.comp (continuous_const.mul
      (continuous_bondSpread.comp (continuous_id.sub continuous_const)))
  refine .of_bound hc.aestronglyMeasurable 1 (.of_forall fun φ => ?_)
  rw [Real.norm_of_nonneg (exp_pos _).le]
  exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (bondSpread_nonneg _))

/-- **The bonds split** into those of the two halves and the crossing ones. -/
private theorem shiftedPartition_eq_coupled (hL : Even L) (ν : Measure (Spin N))
    [IsFiniteMeasure ν] {β : ℝ} (hβ : 0 ≤ β) (h : Site d L → Spin N) :
    shiftedPartition ν β h
      = coupled hL ν β (fun x : Half i₀ c => h x) (fun x => h (torusReflect i₀ c x)) := by
  rw [shiftedPartition, integral_eq_integral_halves (i₀ := i₀) (c := c) hL ν
    (integrable_weight ν hβ h), coupled]
  refine integral_congr_ae (.of_forall fun u => integral_congr_ae (.of_forall fun v => ?_))
  set g : Site d L → Spin N := glue u v hL - h with hg
  set u' : Half i₀ c → Spin N := u - fun x : Half i₀ c => h x.1 with hu'
  set v' : Half i₀ c → Spin N := v - fun x : Half i₀ c => h (torusReflect i₀ c x.1) with hv'
  have hgu : ∀ (x : Site d L) (hx : InHalf i₀ c x), g x = u' ⟨x, hx⟩ := fun x hx => by
    simp only [hg, hu', Pi.sub_apply, glue_of_inHalf hL u v hx]
  have hgv : ∀ (x : Site d L) (hx : InHalf i₀ c x), g (torusReflect i₀ c x) = v' ⟨x, hx⟩ :=
    fun x hx => by simp only [hg, hv', Pi.sub_apply, glue_reflect hL u v hx]
  have hsplit : bondSpread g = inner hL u' + inner hL v'
      + ∑ b : {b : Site d L × Fin d // b ∈ crossingBonds i₀ c},
        ‖u' ⟨nearEnd i₀ c b.1, inHalf_nearEnd b.2⟩
          - v' ⟨nearEnd i₀ c b.1, inHalf_nearEnd b.2⟩‖ ^ 2 := by
    refine (sum_bonds_reflect (i₀ := i₀) (c := c) hL (fun x y => ‖g x - g y‖ ^ 2)
      fun x y => by rw [norm_sub_rev]).trans ?_
    congr 1
    · congr 1
      · refine sum_congr rfl fun b hb => ?_
        rw [halfBonds, mem_filter] at hb
        rw [hgu _ hb.2.1, hgu _ hb.2.2, glue_of_inHalf hL _ _ hb.2.1,
          glue_of_inHalf hL _ _ hb.2.2]
      · refine sum_congr rfl fun b hb => ?_
        rw [halfBonds, mem_filter] at hb
        rw [hgv _ hb.2.1, hgv _ hb.2.2, glue_of_inHalf hL _ _ hb.2.1,
          glue_of_inHalf hL _ _ hb.2.2]
    · rw [← sum_coe_sort (crossingBonds i₀ c)]
      exact sum_congr rfl fun b _ => by
        rw [hgu _ (inHalf_nearEnd b.2), hgv _ (inHalf_nearEnd b.2)]
  have hnorm : ‖boundary β u' - boundary β v'‖ ^ 2
      = β * ∑ b : {b : Site d L × Fin d // b ∈ crossingBonds i₀ c},
        ‖u' ⟨nearEnd i₀ c b.1, inHalf_nearEnd b.2⟩
          - v' ⟨nearEnd i₀ c b.1, inHalf_nearEnd b.2⟩‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp only [boundary, PiLp.sub_apply, ← smul_sub, norm_smul, mul_pow,
      Real.norm_of_nonneg (sqrt_nonneg _), sq_sqrt hβ]
  simp only [halfWeight, ← exp_add]
  rw [hsplit, hnorm]
  congr 1
  ring

/-- The inequality of Cauchy and Schwarz for the coupled halves. -/
private theorem sq_coupled_le (hL : Even L) (ν : Measure (Spin N)) [IsFiniteMeasure ν] {β : ℝ}
    (hβ : 0 ≤ β) (h₁ h₂ : Half i₀ c → Spin N) :
    coupled hL ν β h₁ h₂ ^ 2 ≤ coupled hL ν β h₁ h₁ * coupled hL ν β h₂ h₂ := by
  have hm : ∀ h : Half i₀ c → Spin N,
      Measurable (fun u : Half i₀ c → Spin N => halfWeight hL β (u - h)) := fun h =>
    (measurable_halfWeight hL β).comp (by fun_prop)
  have hi : ∀ h : Half i₀ c → Spin N, Integrable
      (fun u : Half i₀ c → Spin N => halfWeight hL β (u - h))
      (Measure.pi fun _ : Half i₀ c => ν) := fun h => by
    refine .of_bound (hm h).aestronglyMeasurable 1 (.of_forall fun u => ?_)
    rw [halfWeight, Real.norm_of_nonneg (exp_pos _).le]
    exact exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (sum_nonneg fun _ _ => sq_nonneg _))
  have hb : ∀ h : Half i₀ c → Spin N,
      Measurable (fun u : Half i₀ c → Spin N => boundary β (u - h)) := fun h => by
    have : Continuous (fun u : Half i₀ c → Spin N => boundary β (u - h)) := by
      unfold boundary
      exact (PiLp.continuous_toLp 2 _).comp (by fun_prop)
    exact this.measurable
  exact sq_integral_gaussian_coupling_le (hm h₁) (hm h₂) (hi h₁) (hi h₂) (hb h₁) (hb h₂)

/-! ### Reflection positivity and Gaussian domination -/

variable (i₀ c)

/-- **Reflection positivity**: `Z(h)² ≤ Z(h₋) Z(h₊)`, where `h₋` keeps the values of `h` on one
half and mirrors them to the other, and `h₊` does the same with the other half. -/
theorem sq_shiftedPartition_le (hL : Even L) (ν : Measure (Spin N)) [IsFiniteMeasure ν] {β : ℝ}
    (hβ : 0 ≤ β) (h : Site d L → Spin N) :
    shiftedPartition ν β h ^ 2
      ≤ shiftedPartition ν β (foldLow i₀ c h) * shiftedPartition ν β (foldHigh i₀ c h) := by
  have hout : ∀ x : Half i₀ c, ¬InHalf i₀ c (torusReflect i₀ c x.1) := fun x => by
    rw [inHalf_torusReflect hL]
    exact not_not.2 x.2
  have h1 : (fun x : Half i₀ c => foldLow i₀ c h x) = fun x : Half i₀ c => h x :=
    funext fun x => ite_eq_left x.2
  have h2 : (fun x : Half i₀ c => foldLow i₀ c h (torusReflect i₀ c x))
      = fun x : Half i₀ c => h x := funext fun x => by
    rw [foldLow, ite_eq_right (hout x), torusReflect_torusReflect]
  have h3 : (fun x : Half i₀ c => foldHigh i₀ c h x)
      = fun x : Half i₀ c => h (torusReflect i₀ c x) := funext fun x => ite_eq_left x.2
  have h4 : (fun x : Half i₀ c => foldHigh i₀ c h (torusReflect i₀ c x))
      = fun x : Half i₀ c => h (torusReflect i₀ c x) := funext fun x => ite_eq_right (hout x)
  rw [shiftedPartition_eq_coupled (i₀ := i₀) (c := c) hL ν hβ h,
    shiftedPartition_eq_coupled (i₀ := i₀) (c := c) hL ν hβ (foldLow i₀ c h),
    shiftedPartition_eq_coupled (i₀ := i₀) (c := c) hL ν hβ (foldHigh i₀ c h), h1, h2, h3, h4]
  exact sq_coupled_le hL ν hβ _ _

/-- Displacing all spins by the same amount changes nothing. -/
theorem shiftedPartition_const (ν : Measure (Spin N)) (β : ℝ) (a : Spin N) :
    shiftedPartition ν β (fun _ : Site d L => a)
      = shiftedPartition ν β (0 : Site d L → Spin N) := by
  refine integral_congr_ae (.of_forall fun φ => ?_)
  simp only [bondSpread, Pi.sub_apply, Pi.zero_apply, sub_zero, sub_sub_sub_cancel_right]

/-- **Gaussian domination**: `Z(h) ≤ Z(0)` on the torus with `L` even. -/
theorem shiftedPartition_le (hL : Even L) (ν : Measure (Spin N)) [IsFiniteMeasure ν] {β : ℝ}
    (hβ : 0 ≤ β) (h : Site d L → Spin N) :
    shiftedPartition ν β h ≤ shiftedPartition ν β (0 : Site d L → Spin N) := by
  obtain ⟨x₀, hx₀⟩ := exists_const_ge_of_sq_le_fold hL (shiftedPartition ν β)
    (shiftedPartition_nonneg ν β) (fun i₀ c h => sq_shiftedPartition_le i₀ c hL ν hβ h) h
  exact hx₀.trans_eq (shiftedPartition_const ν β _)

end PhysicsMath.StatisticalMechanics.VectorSpins
