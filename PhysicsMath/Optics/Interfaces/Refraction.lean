module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import PhysicsMath.Mathematics.Radius
public import PhysicsMath.Optics.Interfaces.PlaneWave

/-!
# The laws of reflection and refraction

An incident and a reflected plane wave in the first medium and a transmitted plane wave in the
second satisfy the postulate exactly if their tangential amplitudes, with their phases, match at
every time and every point of the plane. Since exponentials with different exponents are linearly
independent, the three waves then have the same frequency and the same tangential wave vector.
The laws of reflection and refraction follow.

## Physical assumptions
- `SolvesInterface`, `Postulates.lean`.
- The fields consist of an incident, a reflected and a transmitted plane wave. The reflected wave
  is not the incident one: it does not have the same normal wave vector.

## Main results
- `solvesInterface_iff_matching`: the boundary conditions for plane waves
- `phase_matching`, `phase_matching_transmitted`: equal frequencies and equal tangential wave
  vectors
- `reflected_wave_vector`, `transmitted_wave_vector`: the wave vectors lie in the plane of
  incidence
- `law_of_reflection`: the angle of reflection equals the angle of incidence
- `snell`: `n₁ sin θ₁ = n₂ sin θ₂`

## References
- J. D. Jackson, *Classical Electrodynamics*, §7.3
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped Matrix

namespace PhysicsMath.Optics.Interfaces

/-- The data of a plane wave: wave vector, frequency and the amplitudes of `E` and `B`. -/
@[ext]
structure Wave where
  /-- The wave vector. -/
  k : Fin 3 → ℂ
  /-- The angular frequency. -/
  ω : ℝ
  /-- The amplitude of `E`. -/
  e : Fin 3 → ℂ
  /-- The amplitude of `B`. -/
  b : Fin 3 → ℂ

/-- The electric field of a plane wave. -/
noncomputable def Wave.E (w : Wave) : VectorField ℂ :=
  planeWave w.k w.ω w.e

/-- The magnetic field of a plane wave. -/
noncomputable def Wave.B (w : Wave) : VectorField ℂ :=
  planeWave w.k w.ω w.b

/-- The wave is a solution of nonzero frequency of Maxwell's equations in `M`. The amplitudes may
vanish. -/
structure Wave.IsIn (w : Wave) (M : Medium) : Prop extends IsWave M w.k w.ω w.e w.b where
  frequency_ne_zero : w.ω ≠ 0

theorem MaxwellAt.add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {M : Medium}
    {E B E' B' : VectorField V} {x : FourVector} (h : MaxwellAt M E B x)
    (h' : MaxwellAt M E' B' x) (hE : Differentiable ℝ E) (hB : Differentiable ℝ B)
    (hE' : Differentiable ℝ E') (hB' : Differentiable ℝ B') :
    MaxwellAt M (E + E') (B + B') x := by
  have hadd : ∀ {F F' : VectorField V}, Differentiable ℝ F → Differentiable ℝ F' →
      ∀ (i : Fin 3) (μ : Fin 4), partialDeriv μ (fun y => (F + F') y i) x
        = partialDeriv μ (fun y => F y i) x + partialDeriv μ (fun y => F' y i) x :=
    fun hF hF' i μ => partialDeriv_add (differentiable_pi.1 hF i x) (differentiable_pi.1 hF' i x)
  have hdiv : ∀ {F F' : VectorField V}, Differentiable ℝ F → Differentiable ℝ F' →
      spatialDiv (F + F') x = spatialDiv F x + spatialDiv F' x := by
    intro F F' hF hF'
    simp only [spatialDiv, hadd hF hF', Finset.sum_add_distrib]
  have hcurl : ∀ {F F' : VectorField V}, Differentiable ℝ F → Differentiable ℝ F' →
      ∀ i, spatialCurl (F + F') x i = spatialCurl F x i + spatialCurl F' x i := by
    intro F F' hF hF' i
    fin_cases i <;> simp [spatialCurl, -Pi.add_apply, hadd hF hF'] <;> abel
  refine ⟨?_, fun i => ?_, ?_, fun i => ?_⟩
  · rw [hdiv hE hE', smul_add, h.gauss, h'.gauss, add_zero]
  · rw [hcurl hB hB', hadd hE hE', smul_add, smul_add, h.ampere i, h'.ampere i]
  · rw [hdiv hB hB', h.gauss_magnetism, h'.gauss_magnetism, add_zero]
  · rw [hcurl hE hE', hadd hB hB', h.faraday i, h'.faraday i, neg_add]

/-! ### The boundary conditions for plane waves -/

/-- The tangential components `(E_x, E_y, H_x, H_y)` of the amplitudes of a wave in a medium of
permeability `μ`. -/
noncomputable def tangentialAmplitude (μ : ℝ) (w : Wave) : Fin 4 → ℂ :=
  ![w.e 0, w.e 1, w.b 0 / μ, w.b 1 / μ]

/-- The exponent of the phase on the interface, as coefficients of `(t, x, y)`. -/
def interfaceExponent (w : Wave) : Fin 3 → ℂ :=
  ![-(w.ω : ℂ), w.k 0, w.k 1]

/-- The character `(t, x, y) ↦ exp(i(λ₀ t + λ₁ x + λ₂ y))`. -/
noncomputable def character (l : Fin 3 → ℂ) : Multiplicative (Fin 3 → ℝ) →* ℂ where
  toFun p := exp (I * ∑ j, l j * (p.toAdd j : ℂ))
  map_one' := by simp
  map_mul' p q := by
    rw [← exp_add]
    simp [mul_add, Finset.sum_add_distrib]

theorem character_apply (l : Fin 3 → ℂ) (p : Fin 3 → ℝ) :
    character l (Multiplicative.ofAdd p) = exp (I * ∑ j, l j * (p j : ℂ)) :=
  rfl

/-- On the interface the phase of a wave is a character of `(t, x, y)`. -/
theorem phase_eq_character (w : Wave) {x : FourVector} (hx : x 3 = 0) :
    phase w.k w.ω x = character (interfaceExponent w) (Multiplicative.ofAdd ![x 0, x 1, x 2]) := by
  rw [phase, phaseExponent_apply, character_apply, hx]
  congr 2
  simp [interfaceExponent, Fin.sum_univ_three]
  ring

theorem character_injective : Function.Injective character := by
  intro l l' h
  funext j
  have hd : ∀ m : Fin 3 → ℂ, HasDerivAt
      (fun s : ℝ => character m (Multiplicative.ofAdd (Pi.single j s))) (I * m j) 0 := by
    intro m
    have h1 : (fun s : ℝ => character m (Multiplicative.ofAdd (Pi.single j s)))
        = fun s : ℝ => exp (I * m j * s) := by
      funext s
      rw [character_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp),
        Pi.single_eq_same, mul_assoc]
    rw [h1]
    simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (I * m j)).cexp
  have h2 := hd l
  rw [h] at h2
  exact mul_left_cancel₀ I_ne_zero (h2.unique (hd l'))

/-- **The boundary conditions for plane waves**: the fields of an incident wave `i`, a reflected
wave `r` and a transmitted wave `t` satisfy the postulate exactly if the tangential amplitudes,
with their phases, match on the whole interface. -/
theorem solvesInterface_iff_matching {M₁ M₂ : Medium} {i r t : Wave} (hi : i.IsIn M₁)
    (hr : r.IsIn M₁) (ht : t.IsIn M₂) :
    SolvesInterface M₁ M₂ (i.E + r.E) (i.B + r.B) t.E t.B ↔
      ∀ p : Multiplicative (Fin 3 → ℝ),
        character (interfaceExponent i) p • tangentialAmplitude M₁.μ i
          + character (interfaceExponent r) p • tangentialAmplitude M₁.μ r
          = character (interfaceExponent t) p • tangentialAmplitude M₂.μ t := by
  have hd : ∀ (k : Fin 3 → ℂ) (ω : ℝ) (a : Fin 3 → ℂ), Differentiable ℝ (planeWave k ω a) :=
    fun k ω a => (contDiff_planeWave k ω a (n := 1)).differentiable one_ne_zero
  constructor
  · intro h p
    set x : FourVector := ![p.toAdd 0, p.toAdd 1, p.toAdd 2, 0] with hx
    have hx3 : x 3 = 0 := rfl
    have hp : Multiplicative.ofAdd ![x 0, x 1, x 2] = p := by
      refine congrArg Multiplicative.ofAdd (?_ : _ = p.toAdd)
      funext j
      fin_cases j <;> rfl
    have hph : ∀ w : Wave, phase w.k w.ω x = character (interfaceExponent w) p := fun w => by
      rw [phase_eq_character w hx3, hp]
    have hE := h.tangential_E x hx3
    have hH := h.tangential_H x hx3
    simp only [Wave.E, Wave.B, planeWave, Pi.add_apply, hph, real_smul, ofReal_inv] at hE hH
    funext m
    fin_cases m <;> simp only [tangentialAmplitude, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · change _ * i.e 0 + _ * r.e 0 = _ * t.e 0
      linear_combination hE.1
    · change _ * i.e 1 + _ * r.e 1 = _ * t.e 1
      linear_combination hE.2
    · change _ * (i.b 0 / M₁.μ) + _ * (r.b 0 / M₁.μ) = _ * (t.b 0 / M₂.μ)
      linear_combination hH.1
    · change _ * (i.b 1 / M₁.μ) + _ * (r.b 1 / M₁.μ) = _ * (t.b 1 / M₂.μ)
      linear_combination hH.2
  · intro h
    have hm : ∀ x : FourVector, x 3 = 0 → ∀ m : Fin 4,
        phase i.k i.ω x * tangentialAmplitude M₁.μ i m
          + phase r.k r.ω x * tangentialAmplitude M₁.μ r m
          = phase t.k t.ω x * tangentialAmplitude M₂.μ t m := by
      intro x hx m
      have := congrFun (h (Multiplicative.ofAdd ![x 0, x 1, x 2])) m
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← phase_eq_character _ hx] using this
    refine
      { contDiff_E₁ := (contDiff_planeWave _ _ _).add (contDiff_planeWave _ _ _)
        contDiff_B₁ := (contDiff_planeWave _ _ _).add (contDiff_planeWave _ _ _)
        contDiff_E₂ := contDiff_planeWave _ _ _
        contDiff_B₂ := contDiff_planeWave _ _ _
        maxwell₁ := fun x _ => ((maxwellAt_planeWave_iff _ _ _ _ _ x).2 hi.toIsWave).add
          ((maxwellAt_planeWave_iff _ _ _ _ _ x).2 hr.toIsWave)
          (hd _ _ _) (hd _ _ _) (hd _ _ _) (hd _ _ _)
        maxwell₂ := fun x _ => (maxwellAt_planeWave_iff _ _ _ _ _ x).2 ht.toIsWave
        tangential_E := fun x hx => ?_
        tangential_H := fun x hx => ?_ }
    · constructor
      · have h0 := hm x hx 0
        change _ * i.e 0 + _ * r.e 0 = _ * t.e 0 at h0
        simp only [Wave.E, planeWave, Pi.add_apply]
        linear_combination h0
      · have h1 := hm x hx 1
        change _ * i.e 1 + _ * r.e 1 = _ * t.e 1 at h1
        simp only [Wave.E, planeWave, Pi.add_apply]
        linear_combination h1
    · constructor
      · have h2 := hm x hx 2
        change _ * (i.b 0 / M₁.μ) + _ * (r.b 0 / M₁.μ) = _ * (t.b 0 / M₂.μ) at h2
        simp only [Wave.B, planeWave, Pi.add_apply, real_smul, ofReal_inv]
        linear_combination h2
      · have h3 := hm x hx 3
        change _ * (i.b 1 / M₁.μ) + _ * (r.b 1 / M₁.μ) = _ * (t.b 1 / M₂.μ) at h3
        simp only [Wave.B, planeWave, Pi.add_apply, real_smul, ofReal_inv]
        linear_combination h3

/-! ### Phase matching -/

/-- A nonzero wave of nonzero frequency has a nonzero tangential amplitude. -/
theorem Wave.IsIn.tangentialAmplitude_ne_zero {w : Wave} {M : Medium} (h : w.IsIn M)
    (he : w.e ≠ 0) : tangentialAmplitude M.μ w ≠ 0 := by
  intro h0
  have hμ : (M.μ : ℂ) ≠ 0 := ofReal_ne_zero.2 M.μ_pos.ne'
  have hω : (w.ω : ℂ) ≠ 0 := ofReal_ne_zero.2 h.frequency_ne_zero
  have he0 : w.e 0 = 0 := congrFun h0 0
  have he1 : w.e 1 = 0 := congrFun h0 1
  have hb0 : w.b 0 = 0 := (div_eq_zero_iff.1 (congrFun h0 2)).resolve_right hμ
  have hb1 : w.b 1 = 0 := (div_eq_zero_iff.1 (congrFun h0 3)).resolve_right hμ
  have hb2 : w.b 2 = 0 := by
    have := congrFun h.cross_E 2
    simp [cross_apply, he0, he1] at this
    exact this.resolve_left h.frequency_ne_zero
  have hb : w.b = 0 := by
    funext j
    fin_cases j <;> assumption
  have := h.cross_B
  rw [hb, map_zero, eq_comm, neg_eq_zero, smul_eq_zero] at this
  refine he (this.resolve_left (mul_ne_zero (mul_ne_zero hω ?_) hμ))
  exact ofReal_ne_zero.2 M.ε_pos.ne'

/-- A wave without electric field has no tangential amplitude. -/
theorem Wave.IsIn.tangentialAmplitude_eq_zero {w : Wave} {M : Medium} (h : w.IsIn M)
    (he : w.e = 0) (μ : ℝ) : tangentialAmplitude μ w = 0 := by
  have hb : w.b = 0 := by
    have := h.cross_E
    rw [he, map_zero, eq_comm, smul_eq_zero] at this
    exact this.resolve_left (ofReal_ne_zero.2 h.frequency_ne_zero)
  funext j
  fin_cases j <;> simp [tangentialAmplitude, he, hb]

theorem character_pair {l l' : Fin 3 → ℂ} (h : l ≠ l') {a b : Fin 4 → ℂ}
    (heq : ∀ p, character l p • a + character l' p • b = 0) : a = 0 ∧ b = 0 := by
  have hinj : Function.Injective ![l, l'] := by
    intro m n
    fin_cases m <;> fin_cases n <;> simp [h, h.symm]
  have hli := (linearIndependent_monoidHom (Multiplicative (Fin 3 → ℝ)) ℂ).comp
    (fun m => character (![l, l'] m)) (character_injective.comp hinj)
  rw [Fintype.linearIndependent_iff] at hli
  have key : ∀ j, a j = 0 ∧ b j = 0 := by
    intro j
    have := hli ![a j, b j] (by
      funext p
      have := congrFun (heq p) j
      simp [Fin.sum_univ_two]
      simpa [mul_comm] using this)
    exact ⟨this 0, this 1⟩
  exact ⟨funext fun j => (key j).1, funext fun j => (key j).2⟩

theorem character_triple {l l' l'' : Fin 3 → ℂ} (h₁ : l ≠ l') (h₂ : l ≠ l'') (h₃ : l' ≠ l'')
    {a b c : Fin 4 → ℂ}
    (heq : ∀ p, character l p • a + character l' p • b + character l'' p • c = 0) : a = 0 := by
  have hinj : Function.Injective ![l, l', l''] := by
    intro m n
    fin_cases m <;> fin_cases n <;> simp [h₁, h₂, h₃, h₁.symm, h₂.symm, h₃.symm]
  have hli := (linearIndependent_monoidHom (Multiplicative (Fin 3 → ℝ)) ℂ).comp
    (fun m => character (![l, l', l''] m)) (character_injective.comp hinj)
  rw [Fintype.linearIndependent_iff] at hli
  funext j
  exact hli ![a j, b j, c j] (by
    funext p
    have := congrFun (heq p) j
    simp [Fin.sum_univ_three]
    simpa [mul_comm] using this) 0

/-- **Phase matching**: the boundary conditions can hold at all times and all points of the
interface only if the three waves have the same frequency and the same tangential wave vector. -/
theorem phase_matching {M₁ M₂ : Medium} {i r t : Wave} (hi : i.IsIn M₁) (hr : r.IsIn M₁)
    (ht : t.IsIn M₂) (hie : i.e ≠ 0) (hre : r.e ≠ 0) (hte : t.e ≠ 0)
    (h : SolvesInterface M₁ M₂ (i.E + r.E) (i.B + r.B) t.E t.B) :
    (r.ω = i.ω ∧ r.k 0 = i.k 0 ∧ r.k 1 = i.k 1) ∧
      t.ω = i.ω ∧ t.k 0 = i.k 0 ∧ t.k 1 = i.k 1 := by
  have hm := (solvesInterface_iff_matching hi hr ht).1 h
  have vi := hi.tangentialAmplitude_ne_zero hie
  have vr := hr.tangentialAmplitude_ne_zero hre
  have vt := ht.tangentialAmplitude_ne_zero hte
  have key : interfaceExponent r = interfaceExponent i ∧
      interfaceExponent t = interfaceExponent i := by
    by_cases h1 : interfaceExponent i = interfaceExponent r
    · refine ⟨h1.symm, ?_⟩
      by_contra h2
      refine vt (neg_eq_zero.1 (character_pair (Ne.symm h2)
        (a := tangentialAmplitude M₁.μ i + tangentialAmplitude M₁.μ r)
        (b := -tangentialAmplitude M₂.μ t) fun p => ?_).2)
      rw [smul_add, smul_neg, ← sub_eq_add_neg, sub_eq_zero, ← hm p, h1]
    by_cases h2 : interfaceExponent i = interfaceExponent t
    · refine absurd (character_pair h1
        (a := tangentialAmplitude M₁.μ i - tangentialAmplitude M₂.μ t)
        (b := tangentialAmplitude M₁.μ r) fun p => ?_).2 vr
      rw [smul_sub, sub_add_eq_add_sub, sub_eq_zero, hm p, h2]
    by_cases h3 : interfaceExponent r = interfaceExponent t
    · refine absurd (character_pair h1 (a := tangentialAmplitude M₁.μ i)
        (b := tangentialAmplitude M₁.μ r - tangentialAmplitude M₂.μ t) fun p => ?_).1 vi
      rw [smul_sub, ← add_sub_assoc, sub_eq_zero, hm p, h3]
    refine absurd (character_triple h1 h2 h3 (a := tangentialAmplitude M₁.μ i)
      (b := tangentialAmplitude M₁.μ r) (c := -tangentialAmplitude M₂.μ t) fun p => ?_) vi
    rw [smul_neg, ← sub_eq_add_neg, sub_eq_zero, hm p]
  have get : ∀ w : Wave, interfaceExponent w = interfaceExponent i →
      w.ω = i.ω ∧ w.k 0 = i.k 0 ∧ w.k 1 = i.k 1 := by
    intro w hw
    refine ⟨?_, congrFun hw 1, congrFun hw 2⟩
    exact ofReal_injective (neg_injective (congrFun hw 0))
  exact ⟨get r key.1, get t key.2⟩

/-- **Phase matching of the transmitted wave**. It holds also if there is no reflected wave. -/
theorem phase_matching_transmitted {M₁ M₂ : Medium} {i r t : Wave} (hi : i.IsIn M₁)
    (hr : r.IsIn M₁) (ht : t.IsIn M₂) (hie : i.e ≠ 0) (hte : t.e ≠ 0)
    (h : SolvesInterface M₁ M₂ (i.E + r.E) (i.B + r.B) t.E t.B) :
    t.ω = i.ω ∧ t.k 0 = i.k 0 ∧ t.k 1 = i.k 1 := by
  by_cases hre : r.e = 0
  · have hm := (solvesInterface_iff_matching hi hr ht).1 h
    have key : interfaceExponent t = interfaceExponent i := by
      by_contra hne
      refine hi.tangentialAmplitude_ne_zero hie (character_pair (Ne.symm hne)
        (a := tangentialAmplitude M₁.μ i) (b := -tangentialAmplitude M₂.μ t) fun p => ?_).1
      have := hm p
      rw [hr.tangentialAmplitude_eq_zero hre, smul_zero, add_zero] at this
      rw [smul_neg, ← sub_eq_add_neg, sub_eq_zero, this]
    exact ⟨ofReal_injective (neg_injective (congrFun key 0)), congrFun key 1, congrFun key 2⟩
  · exact (phase_matching hi hr ht hie hre hte h).2

/-! ### Directions -/

/-- **The reflected wave vector** is the incident one with the normal component reversed, if the
reflected wave is not the incident one. -/
theorem reflected_wave_vector {M₁ M₂ : Medium} {i r t : Wave} (hi : i.IsIn M₁) (hr : r.IsIn M₁)
    (ht : t.IsIn M₂) (hie : i.e ≠ 0) (hre : r.e ≠ 0) (hte : t.e ≠ 0)
    (h : SolvesInterface M₁ M₂ (i.E + r.E) (i.B + r.B) t.E t.B) (hback : r.k 2 ≠ i.k 2) :
    r.k = ![i.k 0, i.k 1, -i.k 2] := by
  obtain ⟨⟨hω, h0, h1⟩, -⟩ := phase_matching hi hr ht hie hre hte h
  have h2 : r.k 2 = -i.k 2 := by
    have hd := hr.dispersion hre
    rw [hω, ← hi.dispersion hie] at hd
    simp only [dotProduct, Fin.sum_univ_three, h0, h1] at hd
    have : r.k 2 * r.k 2 = i.k 2 * i.k 2 := by linear_combination hd
    exact (mul_self_eq_mul_self_iff.1 this).resolve_left hback
  funext j
  fin_cases j <;> assumption

/-- **The transmitted wave vector** has the tangential components of the incident one, and its
normal component is fixed by the dispersion relation of the second medium. -/
theorem transmitted_wave_vector {M₁ M₂ : Medium} {i r t : Wave} (hi : i.IsIn M₁)
    (hr : r.IsIn M₁) (ht : t.IsIn M₂) (hie : i.e ≠ 0) (hte : t.e ≠ 0)
    (h : SolvesInterface M₁ M₂ (i.E + r.E) (i.B + r.B) t.E t.B) :
    t.k = ![i.k 0, i.k 1, t.k 2] ∧
      t.k 2 ^ 2 = M₂.ε * M₂.μ * i.ω ^ 2 - i.k 0 ^ 2 - i.k 1 ^ 2 := by
  obtain ⟨hω, h0, h1⟩ := phase_matching_transmitted hi hr ht hie hte h
  refine ⟨?_, ?_⟩
  · funext j
    fin_cases j <;> first | assumption | rfl
  · have hd := ht.dispersion hte
    rw [hω] at hd
    simp only [dotProduct, Fin.sum_univ_three, h0, h1] at hd
    linear_combination hd

/-- The angle, in `[0, π/2]`, between a real wave vector and the normal of the interface. -/
noncomputable def angleWithNormal (κ : Fin 3 → ℝ) : ℝ :=
  Real.arcsin (√(κ 0 ^ 2 + κ 1 ^ 2) / radius κ)

theorem sin_angleWithNormal (κ : Fin 3 → ℝ) :
    Real.sin (angleWithNormal κ) = √(κ 0 ^ 2 + κ 1 ^ 2) / radius κ := by
  have h0 : 0 ≤ √(κ 0 ^ 2 + κ 1 ^ 2) / radius κ :=
    div_nonneg (Real.sqrt_nonneg _) (radius_nonneg κ)
  refine Real.sin_arcsin (le_trans (by norm_num) h0) (div_le_one_of_le₀ ?_ (radius_nonneg κ))
  refine Real.sqrt_le_sqrt ?_
  simp only [radiusSq, Fin.sum_univ_three]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- The length of a real wave vector in a medium is `n|ω|`. -/
theorem radius_eq_index_mul {M : Medium} {w : Wave} (h : w.IsIn M) (he : w.e ≠ 0)
    {κ : Fin 3 → ℝ} (hk : ∀ j, w.k j = κ j) : radius κ = M.index * |w.ω| := by
  have hd := h.dispersion he
  simp only [dotProduct, hk] at hd
  have h1 : radiusSq κ = M.ε * M.μ * w.ω ^ 2 := by
    have : ∑ j, κ j * κ j = M.ε * M.μ * w.ω ^ 2 := by exact_mod_cast hd
    simpa only [radiusSq, pow_two] using this
  rw [radius, h1, Real.sqrt_mul (mul_pos M.ε_pos M.μ_pos).le, Real.sqrt_sq_eq_abs, Medium.index]

/-- **The law of reflection**: the angle of reflection equals the angle of incidence. -/
theorem law_of_reflection {M₁ M₂ : Medium} {i r t : Wave} (hi : i.IsIn M₁) (hr : r.IsIn M₁)
    (ht : t.IsIn M₂) (hie : i.e ≠ 0) (hre : r.e ≠ 0) (hte : t.e ≠ 0)
    (h : SolvesInterface M₁ M₂ (i.E + r.E) (i.B + r.B) t.E t.B) {κi κr : Fin 3 → ℝ}
    (hκi : ∀ j, i.k j = κi j) (hκr : ∀ j, r.k j = κr j) :
    angleWithNormal κr = angleWithNormal κi := by
  obtain ⟨⟨hω, h0, h1⟩, -⟩ := phase_matching hi hr ht hie hre hte h
  have e0 : κr 0 = κi 0 := by exact_mod_cast (hκr 0).symm.trans (h0.trans (hκi 0))
  have e1 : κr 1 = κi 1 := by exact_mod_cast (hκr 1).symm.trans (h1.trans (hκi 1))
  rw [angleWithNormal, angleWithNormal, e0, e1, radius_eq_index_mul hr hre hκr,
    radius_eq_index_mul hi hie hκi, hω]

/-- **Snell's law**: `n₁ sin θ₁ = n₂ sin θ₂`. The reflected wave may vanish, as at Brewster's
angle. -/
theorem snell {M₁ M₂ : Medium} {i r t : Wave} (hi : i.IsIn M₁) (hr : r.IsIn M₁)
    (ht : t.IsIn M₂) (hie : i.e ≠ 0) (hte : t.e ≠ 0)
    (h : SolvesInterface M₁ M₂ (i.E + r.E) (i.B + r.B) t.E t.B) {κi κt : Fin 3 → ℝ}
    (hκi : ∀ j, i.k j = κi j) (hκt : ∀ j, t.k j = κt j) :
    M₁.index * Real.sin (angleWithNormal κi) = M₂.index * Real.sin (angleWithNormal κt) := by
  obtain ⟨hω, h0, h1⟩ := phase_matching_transmitted hi hr ht hie hte h
  have e0 : κt 0 = κi 0 := by exact_mod_cast (hκt 0).symm.trans (h0.trans (hκi 0))
  have e1 : κt 1 = κi 1 := by exact_mod_cast (hκt 1).symm.trans (h1.trans (hκi 1))
  have hω0 : |i.ω| ≠ 0 := abs_ne_zero.2 hi.frequency_ne_zero
  rw [sin_angleWithNormal, sin_angleWithNormal, e0, e1, radius_eq_index_mul hi hie hκi,
    radius_eq_index_mul ht hte hκt, hω]
  have := M₁.index_pos.ne'
  have := M₂.index_pos.ne'
  field_simp

end PhysicsMath.Optics.Interfaces
