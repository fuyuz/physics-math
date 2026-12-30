module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Module
public import PhysicsMath.CondensedMatter.LuttingerLiquid.FilledSea
public import PhysicsMath.Mathematics.FinsumOperator

/-!
# Density waves of fermions and the anomalous commutator

The Fourier components of the density of the fermions of `FilledSea.lean` are
`ρ(q) = ∑_l c'_{l+q} c_l` (`q ≠ 0`, in units of `2π/L`): only finitely many terms do not vanish on
a given vector. Densities of finitely many particles commute. Above a filled sea they do not:
`[ρ(q), ρ(-q)] = -q` (Mattis and Lieb; Schwinger's term). So `ρ(-q)/√q` and `ρ(q)/√q`, `q > 0`, are
the annihilation and creation operators of independent oscillators: the waves of the density are
bosons.

## Physical assumptions
Those of `FilledSea.lean`: the anticommutation relations and the filled sea.

## Main results
- `density_apply_eq_sum`: `ρ(q)` as a finite sum; a larger window gives the same
- `density_creation`, `density_annihilation`: `[ρ(q), c'_k] = c'_{k+q}`, `[ρ(q), c_k] = -c_{k-q}`
- `density_commutator`: `[ρ(q), ρ(p)] = -q δ_{p+q,0}`
- `boson_commutator`: `[b_q, b'_p] = δ_{qp}`, `[b_q, b_p] = 0 = [b'_q, b'_p]`

## Not covered
Adjoints and the Hilbert space; the completeness of the states of the density waves in a sector of
given particle number (the boson representation of the field `c_l`).

## References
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

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {c c' : ℤ → Module.End ℂ V} {v : V}
  {k l p q s M a b : ℤ}

theorem IsSeaFermions.finite_density (h : IsSeaFermions c c') (hq : q ≠ 0) (v : V) :
    (support fun l => (c' (l + q) * c l) v).Finite := by
  obtain ⟨M, hw, hM⟩ := ((h.eventually_isWindow v).and (eventually_ge_atTop 0)).exists
  refine (Icc (-M - |q|) M).finite_toSet.subset fun l hl => ?_
  by_contra hmem
  rw [mem_coe, mem_Icc, not_and_or, not_le, not_le] at hmem
  refine hl ?_
  simp only [mul_apply_eq_comp]
  rcases hmem with hlt | hgt
  · have h2 := le_abs_self q
    have h3 := abs_nonneg q
    rw [h.c'_c_of_ne (by omega), hw.below _ (by omega), map_zero, neg_zero]
  · rw [hw.above l hgt, map_zero]

/-- The **density** `ρ(q) = ∑_l c'_{l+q} c_l` with momentum `q` (in units of `2π/L`), for `q ≠ 0`.
For `q = 0`, where the sum has infinitely many terms, the value is `0`; see `number` for the number
of particles. -/
noncomputable def density (h : IsSeaFermions c c') (q : ℤ) : Module.End ℂ V :=
  if hq : q ≠ 0 then finsumEnd (fun l => c' (l + q) * c l) (h.finite_density hq) else 0

@[simp]
theorem density_zero (h : IsSeaFermions c c') : density h 0 = 0 :=
  dite_eq_right (not_not_intro rfl)

/-- **The density as a finite sum**: for a window `M` of the vector, any interval `[a, b]` with
`a ≤ -M` and `M + q ≤ b` will do. -/
theorem density_apply_eq_sum (h : IsSeaFermions c c') (hv : IsWindow c c' v M) (hq : q ≠ 0)
    (ha : a ≤ -M) (hb : M + q ≤ b) :
    density h q v = ∑ l ∈ Icc a b, c' l (c (l - q) v) := by
  rw [density, dite_eq_left hq, finsumEnd_apply, ← finsum_comp_equiv (Equiv.subRight q)]
  simp only [Equiv.subRight_apply, sub_add_cancel, mul_apply_eq_comp]
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  by_contra hmem
  rw [mem_coe, mem_Icc, not_and_or, not_le, not_le] at hmem
  refine hl ?_
  dsimp only
  rcases hmem with hlt | hgt
  · rw [h.c'_c_of_ne (by omega), hv.below l (by omega), map_zero, neg_zero]
  · rw [hv.above (l - q) (by omega), map_zero]

/-- `[ρ(q), c'_k] = c'_{k+q}`: the density moves a particle by `q`. -/
theorem density_creation (h : IsSeaFermions c c') (hq : q ≠ 0) (k : ℤ) (v : V) :
    density h q (c' k v) = c' k (density h q v) + c' (k + q) v := by
  obtain ⟨R, ⟨⟨hv, hw⟩, hR⟩, hk⟩ := ((((h.eventually_isWindow v).and
    (h.eventually_isWindow (c' k v))).and (eventually_ge_atTop (|k| + |q|))).and
    (eventually_ge_atTop 0)).exists
  have h1 := le_abs_self q
  have h2 := neg_abs_le q
  have h3 := le_abs_self k
  have h4 := neg_abs_le k
  have hs : ∀ x, IsWindow c c' x R →
      density h q x = ∑ l ∈ Icc (-(2 * R)) (2 * R), c' l (c (l - q) x) := fun x hx =>
    density_apply_eq_sum h hx hq (by omega) (by omega)
  have hterm : ∀ l, c' l (c (l - q) (c' k v))
      = c' k (c' l (c (l - q) v)) + if l = k + q then c' l v else 0 := by
    intro l
    rw [h.c_c', map_sub, h.c'_c' l k, sub_neg_eq_add, add_comm]
    congr 1
    rw [apply_ite (c' l), map_zero]
    exact if_congr (by omega) rfl rfl
  rw [hs _ hw, hs _ hv, map_sum]
  simp only [hterm, sum_add_distrib, sum_ite_eq']
  rw [ite_eq_left (mem_Icc.2 (by omega))]

/-- `[ρ(q), c_k] = -c_{k-q}`. -/
theorem density_annihilation (h : IsSeaFermions c c') (hq : q ≠ 0) (k : ℤ) (v : V) :
    density h q (c k v) = c k (density h q v) - c (k - q) v := by
  obtain ⟨R, ⟨⟨hv, hw⟩, hR⟩, hk⟩ := ((((h.eventually_isWindow v).and
    (h.eventually_isWindow (c k v))).and (eventually_ge_atTop (|k| + |q|))).and
    (eventually_ge_atTop 0)).exists
  have h1 := le_abs_self q
  have h2 := neg_abs_le q
  have h3 := le_abs_self k
  have h4 := neg_abs_le k
  have hs : ∀ x, IsWindow c c' x R →
      density h q x = ∑ l ∈ Icc (-(2 * R)) (2 * R), c' l (c (l - q) x) := fun x hx =>
    density_apply_eq_sum h hx hq (by omega) (by omega)
  have hterm : ∀ l, c' l (c (l - q) (c k v))
      = c k (c' l (c (l - q) v)) - if l = k then c (l - q) v else 0 := by
    intro l
    rw [h.c_c (l - q) k, map_neg, h.c_c' k l]
    simp only [eq_comm (a := k)]
    abel
  rw [hs _ hw, hs _ hv, map_sum]
  simp only [hterm, sum_sub_distrib, sum_ite_eq']
  rw [ite_eq_left (mem_Icc.2 (by omega))]

/-- **The anomalous commutator** (Mattis and Lieb): `[ρ(q), ρ(p)] = -q` if `p = -q`, and `0`
otherwise. The number `-q` counts the levels of the filled sea: `∑_l (n_l - n_{l-q}) = -q`. -/
theorem density_commutator (h : IsSeaFermions c c') (q p : ℤ) (v : V) :
    density h q (density h p v) - density h p (density h q v)
      = if p + q = 0 then (-q : ℂ) • v else 0 := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  rcases eq_or_ne p 0 with rfl | hp
  · simp [hq]
  obtain ⟨M, ⟨hv, hw⟩, hM⟩ := (((h.eventually_isWindow v).and
    (h.eventually_isWindow (density h q v))).and (eventually_ge_atTop 0)).exists
  have h1 := le_abs_self q
  have h2 := neg_abs_le q
  have h3 := le_abs_self p
  have h4 := neg_abs_le p
  have h5 := abs_nonneg p
  have h6 := abs_nonneg q
  set R := M + |p| + |q| with hR
  -- `ρ(q) ρ(p) v`, term by term
  have key : density h q (density h p v)
      = density h p (density h q v)
        + ((∑ l ∈ Icc (-R + q) (R + q), c' l (c (l - p - q) v))
          - ∑ l ∈ Icc (-R) R, c' l (c (l - p - q) v)) := by
    have hterm : ∀ l, density h q (c' l (c (l - p) v))
        = c' l (c (l - p) (density h q v)) + c' (l + q) (c (l - p) v)
          - c' l (c (l - p - q) v) := by
      intro l
      rw [density_creation h hq, density_annihilation h hq, map_sub]
      abel
    have hshift : ∑ l ∈ Icc (-R) R, c' (l + q) (c (l - p) v)
        = ∑ l ∈ Icc (-R + q) (R + q), c' l (c (l - p - q) v) := by
      rw [← map_add_right_Icc, sum_map]
      exact sum_congr rfl fun l _ => by
        rw [addRightEmbedding_apply, show l + q - p - q = l - p by ring]
    rw [density_apply_eq_sum h hv hp (a := -R) (b := R) (by omega) (by omega), map_sum,
      density_apply_eq_sum h hw hp (a := -R) (b := R) (by omega) (by omega)]
    simp only [hterm, sum_sub_distrib, sum_add_distrib, hshift]
    abel
  rw [key, add_sub_cancel_left]
  split_ifs with hpq
  · have hl : ∀ l, c' l (c (l - p - q) v) = occupation c c' l v := fun l => by
      rw [show l - p - q = l by omega, occupation, mul_apply_eq_comp]
    simp only [hl]
    rw [h.sum_occupation_eq hv hM (a := -R + q) (b := R + q) (by omega) (by omega),
      h.sum_occupation_eq hv hM (a := -R) (b := R) (by omega) (by omega), add_sub_add_left_eq_sub,
      ← sub_smul]
    congr 1
    push_cast
    ring
  · have hs : ∀ a b : ℤ, a ≤ -M → M + (p + q) ≤ b →
        density h (p + q) v = ∑ l ∈ Icc a b, c' l (c (l - p - q) v) := fun a b ha hb => by
      rw [density_apply_eq_sum h hv hpq ha hb]
      simp only [sub_sub]
    rw [← hs _ _ (by omega) (by omega), ← hs _ _ (by omega) (by omega), sub_self]

/-! ### The oscillators -/

/-- The annihilation operator `b_q = ρ(-q)/√q` of the density wave with momentum `q > 0`. -/
noncomputable def bosonAnnihilation (h : IsSeaFermions c c') (q : ℤ) : Module.End ℂ V :=
  ((√q : ℝ) : ℂ)⁻¹ • density h (-q)

/-- The creation operator `b'_q = ρ(q)/√q` of the density wave with momentum `q > 0`. -/
noncomputable def bosonCreation (h : IsSeaFermions c c') (q : ℤ) : Module.End ℂ V :=
  ((√q : ℝ) : ℂ)⁻¹ • density h q

/-- **The density waves are bosons**: `[b_q, b'_p] = δ_{qp}` for positive momenta. -/
theorem boson_commutator (h : IsSeaFermions c c') (hq : 0 < q) (hp : 0 < p) :
    bosonAnnihilation h q * bosonCreation h p - bosonCreation h p * bosonAnnihilation h q
      = if q = p then 1 else 0 := by
  refine LinearMap.ext fun v => ?_
  simp only [bosonAnnihilation, bosonCreation, smul_mul_smul_comm, LinearMap.sub_apply,
    LinearMap.smul_apply, mul_apply_eq_comp]
  rw [mul_comm ((√p : ℝ) : ℂ)⁻¹, ← smul_sub, density_commutator]
  rcases eq_or_ne q p with rfl | hqp
  · rw [ite_eq_left (by omega), ite_eq_left rfl, smul_smul]
    have hs : ((√q : ℝ) : ℂ) * ((√q : ℝ) : ℂ) = (q : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (by exact_mod_cast hq.le : (0 : ℝ) ≤ q)
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [← mul_inv, hs, Int.cast_neg, neg_neg, inv_mul_cancel₀ hq0, one_smul,
      one_apply_eq_self]
  · rw [ite_eq_right (by omega), ite_eq_right hqp, smul_zero, LinearMap.zero_apply]

/-- The annihilation operators of the density waves commute with each other, and so do the creation
operators. -/
theorem boson_commute (h : IsSeaFermions c c') (hq : 0 < q) (hp : 0 < p) :
    Commute (bosonAnnihilation h q) (bosonAnnihilation h p)
      ∧ Commute (bosonCreation h q) (bosonCreation h p) := by
  have key : ∀ r s : ℤ, s + r ≠ 0 → Commute (density h r) (density h s) := by
    intro r s hrs
    refine LinearMap.ext fun v => ?_
    have e := density_commutator h r s v
    rwa [ite_eq_right hrs, sub_eq_zero] at e
  exact ⟨((key _ _ (by omega)).smul_left _).smul_right _,
    ((key _ _ (by omega)).smul_left _).smul_right _⟩

end PhysicsMath.CondensedMatter.LuttingerLiquid
