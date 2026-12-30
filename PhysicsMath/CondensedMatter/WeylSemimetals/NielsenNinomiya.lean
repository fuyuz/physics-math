module

public import PhysicsMath.CondensedMatter.WeylSemimetals.Node
public import PhysicsMath.Mathematics.PiolaIdentity

/-!
# No lattice has a single Weyl fermion

In a crystal the momentum lives on a torus: the Bloch Hamiltonian is periodic. Nielsen and
Ninomiya: the chiralities of the Weyl points in the Brillouin zone add up to zero. So Weyl fermions
come in pairs of opposite chirality, and a single one cannot be put on a lattice. In one dimension
the statement is that as many electrons move to the right as to the left.

The proof does not use the degree of a map. For a bump function `ρ` near `0` with `∫ ρ = 1` the
integral `∫_zone ρ(d) det d'` is the sum of the chiralities, and it does not change when a constant
is added to `d`, by the identity of Piola; after adding a large constant it vanishes
(`Mathematics/PeriodicZeroSigns.lean`, `Mathematics/PiolaIdentity.lean`).

## Physical assumptions
Non-interacting electrons in a given periodic Bloch Hamiltonian with two orbitals per cell,
`H(k) = d₀(k) + d(k)·σ`. The function `d` is an input. The periods `Gᵢ` are along the coordinate
axes of momentum space, as for an orthorhombic lattice, and as for every lattice after a linear
change of the momentum coordinates.

## Main results
- `sum_sign_deriv_eq_zero`: **one dimension**, `∑ sign E' = 0` over the zeros of `E` in a period
- `sum_chirality_eq_zero`: **the chiralities of the Weyl points add up to zero**
- `even_card_nodes`, `card_nodes_ne_one`: their number is even, and never one

## Not covered
The theorem of Nielsen and Ninomiya for general lattice actions, bands with more than two levels,
nodes of higher charge.

## References
- H. B. Nielsen, M. Ninomiya, *Absence of neutrinos on a lattice*, Nucl. Phys. B **185**, 20
  (1981) and **193**, 173 (1981)
- H. B. Nielsen, M. Ninomiya, *A no-go theorem for regularizing chiral fermions*, Phys. Lett. B
  **105**, 219 (1981)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open Set Function
open PhysicsMath.Mathematics

/-! ### One dimension -/

/-- **As many right movers as left movers**: a periodic `C¹` function all of whose zeros are
simple has finitely many zeros in a period, and the signs of its derivative at them add up to
zero. -/
theorem sum_sign_deriv_eq_zero {E : ℝ → ℝ} {T : ℝ} (hT : 0 < T) (hE : ContDiff ℝ 1 E)
    (hp : Periodic E T) (h : ∀ k, E k = 0 → deriv E k ≠ 0) :
    ∃ Z : Finset ℝ, (∀ z, z ∈ Z ↔ z ∈ Ico 0 T ∧ E z = 0) ∧
      ∑ z ∈ Z, ((SignType.sign (deriv E z) : SignType) : ℝ) = 0 := by
  set f : (Fin 1 → ℝ) → Fin 1 → ℝ := fun k _ => E (k 0) with hf
  have hfc : ContDiff ℝ 1 f :=
    contDiff_pi.2 fun _ => hE.comp (contDiff_pi.1 contDiff_id (0 : Fin 1))
  have hdet : ∀ k : Fin 1 → ℝ, (fderiv ℝ f k).det = deriv E (k 0) := by
    intro k
    rw [det_fderiv_eq_det_partialDeriv (hfc.differentiable one_ne_zero k), Matrix.det_fin_one,
      Matrix.of_apply]
    have h : HasFDerivAt (fun x : Fin 1 → ℝ => E (x 0))
        ((fderiv ℝ E (k 0)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0)) k :=
      (hE.differentiable one_ne_zero (k 0)).hasFDerivAt.comp k
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt
    change fderiv ℝ (fun x : Fin 1 → ℝ => E (x 0)) k (Pi.single 0 1) = _
    rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Pi.single_eq_same, fderiv_apply_one_eq_deriv]
  have hconst : ∀ k : Fin 1 → ℝ, (fun _ => k 0) = k := fun k =>
    funext fun i => by rw [Subsingleton.elim i 0]
  have hzero : ∀ k : Fin 1 → ℝ, f k = 0 ↔ E (k 0) = 0 := fun k =>
    ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  have hfin : (periodBox (fun _ : Fin 1 => T) ∩ f ⁻¹' {0}).Finite :=
    finite_zeros_of_det_ne_zero hfc (fun k hk => by
      rw [hdet]
      exact h _ ((hzero k).1 hk)) (isBounded_periodBox _)
  set Z' := hfin.toFinset with hZ'
  have hmem : ∀ k, k ∈ Z' ↔ k ∈ periodBox (fun _ : Fin 1 => T) ∧ f k = 0 := fun k => by
    rw [hZ', Finite.mem_toFinset]
    rfl
  have key := sum_sign_det_eq_zero_one (G := fun _ => T) (fun _ => hT) hfc
    (fun i k => by
      have e : (k + Pi.single i T : Fin 1 → ℝ) 0 = k 0 + T := by
        rw [Subsingleton.elim i 0, Pi.add_apply, Pi.single_eq_same]
      funext j
      simp only [hf, e, hp (k 0)])
    (fun k hk => by
      rw [hdet]
      exact h _ ((hzero k).1 hk)) Z' hmem
  have hinj : InjOn (fun k : Fin 1 → ℝ => k 0) Z' := fun a _ b _ hab => by
    rw [← hconst a, ← hconst b]
    exact funext fun _ => hab
  refine ⟨Z'.image fun k => k 0, fun z => ?_, ?_⟩
  · rw [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨h1, h2⟩ := (hmem k).1 hk
      exact ⟨h1 0 (mem_univ _), (hzero k).1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun _ => z, (hmem fun _ => z).2 ⟨fun _ _ => h1, (hzero fun _ => z).2 h2⟩, rfl⟩
  · rw [Finset.sum_image hinj]
    simpa only [hdet] using key

/-! ### Three dimensions -/

variable {G : Fin 3 → ℝ} {d : (Fin 3 → ℝ) → Fin 3 → ℝ}

/-- If all band touchings are Weyl points, there are finitely many in a period box. -/
theorem exists_finset_nodes (hd : ContDiff ℝ 1 d) (h : ∀ k, d k = 0 → IsWeylPoint d k)
    (G : Fin 3 → ℝ) : ∃ Z : Finset (Fin 3 → ℝ), ∀ z, z ∈ Z ↔ z ∈ periodBox G ∧ d z = 0 := by
  have hfin := finite_zeros_of_det_ne_zero hd (fun k hk => (h k hk).det_ne_zero)
    (isBounded_periodBox G)
  exact ⟨hfin.toFinset, fun z => by
    rw [Finite.mem_toFinset]
    rfl⟩

/-- **The theorem of Nielsen and Ninomiya**: if the periodic function `d` has only Weyl points as
zeros, the chiralities of the Weyl points in the Brillouin zone add up to zero. -/
theorem sum_chirality_eq_zero (hG : ∀ i, 0 < G i) (hd : ContDiff ℝ 2 d) (hp : IsBoxPeriodic G d)
    (h : ∀ k, d k = 0 → IsWeylPoint d k) {Z : Finset (Fin 3 → ℝ)}
    (hZ : ∀ z, z ∈ Z ↔ z ∈ periodBox G ∧ d z = 0) : ∑ z ∈ Z, chirality d z = 0 :=
  sum_sign_det_eq_zero_three hG hd hp (fun k hk => (h k hk).det_ne_zero) Z hZ

/-- There are as many Weyl points of chirality `1` as of chirality `-1`. -/
theorem card_nodes_eq_two_mul (hG : ∀ i, 0 < G i) (hd : ContDiff ℝ 2 d) (hp : IsBoxPeriodic G d)
    (h : ∀ k, d k = 0 → IsWeylPoint d k) {Z : Finset (Fin 3 → ℝ)}
    (hZ : ∀ z, z ∈ Z ↔ z ∈ periodBox G ∧ d z = 0) :
    Z.card = 2 * (Z.filter fun z => chirality d z = 1).card := by
  have hsum := sum_chirality_eq_zero hG hd hp h hZ
  have e : ∑ z ∈ Z, chirality d z
      = ∑ z ∈ Z, (2 * (if chirality d z = 1 then (1 : ℝ) else 0) - 1) := by
    refine Finset.sum_congr rfl fun z hz => ?_
    rcases (h z ((hZ z).1 hz).2).chirality_eq with h1 | h1 <;> rw [h1] <;> norm_num
  rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    nsmul_eq_mul, mul_one, sub_eq_zero] at hsum
  exact_mod_cast hsum.symm

/-- **The number of Weyl points in the Brillouin zone is even.** -/
theorem even_card_nodes (hG : ∀ i, 0 < G i) (hd : ContDiff ℝ 2 d) (hp : IsBoxPeriodic G d)
    (h : ∀ k, d k = 0 → IsWeylPoint d k) {Z : Finset (Fin 3 → ℝ)}
    (hZ : ∀ z, z ∈ Z ↔ z ∈ periodBox G ∧ d z = 0) : Even Z.card := by
  rw [card_nodes_eq_two_mul hG hd hp h hZ]
  exact even_two_mul _

/-- **No crystal has a single Weyl point.** -/
theorem card_nodes_ne_one (hG : ∀ i, 0 < G i) (hd : ContDiff ℝ 2 d) (hp : IsBoxPeriodic G d)
    (h : ∀ k, d k = 0 → IsWeylPoint d k) {Z : Finset (Fin 3 → ℝ)}
    (hZ : ∀ z, z ∈ Z ↔ z ∈ periodBox G ∧ d z = 0) : Z.card ≠ 1 := fun h1 => by
  have := even_card_nodes hG hd hp h hZ
  rw [h1] at this
  exact Nat.not_even_one this

end PhysicsMath.CondensedMatter.WeylSemimetals
