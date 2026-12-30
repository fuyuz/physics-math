module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.MuonPairs
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.NeutralCurrent
public import PhysicsMath.ParticlePhysics.WeakBosons.Chirality

/-!
# The amplitude of `e⁺e⁻ → f f̄` for fixed chiralities

The exchange of a neutral vector boson between the current of the electrons and that of a pair of
fermions, all without mass: the amplitude is `∑_ij A_ij [v̄ γ^α P_i u] [ū γ_α P_j v]`, with the
chiralities `i, j ∈ {L, R}`. The currents of different chiralities do not interfere, and the sum of
the square over the spins is
`16 [(|A_LL|² + |A_RR|²)(a·d)(b·c) + (|A_LR|² + |A_RL|²)(a·c)(b·d)]`
for the momenta `a`, `b` of the electron and the positron and `c`, `d` of the pair.

## Physical assumptions
The free Dirac equation for the four fermions. The amplitude `resonanceAmplitude` is an input.

## Main definitions
- `chiralProjector γ i`, `resonanceAmplitude γ A`

## Main results
- `resonanceAmplitude_const`: equal coefficients give the amplitude of one vector boson
- `sum_normSq_resonanceAmplitude`: **the sum over the spins**

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §5.2
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons

open Matrix Complex PhysicsMath.SpaceTime.Minkowski PhysicsMath.ParticlePhysics.DiracEquation
  PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The vertex of a chirality without the factor `½`: `1 - γ⁵` for `L = 0`, `1 + γ⁵` for
`R = 1`. -/
noncomputable def chiralMatrix (γ : Fin 4 → Matrix n n ℂ) (i : Fin 2) : Matrix n n ℂ :=
  ![1 - gamma5 γ, 1 + gamma5 γ] i

/-- The projectors `P_L = (1 - γ⁵)/2`, `P_R = (1 + γ⁵)/2`. -/
noncomputable def chiralProjector (γ : Fin 4 → Matrix n n ℂ) (i : Fin 2) : Matrix n n ℂ :=
  (2 : ℂ)⁻¹ • chiralMatrix γ i

/-- The product of the currents `[v̄_b γ^α V u_a] [ū_c γ_α W v_d]`. -/
noncomputable def currentProduct (γ : Fin 4 → Matrix n n ℂ) (V W : Matrix n n ℂ)
    (vb ua uc vd : n → ℂ) : ℂ :=
  ∑ α, (metricSign α : ℂ) * diracBar γ vb (γ α * V) ua * diracBar γ uc (γ α * W) vd

/-- **The amplitude** `∑_ij A_ij [v̄_b γ^α P_i u_a] [ū_c γ_α P_j v_d]`. -/
noncomputable def resonanceAmplitude (γ : Fin 4 → Matrix n n ℂ) (A : Fin 2 → Fin 2 → ℂ)
    (vb ua uc vd : n → ℂ) : ℂ :=
  ∑ i, ∑ j, A i j * currentProduct γ (chiralProjector γ i) (chiralProjector γ j) vb ua uc vd

omit [DecidableEq n] in
theorem currentProduct_smul (c d : ℂ) (V W : Matrix n n ℂ) (vb ua uc vd : n → ℂ) :
    currentProduct γ (c • V) (d • W) vb ua uc vd
      = c * d * currentProduct γ V W vb ua uc vd := by
  have h : ∀ (c : ℂ) (V : Matrix n n ℂ) (α : Fin 4) (u v : n → ℂ),
      diracBar γ u (γ α * (c • V)) v = c * diracBar γ u (γ α * V) v := by
    intro c V α u v
    simp only [diracBar, Matrix.mul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [currentProduct, h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

/-- With equal coefficients the two chiralities add up to the amplitude of the exchange of one
vector boson, `photonAmplitude`. -/
theorem resonanceAmplitude_const (g : ℝ) (vb ua uc vd : n → ℂ) :
    resonanceAmplitude γ (fun _ _ => (g : ℂ)) vb ua uc vd = photonAmplitude γ g vb ua uc vd := by
  have h1 : chiralProjector γ 0 + chiralProjector γ 1 = 1 := by
    simp only [chiralProjector, chiralMatrix, cons_val_zero, cons_val_one, cons_val_fin_one]
    module
  have hadd : ∀ (α : Fin 4) (u v : n → ℂ), diracBar γ u (γ α * chiralProjector γ 0) v
      + diracBar γ u (γ α * chiralProjector γ 1) v = diracBar γ u (γ α) v := by
    intro α u v
    rw [diracBar, diracBar, ← dotProduct_add, ← add_mulVec, ← Matrix.mul_add, ← Matrix.mul_add,
      h1, Matrix.mul_one, diracBar]
  simp only [resonanceAmplitude, photonAmplitude, ← Finset.mul_sum, Fin.sum_univ_two,
    currentProduct]
  congr 1
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← hadd α vb ua, ← hadd α uc vd]
  ring

private theorem diracAdjoint_gamma_chiralMatrix (h : IsGammaFamily γ) (i : Fin 2) (β : Fin 4) :
    diracAdjoint γ (γ β * chiralMatrix γ i) = γ β * chiralMatrix γ i := by
  fin_cases i
  · exact diracAdjoint_gamma_chiral h β
  · exact diracAdjoint_gamma_antichiral h β

/-- The currents of different chirality do not interfere. -/
private theorem sum_current_mul_conj_eq_zero (h : IsGammaFamily γ) {i k : Fin 2} (hik : i ≠ k)
    {u v : Fin 2 → n → ℂ} {a b : FourVector} (hu : spinSum γ u = slash γ a)
    (hv : spinSum γ v = slash γ b) (α β : Fin 4) :
    ∑ s, ∑ t, diracBar γ (u s) (γ α * chiralMatrix γ i) (v t)
      * conj (diracBar γ (u s) (γ β * chiralMatrix γ k) (v t)) = 0 := by
  have hg : ∀ μ : Fin 4, γ μ = (metricSign μ : ℂ) • slash γ (unitFour μ) := fun μ =>
    gamma_eq_smul_slash μ
  rw [sum_diracBar_mul_star h, diracAdjoint_gamma_chiralMatrix h, hu, hv, hg α, hg β]
  simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul]
  have hz : ∀ x y : FourVector, (slash γ x * chiralMatrix γ i * slash γ b
      * (slash γ y * chiralMatrix γ k) * slash γ a).trace = 0 := by
    intro x y
    fin_cases i <;> fin_cases k <;> simp only [chiralMatrix, Fin.zero_eta, Fin.mk_one,
      cons_val_zero, cons_val_one, cons_val_fin_one]
    · exact absurd rfl hik
    · exact trace_chiral_antichiral h.toIsClifford _ _ _ _
    · exact trace_antichiral_chiral h.toIsClifford _ _ _ _
    · exact absurd rfl hik
  rw [hz, smul_zero, smul_zero]

/-- A sum over two pairs of a product of two contractions factorizes. -/
private theorem sum_contraction_mul {κ X Y : Type*} [Fintype κ] [Fintype X] [Fintype Y]
    (s : κ → ℂ) (f f' : κ → X → ℂ) (g g' : κ → Y → ℂ) :
    ∑ x, ∑ y, (∑ α, s α * f α x * g α y) * (∑ β, s β * f' β x * g' β y)
      = ∑ α, ∑ β, s α * s β * (∑ x, f α x * f' β x) * (∑ y, g α y * g' β y) := by
  have h : ∀ x y, (∑ α, s α * f α x * g α y) * (∑ β, s β * f' β x * g' β y)
      = ∑ α, ∑ β, s α * s β * (f α x * f' β x) * (g α y * g' β y) := fun x y => by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have hfac : ∀ α β, s α * s β * (∑ x, f α x * f' β x) * (∑ y, g α y * g' β y)
      = ∑ x, ∑ y, s α * s β * (f α x * f' β x) * (g α y * g' β y) := fun α β => by
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by ring
  simp only [h, hfac, ← Fintype.sum_prod_type']
  exact Finset.sum_bij' (fun z _ => (z.2.2.1, z.2.2.2, z.1, z.2.1))
    (fun z _ => (z.2.2.1, z.2.2.2, z.1, z.2.1)) (by simp) (by simp) (by simp) (by simp) (by simp)

/-- The square of one product of currents of fixed chiralities, summed over the spins. -/
private theorem sum_normSq_currentProduct (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {ua vb uc vd : Fin 2 → n → ℂ} {a b c d : FourVector} (ha : spinSum γ ua = slash γ a)
    (hb : spinSum γ vb = slash γ b) (hc : spinSum γ uc = slash γ c)
    (hd : spinSum γ vd = slash γ d) (i j : Fin 2) :
    ∑ x, ∑ y, ∑ z, ∑ w, normSq (currentProduct γ (chiralMatrix γ i) (chiralMatrix γ j)
        (vb x) (ua y) (uc z) (vd w))
      = 256 * (minkowski (![a, b] i) (![d, c] j) * minkowski (![b, a] i) (![c, d] j)) := by
  apply ofReal_injective
  have hV : ∀ (i : Fin 2) (β : Fin 4),
      diracAdjoint γ (γ β * chiralMatrix γ i) = γ β * chiralMatrix γ i :=
    fun i β => diracAdjoint_gamma_chiralMatrix h i β
  simp only [currentProduct]
  rw [sum_normSq_current_mul_current_unitFour h _ _ _ _ (hV i) (hV j),
    show (256 : ℝ) * (minkowski (![a, b] i) (![d, c] j) * minkowski (![b, a] i) (![c, d] j))
      = 256 * (minkowski (![a, b] i) (![d, c] j) * minkowski (![b, a] i) (![c, d] j)) from rfl,
    ← contract_chiral (![a, b] i) (![b, a] i) (![c, d] j) (![d, c] j), ha, hb, hc, hd]
  have key : ∀ (i : Fin 2) (x y p k : FourVector),
      (slash γ x * chiralMatrix γ i * slash γ p * (slash γ y * chiralMatrix γ i)
          * slash γ k).trace
        = ((8 * (minkowski x (![p, k] i) * minkowski y (![k, p] i)
              - minkowski x y * minkowski (![p, k] i) (![k, p] i)
              + minkowski x (![k, p] i) * minkowski (![p, k] i) y) : ℝ) : ℂ)
          + 8 * I * (fourDet x (![p, k] i) y (![k, p] i) : ℂ) := by
    intro i x y p k
    have t := fun p k => trace_chiral_current h.toIsClifford hcard x y p k 0 0
    simp only [zero_smul, add_zero] at t
    fin_cases i <;> simp only [chiralMatrix, Fin.zero_eta, Fin.mk_one, cons_val_zero,
      cons_val_one, cons_val_fin_one]
    · exact t p k
    · exact (trace_antichiral h.toIsClifford hcard x y p k).trans
        (by simpa only [zero_smul, add_zero] using t k p)
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [key i, key j]

/-- **The sum over the spins**: the four combinations of chiralities do not interfere, and
`∑ |amplitude|² = 16 [(|A_LL|² + |A_RR|²)(a·d)(b·c) + (|A_LR|² + |A_RL|²)(a·c)(b·d)]`. -/
theorem sum_normSq_resonanceAmplitude (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (A : Fin 2 → Fin 2 → ℂ) {ua vb uc vd : Fin 2 → n → ℂ} {a b c d : FourVector}
    (ha : spinSum γ ua = slash γ a) (hb : spinSum γ vb = slash γ b)
    (hc : spinSum γ uc = slash γ c) (hd : spinSum γ vd = slash γ d) :
    ∑ x, ∑ y, ∑ z, ∑ w, normSq (resonanceAmplitude γ A (vb x) (ua y) (uc z) (vd w))
      = 16 * ((normSq (A 0 0) + normSq (A 1 1)) * (minkowski a d * minkowski b c)
        + (normSq (A 0 1) + normSq (A 1 0)) * (minkowski a c * minkowski b d)) := by
  set J : Fin 2 × Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ := fun ij x y z w =>
    currentProduct γ (chiralMatrix γ ij.1) (chiralMatrix γ ij.2) (vb x) (ua y) (uc z) (vd w)
    with hJ
  have hamp : ∀ x y z w, resonanceAmplitude γ A (vb x) (ua y) (uc z) (vd w)
      = ∑ ij : Fin 2 × Fin 2, (4 : ℂ)⁻¹ * A ij.1 ij.2 * J ij x y z w := by
    intro x y z w
    rw [resonanceAmplitude, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [chiralProjector, chiralProjector, currentProduct_smul]
    ring
  -- different chiralities do not interfere
  have horth : ∀ ij kl : Fin 2 × Fin 2, ij ≠ kl →
      ∑ x, ∑ y, ∑ z, ∑ w, J ij x y z w * conj (J kl x y z w) = 0 := by
    intro ij kl hne
    have hfac : ∑ x, ∑ y, ∑ z, ∑ w, J ij x y z w * conj (J kl x y z w)
        = ∑ α, ∑ β, ((metricSign α : ℂ) * metricSign β)
          * (∑ x : Fin 2 × Fin 2,
              diracBar γ (vb x.1) (γ α * chiralMatrix γ ij.1) (ua x.2)
                * conj (diracBar γ (vb x.1) (γ β * chiralMatrix γ kl.1) (ua x.2)))
          * (∑ y : Fin 2 × Fin 2,
              diracBar γ (uc y.1) (γ α * chiralMatrix γ ij.2) (vd y.2)
                * conj (diracBar γ (uc y.1) (γ β * chiralMatrix γ kl.2) (vd y.2))) := by
      rw [← sum_contraction_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ => ?_
      simp only [hJ, currentProduct, map_sum, map_mul, conj_ofReal]
    rw [hfac]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
    by_cases h1 : ij.1 = kl.1
    · have h2 : ij.2 ≠ kl.2 := fun h2 => hne (Prod.ext h1 h2)
      rw [sum_current_mul_conj_eq_zero h h2 hc hd, mul_zero]
    · rw [sum_current_mul_conj_eq_zero h h1 hb ha, mul_zero, zero_mul]
  have swap : ∀ f : Fin 2 × Fin 2 → Fin 2 × Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ,
      ∑ x, ∑ y, ∑ z, ∑ w, ∑ ij, ∑ kl, f ij kl x y z w
        = ∑ ij, ∑ kl, ∑ x, ∑ y, ∑ z, ∑ w, f ij kl x y z w := fun f => by
    simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  have hdiag : ∑ x, ∑ y, ∑ z, ∑ w, normSq (resonanceAmplitude γ A (vb x) (ua y) (uc z) (vd w))
      = ∑ ij : Fin 2 × Fin 2, normSq (A ij.1 ij.2) / 16
        * ∑ x, ∑ y, ∑ z, ∑ w, normSq (J ij x y z w) := by
    apply ofReal_injective
    have hsq : ∀ x y z w, ((normSq (resonanceAmplitude γ A (vb x) (ua y) (uc z) (vd w)) : ℝ) : ℂ)
        = ∑ ij : Fin 2 × Fin 2, ∑ kl : Fin 2 × Fin 2,
          ((4 : ℂ)⁻¹ * A ij.1 ij.2 * conj ((4 : ℂ)⁻¹ * A kl.1 kl.2))
            * (J ij x y z w * conj (J kl x y z w)) := by
      intro x y z w
      rw [← mul_conj, hamp, map_sum, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun ij _ => Finset.sum_congr rfl fun kl _ => by
        rw [map_mul]
        ring
    simp only [ofReal_sum, hsq]
    rw [swap]
    refine Finset.sum_congr rfl fun ij _ => ?_
    rw [Finset.sum_eq_single ij (fun kl _ hne => by
      simp only [← Finset.mul_sum, horth ij kl hne.symm, mul_zero]) (by simp)]
    simp only [← Finset.mul_sum, mul_conj, ← ofReal_sum, ← ofReal_mul]
    congr 2
    rw [normSq_mul, normSq_inv, normSq_ofNat]
    ring
  have hS := sum_normSq_currentProduct h hcard ha hb hc hd
  rw [hdiag, Fintype.sum_prod_type]
  simp only [hJ, hS]
  simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one, cons_val_fin_one]
  rw [minkowski_comm b d, minkowski_comm a c]
  ring

end PhysicsMath.ParticlePhysics.WeakBosons
