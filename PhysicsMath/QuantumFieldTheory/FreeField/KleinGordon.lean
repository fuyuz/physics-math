module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import PhysicsMath.Mathematics.ConeEnergy
public import PhysicsMath.QuantumFieldTheory.FreeField.OneParticle

/-!
# The Klein–Gordon equation

`∂ₜ²u = Δu - m²u` in `d` space dimensions (`c = 1`) and the finite speed of propagation of its
solutions.

The finite speed of propagation follows from the conservation of the energy density
`e = ½ (u_t² + |∇u|² + m² u²)` with the flux `-u_t ∇u`, by `eq_zero_of_cone_of_conservation`. It
holds for every mass, and no condition on the solution at infinity is needed.

## Physical assumptions
- None beyond the equation itself, which is the equation of motion of the free field.

## Main definitions
- `SolvesKleinGordon m u`: `u` is a `C²` solution

## Main results
- `SolvesKleinGordon.eq_zero_of_cone`: **finite speed of propagation**

## References
- W. Gordon, *Der Comptoneffekt nach der Schrödingerschen Theorie*, Z. Phys. **40**, 117 (1926)
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter Metric FourierTransform SchwartzMap PhysicsMath.Mathematics
open scoped InnerProductSpace ComplexConjugate Real ContDiff Topology Laplacian

namespace PhysicsMath.QuantumFieldTheory.FreeField

variable {d : ℕ} {m : ℝ}

/-- `u` is a twice continuously differentiable solution of the Klein–Gordon equation
`∂ₜ²u = Δu - m²u`. -/
structure SolvesKleinGordon (m : ℝ) (u : ℝ → Space d → ℝ) : Prop where
  /-- `u` is `C²` in time and space together. -/
  contDiff : ContDiff ℝ 2 fun p : ℝ × Space d => u p.1 p.2
  /-- The Klein–Gordon equation. -/
  equation : ∀ t x, deriv (deriv fun s => u s x) t = Δ (u t) x - m ^ 2 * u t x

/-! ### Directional derivatives in spacetime -/

/-- The derivative of a function on spacetime in the direction `v`. -/
def dirDeriv (v : ℝ × Space d) (f : ℝ × Space d → ℝ) (p : ℝ × Space d) : ℝ := fderiv ℝ f p v

/-- The `i`-th coordinate direction of space. -/
def spaceDir (i : Fin d) : ℝ × Space d := (0, EuclideanSpace.basisFun (Fin d) ℝ i)

theorem contDiff_dirDeriv {f : ℝ × Space d → ℝ} {n : ℕ∞ω} (hf : ContDiff ℝ (n + 1) f)
    (v : ℝ × Space d) : ContDiff ℝ n (dirDeriv v f) :=
  (hf.fderiv_right le_rfl).clm_apply contDiff_const

theorem hasDerivAt_time {f : ℝ × Space d → ℝ} (hf : Differentiable ℝ f) (t : ℝ) (x : Space d) :
    HasDerivAt (fun s => f (s, x)) (dirDeriv (1, 0) f (t, x)) t :=
  (hf (t, x)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem fderiv_space {f : ℝ × Space d → ℝ} (hf : Differentiable ℝ f) (t : ℝ) (x v : Space d) :
    fderiv ℝ (fun y => f (t, y)) x v = dirDeriv (0, v) f (t, x) := by
  have h : HasFDerivAt (fun y => f (t, y))
      (fderiv ℝ f (t, x) ∘L ContinuousLinearMap.inr ℝ ℝ (Space d)) x :=
    (hf (t, x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  rw [h.fderiv]
  rfl

theorem deriv_deriv_time {f : ℝ × Space d → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) (x : Space d) :
    deriv (deriv fun s => f (s, x)) t = dirDeriv (1, 0) (dirDeriv (1, 0) f) (t, x) := by
  have h : (deriv fun s => f (s, x)) = fun s => dirDeriv (1, 0) f (s, x) :=
    funext fun s => (hasDerivAt_time (hf.differentiable two_ne_zero) s x).deriv
  rw [h]
  exact (hasDerivAt_time ((contDiff_dirDeriv (n := 1) hf _).differentiable one_ne_zero)
    t x).deriv

theorem laplacian_space {f : ℝ × Space d → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) (x : Space d) :
    Δ (fun y => f (t, y)) x = ∑ i, dirDeriv (spaceDir i) (dirDeriv (spaceDir i) f) (t, x) := by
  have hg : ContDiff ℝ 2 fun y => f (t, y) := hf.comp (contDiff_prodMk_right t)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  set v := EuclideanSpace.basisFun (Fin d) ℝ i with hv
  have h1 : fderiv ℝ (fun y => fderiv ℝ (fun z => f (t, z)) y v) x v
      = fderiv ℝ (fderiv ℝ fun z => f (t, z)) x v v := by
    rw [fderiv_clm_apply (((hg.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero) x)
      (differentiableAt_const v)]
    simp
  have h2 : (fun y => fderiv ℝ (fun z => f (t, z)) y v)
      = fun y => dirDeriv (0, v) f (t, y) :=
    funext fun y => fderiv_space (hf.differentiable two_ne_zero) t y v
  rw [iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← h1, h2, fderiv_space ((contDiff_dirDeriv (n := 1) hf _).differentiable one_ne_zero)]
  rfl

/-- Directional derivatives of a `C²` function commute. -/
theorem dirDeriv_comm {f : ℝ × Space d → ℝ} (hf : ContDiff ℝ 2 f) (v w p : ℝ × Space d) :
    dirDeriv w (dirDeriv v f) p = dirDeriv v (dirDeriv w f) p := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero _
  have h : ∀ v w : ℝ × Space d, dirDeriv w (dirDeriv v f) p = fderiv ℝ (fderiv ℝ f) p w v := by
    intro v w
    unfold dirDeriv
    rw [fderiv_clm_apply hdf (differentiableAt_const v)]
    simp
  rw [h, h]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-- The Klein–Gordon equation in terms of the directional derivatives. -/
theorem solvesKleinGordon_iff {u : ℝ → Space d → ℝ}
    (hu : ContDiff ℝ 2 fun p : ℝ × Space d => u p.1 p.2) :
    SolvesKleinGordon m u ↔ ∀ t x,
      dirDeriv (1, 0) (dirDeriv (1, 0) fun p => u p.1 p.2) (t, x)
        = (∑ i, dirDeriv (spaceDir i) (dirDeriv (spaceDir i) fun p => u p.1 p.2) (t, x))
          - m ^ 2 * u t x := by
  have h1 := deriv_deriv_time hu
  have h2 := laplacian_space hu
  constructor
  · intro h t x
    rw [← h1, ← h2]
    exact h.equation t x
  · intro h
    exact ⟨hu, fun t x => (h1 t x).trans ((h t x).trans (by rw [← h2]))⟩

/-- Time reversal of a solution is a solution. -/
theorem SolvesKleinGordon.neg_time {u : ℝ → Space d → ℝ} (h : SolvesKleinGordon m u) :
    SolvesKleinGordon m fun t x => u (-t) x := by
  refine ⟨h.contDiff.comp ((contDiff_fst.neg).prodMk contDiff_snd), fun t x => ?_⟩
  have e : (deriv fun s => u (-s) x) = fun s => -deriv (fun r => u r x) (-s) :=
    funext fun s => deriv_comp_neg (fun r => u r x) s
  rw [e, deriv.fun_neg, deriv_comp_neg (deriv fun r => u r x), neg_neg]
  exact h.equation (-t) x

/-! ### Finite speed of propagation -/

/-- **Finite speed of propagation**, forward in time. -/
theorem SolvesKleinGordon.eq_zero_of_cone_of_nonneg {u : ℝ → Space d → ℝ}
    (h : SolvesKleinGordon m u) {x₀ x : Space d} {R t : ℝ} (ht : 0 ≤ t)
    (h0 : ∀ y, ‖y - x₀‖ < R → u 0 y = 0 ∧ deriv (fun s => u s y) 0 = 0)
    (hx : t + ‖x - x₀‖ < R) : u t x = 0 := by
  set U : ℝ × Space d → ℝ := fun p => u p.1 p.2 with hU
  have hUc : ContDiff ℝ 2 U := h.contDiff
  have heq := (solvesKleinGordon_iff (m := m) h.contDiff).1 h
  set Ut := dirDeriv (1, 0) U with hUt
  set Ui : Fin d → ℝ × Space d → ℝ := fun i => dirDeriv (spaceDir i) U with hUi
  have hUtc : ContDiff ℝ 1 Ut := contDiff_dirDeriv (n := 1) hUc _
  have hUic : ∀ i, ContDiff ℝ 1 (Ui i) := fun i => contDiff_dirDeriv (n := 1) hUc _
  -- the energy density and the energy flux
  set e : ℝ × Space d → ℝ :=
    fun p => (Ut p ^ 2 + (∑ i, Ui i p ^ 2) + m ^ 2 * U p ^ 2) / 2 with he
  set S : Fin d → ℝ × Space d → ℝ := fun i p => -(Ut p * Ui i p) with hS
  have hec : ContDiff ℝ 1 e :=
    (((hUtc.pow 2).add (ContDiff.sum fun i _ => (hUic i).pow 2)).add
      (contDiff_const.mul ((hUc.of_le one_le_two).pow 2))).div_const 2
  have hSc : ∀ i, ContDiff ℝ 1 (S i) := fun i => (hUtc.mul (hUic i)).neg
  -- the flux is not larger than the density
  have hflux : ∀ p (n : Fin d → ℝ), ∑ i, n i ^ 2 ≤ 1 → 0 ≤ e p + ∑ i, n i * S i p := by
    intro p n hn
    have h3 : ∑ i, n i * (Ut p * Ui i p) ≤ ∑ i, (Ui i p ^ 2 + n i ^ 2 * Ut p ^ 2) / 2 :=
      Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (Ui i p - n i * Ut p)]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_mul] at h3
    have h4 := mul_le_mul_of_nonneg_right hn (sq_nonneg (Ut p))
    have h5 := mul_nonneg (sq_nonneg m) (sq_nonneg (U p))
    simp only [he, hS, mul_neg, Finset.sum_neg_distrib]
    linarith
  -- the equation of motion is the local conservation of energy
  have hcons : ∀ p, fderiv ℝ e p (1, 0)
      + ∑ i, fderiv ℝ (S i) p (0, EuclideanSpace.basisFun (Fin d) ℝ i) = 0 := by
    intro p
    have hu := (hUc.differentiable two_ne_zero p).hasFDerivAt
    have ht' := (hUtc.differentiable one_ne_zero p).hasFDerivAt
    have hi := fun i => ((hUic i).differentiable one_ne_zero p).hasFDerivAt
    have h1 : fderiv ℝ e p (1, 0) = Ut p * dirDeriv (1, 0) Ut p
        + (∑ i, Ui i p * dirDeriv (spaceDir i) Ut p) + m ^ 2 * (U p * Ut p) := by
      have hd : HasFDerivAt e _ p := (((ht'.pow 2).add
        (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (hi i).pow 2)).add
        ((hu.pow 2).const_mul (m ^ 2))).mul_const (2⁻¹ : ℝ)
      have hc : ∀ i, fderiv ℝ (Ui i) p (1, 0) = dirDeriv (spaceDir i) Ut p := fun i =>
        dirDeriv_comm hUc (spaceDir i) (1, 0) p
      have hsum : ∑ i, 2 * Ui i p * dirDeriv (spaceDir i) Ut p
          = 2 * ∑ i, Ui i p * dirDeriv (spaceDir i) Ut p := by
        simp only [Finset.mul_sum, mul_assoc]
      have h0' : fderiv ℝ U p (1, 0) = Ut p := by rw [hUt, dirDeriv]
      have h1' : fderiv ℝ Ut p (1, 0) = dirDeriv (1, 0) Ut p := by rw [dirDeriv]
      rw [hd.fderiv]
      simp only [_root_.smul_apply, _root_.add_apply, _root_.sum_apply, smul_eq_mul,
        nsmul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, hc, h0', h1', hsum]
      ring
    have h2 : ∀ i, fderiv ℝ (S i) p (0, EuclideanSpace.basisFun (Fin d) ℝ i)
        = -(Ut p * dirDeriv (spaceDir i) (Ui i) p + Ui i p * dirDeriv (spaceDir i) Ut p) := by
      intro i
      have hd : HasFDerivAt (S i) _ p := (ht'.mul (hi i)).neg
      rw [hd.fderiv]
      simp only [_root_.neg_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul, dirDeriv,
        spaceDir]
    have h3 : dirDeriv (1, 0) Ut p
        = (∑ i, dirDeriv (spaceDir i) (Ui i) p) - m ^ 2 * U p := heq p.1 p.2
    simp only [h1, h2, h3, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  -- the energy vanishes at the start
  have hstart : ∀ y, ‖y - x₀‖ < R → e (0, y) = 0 := by
    intro y hy
    have hU0 : U (0, y) = 0 := (h0 y hy).1
    have hUt0 : Ut (0, y) = 0 :=
      (hasDerivAt_time (hUc.differentiable two_ne_zero) 0 y).deriv.symm.trans (h0 y hy).2
    have hUi0 : ∀ i, Ui i (0, y) = 0 := by
      intro i
      have h1 : (fun z => U (0, z)) =ᶠ[𝓝 y] fun _ => 0 := by
        have ho : IsOpen {z : Space d | ‖z - x₀‖ < R} :=
          isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
        filter_upwards [ho.mem_nhds hy] with z hz using (h0 z hz).1
      have h2 := fderiv_space (hUc.differentiable two_ne_zero) 0 y
        (EuclideanSpace.basisFun (Fin d) ℝ i)
      rw [h1.fderiv_eq] at h2
      simpa [hUi, spaceDir] using h2.symm
    simp [he, hU0, hUt0, hUi0]
  -- hence `∂ₜu` vanishes in the cone
  have hzero : ∀ s ∈ Icc (0 : ℝ) t, Ut (s, x) = 0 := by
    intro s hs
    have h1 : e (s, x) = 0 :=
      eq_zero_of_cone_of_conservation (EuclideanSpace.basisFun (Fin d) ℝ) hec hSc hflux
        (fun q y _ _ => hcons (q, y)) hstart hs.1 (by linarith [hs.2])
    have h2 : 0 ≤ ∑ i, Ui i (s, x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h3 := mul_nonneg (sq_nonneg m) (sq_nonneg (U (s, x)))
    simp only [he] at h1
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have hd : ∀ s, HasDerivAt (fun q => U (q, x)) (Ut (s, x)) s := fun s =>
    hasDerivAt_time (hUc.differentiable two_ne_zero) s x
  have hconst := constant_of_has_deriv_right_zero (f := fun q => U (q, x)) (a := 0) (b := t)
    (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s hs => hzero s (Ico_subset_Icc_self hs) ▸ (hd s).hasDerivWithinAt)
    t (right_mem_Icc.2 ht)
  exact hconst.trans (h0 x (by linarith)).1

/-- **Finite speed of propagation** for the Klein–Gordon equation: if `u` and `∂ₜu` vanish at
`t = 0` in the ball of radius `R` around `x₀`, then `u(t, x) = 0` for `|t| + |x - x₀| < R`. -/
theorem SolvesKleinGordon.eq_zero_of_cone {u : ℝ → Space d → ℝ} (h : SolvesKleinGordon m u)
    {x₀ x : Space d} {R t : ℝ}
    (h0 : ∀ y, ‖y - x₀‖ < R → u 0 y = 0 ∧ deriv (fun s => u s y) 0 = 0)
    (hx : |t| + ‖x - x₀‖ < R) : u t x = 0 := by
  rcases le_total 0 t with ht | ht
  · exact h.eq_zero_of_cone_of_nonneg ht h0 (by rwa [abs_of_nonneg ht] at hx)
  · have h' := h.neg_time.eq_zero_of_cone_of_nonneg (neg_nonneg.2 ht) (x₀ := x₀) (x := x)
      (R := R) (fun y hy => ?_) (by rwa [abs_of_nonpos ht] at hx)
    · simpa using h'
    · refine ⟨by simpa using (h0 y hy).1, ?_⟩
      rw [deriv_comp_neg (fun r => u r y), neg_zero, (h0 y hy).2, neg_zero]

end PhysicsMath.QuantumFieldTheory.FreeField
