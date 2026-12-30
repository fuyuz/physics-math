module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpHolder
public import PhysicsMath.CondensedMatter.TwistedBilayer.FirstShell
public import PhysicsMath.Mathematics.LpReindex

/-!
# The model of Bistritzer and MacDonald on the lattice of momenta

The momentum `k` of the first layer couples to the momenta `k - G` of the first and
`k - G - q_1` of the second layer, `G` in the lattice spanned by `b₂ = q₂ - q₁` and
`b₃ = q₃ - q₁`. These momenta form a honeycomb lattice with bonds `q_j`. The Hamiltonian acts on
square summable spinors on it,

`(Hψ)(s) = σ·p_s ψ(s) + α ∑_j T_j ψ(s ∓ q_j)`,

a diagonal part, not bounded, and a bounded coupling. A state of energy `E` is a square summable
solution of `Hψ = Eψ`; its kinetic energy is then automatically finite.

**No flat band at small coupling**: at `k = (√3/2, -1/2)`, the centre of a hexagon, every momentum
of the lattice has `|p| ≥ 1`, and the coupling has norm at most `3 |α| (1 + |r|)`. So there is no
state with `|E| < 1 - 3 |α| (1 + |r|)`. In particular, for the chiral model `r = 0` and `|α| < 1/3`
the energy zero is not the energy of a state at every `k`. A flat band of the chiral model at zero
energy first occurs at `α ≈ 0.586` (Tarnopolsky and others); that is **not** proved here.

## Physical assumptions
Non-interacting electrons in one valley; the given tunnelling Hamiltonian with its three momentum
transfers; the small rotation of the Pauli matrices of the two layers is neglected. The
Hamiltonian is an input; units as in `Basic.lean`.

## Main definitions
- `siteMomentum k s`, `neighbor s j`
- `bmCoupling r`: the bounded coupling
- `IsBMState r α k E ψ`

## Main results
- `norm_bmCoupling_le`: `‖V ψ‖ ≤ 3 (1 + |r|) ‖ψ‖`
- `IsBMState.summable_kinetic`: the kinetic energy is finite
- `not_isBMState_centre`: **no state with `|E| < 1 - 3|α|(1 + |r|)` at the centre of the hexagon**
- `not_flat_of_small_coupling`
- `exists_isBMState_zero_coupling`: the definition is not empty
- `firstShell_eq_truncation`: the `8 × 8` matrix is this operator restricted to four sites

## Not covered
The spectrum of the model, the values of the magic angles, interactions, relaxation of the
lattice.

## References
- R. Bistritzer, A. H. MacDonald, *Moiré bands in twisted double-layer graphene*, Proc. Natl.
  Acad. Sci. USA **108**, 12233 (2011)
- G. Tarnopolsky, A. J. Kruchkov, A. Vishwanath, *Origin of Magic Angles in Twisted Bilayer
  Graphene*, Phys. Rev. Lett. **122**, 106405 (2019)
- S. Becker, M. Embree, J. Wittsten, M. Zworski, *Mathematics of magic angles in a model of
  twisted bilayer graphene*, Probab. Math. Phys. **3**, 69 (2022)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.TwistedBilayer

open Matrix Complex
open PhysicsMath.Mathematics
open scoped Real ComplexConjugate ENNReal

/-- A site of the lattice of momenta: the layer and the coordinates of `G`. -/
abbrev BMSite := Fin 2 × ℤ × ℤ

/-- The spinors on the lattice of momenta, `ℓ²`. -/
abbrev BMSpace := lp (fun _ : BMSite => EuclideanSpace ℂ (Fin 2)) 2

/-- The momentum `k - G` (first layer) or `k - G - q_1` (second layer) of a site. -/
noncomputable def siteMomentum (k : ℂ) (s : BMSite) : ℂ :=
  k - (s.2.1 * (shellMomentum 1 - shellMomentum 0) + s.2.2 * (shellMomentum 2 - shellMomentum 0))
    - if s.1 = 0 then 0 else shellMomentum 0

/-- The coordinates of `q_j - q_1`. -/
def neighborShift : Fin 3 → ℤ × ℤ := ![(0, 0), (1, 0), (0, 1)]

/-- The site of the other layer that is coupled by `T_j`. -/
def neighbor (s : BMSite) (j : Fin 3) : BMSite :=
  if s.1 = 0 then (1, s.2 + neighborShift j) else (0, s.2 - neighborShift j)

theorem neighbor_involutive (j : Fin 3) : Function.Involutive fun s => neighbor s j := by
  rintro ⟨l, G⟩
  fin_cases l <;> simp [neighbor]

/-- Coupled momenta differ by `q_j`. -/
theorem siteMomentum_neighbor (k : ℂ) (s : BMSite) (j : Fin 3) :
    siteMomentum k (neighbor s j)
      = siteMomentum k s + (if s.1 = 0 then -shellMomentum j else shellMomentum j) := by
  obtain ⟨l, m, n⟩ := s
  fin_cases l <;> fin_cases j <;> simp [neighbor, neighborShift, siteMomentum] <;> ring

/-! ### The coupling -/

/-- The matrix `T_j` as an operator on a spinor. -/
noncomputable def tunnelOperator (r : ℝ) (j : Fin 3) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (toEuclideanLin (tunnelMatrix r j)).toContinuousLinearMap

/-- `‖(a v_1, b v_0)‖ = c ‖v‖` if `|a| = |b| = c`. -/
private theorem norm_offDiagonal {a b : ℂ} {c : ℝ} (ha : ‖a‖ = c) (hb : ‖b‖ = c)
    (v : EuclideanSpace ℂ (Fin 2)) :
    ‖toEuclideanLin !![0, a; b, 0] v‖ = c * ‖v‖ := by
  have c0 : 0 ≤ c := ha ▸ norm_nonneg a
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg c0 (norm_nonneg _))).1 ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [toLpLin_apply, dotProduct, Fin.sum_univ_two, ha, hb, mul_pow]
  ring

theorem norm_tunnelOperator_le (r : ℝ) (j : Fin 3) : ‖tunnelOperator r j‖ ≤ 1 + |r| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have split : tunnelMatrix r j
      = (r : ℂ) • 1 + !![0, conj (tunnelPhase j); tunnelPhase j, 0] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [tunnelMatrix]
  have h1 : ‖tunnelPhase j‖ = 1 := by
    have := norm_shellMomentum j
    rwa [shellMomentum, norm_mul, norm_neg, norm_I, one_mul] at this
  change ‖toEuclideanLin (tunnelMatrix r j) v‖ ≤ _
  rw [split, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  refine (norm_add_le _ _).trans ?_
  rw [toLpLin_one, LinearMap.id_apply, norm_smul, norm_real, Real.norm_eq_abs,
    norm_offDiagonal (by rw [RCLike.norm_conj, h1]) h1]
  linarith

/-- **The coupling between the layers**, `(Vψ)(s) = ∑_j T_j ψ(neighbor s j)`. -/
noncomputable def bmCoupling (r : ℝ) : BMSpace →L[ℂ] BMSpace :=
  ∑ j, (lp.mapCLM 2 (fun _ : BMSite => tunnelOperator r j) (by positivity : (0 : ℝ) ≤ 1 + |r|)
      fun _ => norm_tunnelOperator_le r j).comp
    (lpReindex (neighbor_involutive j).toPerm).toContinuousLinearMap

theorem bmCoupling_apply (r : ℝ) (ψ : BMSpace) (s : BMSite) :
    bmCoupling r ψ s = ∑ j, tunnelOperator r j (ψ (neighbor s j)) := by
  rw [bmCoupling, _root_.sum_apply, FunLike.coe_sum, Finset.sum_apply]
  rfl

theorem norm_bmCoupling_le (r : ℝ) (ψ : BMSpace) :
    ‖bmCoupling r ψ‖ ≤ 3 * (1 + |r|) * ‖ψ‖ := by
  have h : (0 : ℝ) ≤ 1 + |r| := by positivity
  rw [bmCoupling, _root_.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => (1 + |r|) * ‖ψ‖) fun j _ => ?_).trans_eq ?_
  · refine (lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun t => ?_)
    set φ := lpReindex (neighbor_involutive j).toPerm ψ with hφ
    have hn : ‖φ‖ = ‖ψ‖ := (lpReindex _).norm_map ψ
    have le := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) φ t
    rw [hn] at le
    rw [Real.mul_rpow h (norm_nonneg ψ)]
    refine le_trans (Finset.sum_le_sum (g := fun s => (1 + |r|) ^ (2 : ℝ≥0∞).toReal
      * ‖φ s‖ ^ (2 : ℝ≥0∞).toReal) fun s _ => ?_) ?_
    · rw [← Real.mul_rpow h (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _)
        ((tunnelOperator r j).le_of_opNorm_le (norm_tunnelOperator_le r j) _) (by norm_num)
    · rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left le (Real.rpow_nonneg h _)
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-! ### States -/

/-- The kinetic part `σ·p_s` on the site `s`. -/
noncomputable def kineticTerm (k : ℂ) (ψ : BMSite → EuclideanSpace ℂ (Fin 2)) (s : BMSite) :
    EuclideanSpace ℂ (Fin 2) :=
  toEuclideanLin (diracMatrix (siteMomentum k s)) (ψ s)

/-- **A state of energy `E`** at the momentum `k`: a square summable `ψ ≠ 0` with `Hψ = Eψ`. -/
def IsBMState (r α : ℝ) (k : ℂ) (E : ℝ) (ψ : BMSpace) : Prop :=
  ψ ≠ 0 ∧ ∀ s, kineticTerm k ψ s + (α : ℂ) • bmCoupling r ψ s = (E : ℂ) • ψ s

theorem norm_kineticTerm (k : ℂ) (ψ : BMSite → EuclideanSpace ℂ (Fin 2)) (s : BMSite) :
    ‖kineticTerm k ψ s‖ = ‖siteMomentum k s‖ * ‖ψ s‖ :=
  norm_offDiagonal (RCLike.norm_conj _) rfl (ψ s)

private theorem IsBMState.kineticTerm_eq {r α E : ℝ} {k : ℂ} {ψ : BMSpace}
    (h : IsBMState r α k E ψ) (s : BMSite) :
    kineticTerm k ψ s = ((E : ℂ) • ψ - (α : ℂ) • bmCoupling r ψ : BMSpace) s := by
  rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply,
    ← h.2 s, add_sub_cancel_right]

/-- The kinetic energy of a state is finite. -/
theorem IsBMState.summable_kinetic {r α E : ℝ} {k : ℂ} {ψ : BMSpace} (h : IsBMState r α k E ψ) :
    Summable fun s => ‖kineticTerm k ψ s‖ ^ 2 := by
  simp only [h.kineticTerm_eq]
  simpa using (lp.memℓp ((E : ℂ) • ψ - (α : ℂ) • bmCoupling r ψ : BMSpace)).summable
    (p := 2) (by norm_num)

/-- **A gap**: if every momentum of the lattice has `|p| ≥ 1`, there is no state with
`|E| < 1 - 3|α|(1 + |r|)`. -/
theorem not_isBMState_of_one_le {r α E : ℝ} {k : ℂ} (hk : ∀ s, 1 ≤ ‖siteMomentum k s‖)
    (hE : |E| < 1 - 3 * |α| * (1 + |r|)) (ψ : BMSpace) : ¬IsBMState r α k E ψ := by
  intro h
  have h1 : ‖ψ‖ ≤ ‖((E : ℂ) • ψ - (α : ℂ) • bmCoupling r ψ : BMSpace)‖ := by
    refine lp.norm_mono two_ne_zero fun s => ?_
    rw [← h.kineticTerm_eq, norm_kineticTerm]
    exact le_mul_of_one_le_left (norm_nonneg _) (hk s)
  have h2 : ‖((E : ℂ) • ψ - (α : ℂ) • bmCoupling r ψ : BMSpace)‖
      ≤ (|E| + 3 * |α| * (1 + |r|)) * ‖ψ‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_mul]
    refine add_le_add le_rfl ?_
    refine (mul_le_mul_of_nonneg_left (norm_bmCoupling_le r ψ) (abs_nonneg α)).trans_eq ?_
    ring
  have pos : 0 < ‖ψ‖ := norm_pos_iff.2 h.1
  have : (|E| + 3 * |α| * (1 + |r|)) * ‖ψ‖ < 1 * ‖ψ‖ :=
    mul_lt_mul_of_pos_right (by linarith) pos
  linarith

/-- The centre of the hexagon. -/
noncomputable def hexagonCentre : ℂ := (√3 / 2 : ℝ) - (1 / 2 : ℝ) * I

/-- All momenta of the lattice have `|p| ≥ 1` at the centre of the hexagon. -/
theorem one_le_norm_siteMomentum_centre (s : BMSite) : 1 ≤ ‖siteMomentum hexagonCentre s‖ := by
  obtain ⟨l, m, n⟩ := s
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine (one_le_sq_iff₀ (norm_nonneg _)).1 ?_
  -- the momentum in terms of two integers
  have key : ∀ u v : ℤ, 4 ≤ 3 * u ^ 2 + v ^ 2 →
      1 ≤ ‖((√3 / 2 * u : ℝ) : ℂ) + ((v / 2 : ℝ) : ℂ) * I‖ ^ 2 := by
    intro u v h
    have h' : (4 : ℝ) ≤ 3 * (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := by exact_mod_cast h
    rw [Complex.sq_norm, normSq_add_mul_I]
    linear_combination (1 / 4 : ℝ) * h' - ((u : ℝ) ^ 2 / 4) * h3
  -- `u` is odd if the second integer is `±1`
  have odd : ∀ u : ℤ, u % 2 = 1 → 1 ≤ u ^ 2 := fun u hu => by
    have : u ≠ 0 := by omega
    have := mul_self_pos.2 this
    nlinarith
  have big : ∀ v : ℤ, v ≤ -2 ∨ 2 ≤ v → 4 ≤ v ^ 2 := fun v hv => by
    rcases hv with h | h <;> nlinarith
  fin_cases l
  · have e : siteMomentum hexagonCentre (0, m, n)
        = ((√3 / 2 * (1 - m + n : ℤ) : ℝ) : ℂ) + (((-1 - 3 * (m + n) : ℤ) / 2 : ℝ) : ℂ) * I := by
      simp only [siteMomentum, hexagonCentre, shellMomentum_zero, shellMomentum_one,
        shellMomentum_two, ↓reduceIte, sub_zero]
      push_cast
      ring
    change 1 ≤ ‖siteMomentum hexagonCentre (0, m, n)‖ ^ 2
    rw [e]
    refine key _ _ ?_
    by_cases hs : m + n = 0
    · have := odd (1 - m + n) (by omega)
      rw [hs]
      omega
    by_cases hs' : m + n = -1
    · have : (-1 - 3 * (m + n)) = 2 := by omega
      rw [this]
      nlinarith [sq_nonneg (1 - m + n)]
    have := big (-1 - 3 * (m + n)) (by omega)
    nlinarith [sq_nonneg (1 - m + n)]
  · have e : siteMomentum hexagonCentre (1, m, n)
        = ((√3 / 2 * (1 - m + n : ℤ) : ℝ) : ℂ) + (((1 - 3 * (m + n) : ℤ) / 2 : ℝ) : ℂ) * I := by
      simp only [siteMomentum, hexagonCentre, shellMomentum_zero, shellMomentum_one,
        shellMomentum_two, one_ne_zero, ↓reduceIte]
      push_cast
      ring
    change 1 ≤ ‖siteMomentum hexagonCentre (1, m, n)‖ ^ 2
    rw [e]
    refine key _ _ ?_
    by_cases hs : m + n = 0
    · have := odd (1 - m + n) (by omega)
      rw [hs]
      omega
    have := big (1 - 3 * (m + n)) (by omega)
    nlinarith [sq_nonneg (1 - m + n)]

/-- **No state near energy zero at the centre of the hexagon** for small coupling. -/
theorem not_isBMState_centre {r α E : ℝ} (hE : |E| < 1 - 3 * |α| * (1 + |r|)) (ψ : BMSpace) :
    ¬IsBMState r α hexagonCentre E ψ :=
  not_isBMState_of_one_le one_le_norm_siteMomentum_centre hE ψ

/-- **No flat band for small coupling**: if `3|α|(1 + |r|) < 1`, no energy with
`|E| < 1 - 3|α|(1 + |r|)` is the energy of a state at every momentum. -/
theorem not_flat_of_small_coupling {r α E : ℝ} (hE : |E| < 1 - 3 * |α| * (1 + |r|)) :
    ¬∀ k, ∃ ψ, IsBMState r α k E ψ := fun h => by
  obtain ⟨ψ, hψ⟩ := h hexagonCentre
  exact not_isBMState_centre hE ψ hψ

/-- Without coupling there is a state of energy zero at `k = 0`. -/
theorem exists_isBMState_zero_coupling (r : ℝ) : ∃ ψ, IsBMState r 0 0 0 ψ := by
  set v : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1 with hv
  refine ⟨lp.single 2 ((0, 0, 0) : BMSite) v, fun h => ?_, fun s => ?_⟩
  · have := congrArg (fun φ : BMSpace => ‖φ‖) h
    simp only [norm_zero] at this
    rw [lp.norm_single (by norm_num)] at this
    simp [hv] at this
  · rw [ofReal_zero, zero_smul, zero_smul, add_zero]
    refine norm_eq_zero.1 ?_
    rw [norm_kineticTerm]
    by_cases h : s = (0, 0, 0)
    · subst h
      simp [siteMomentum]
    · rw [lp.single_apply_ne _ _ _ h, norm_zero, mul_zero]

/-! ### The first shell -/

/-- The four sites of the first shell. -/
def shellSite : Fin 4 → BMSite := Fin.cons (0, 0, 0) fun j => (1, neighborShift j)

private theorem shellSite_zero : shellSite 0 = (0, 0, 0) := rfl

private theorem shellSite_succ (i : Fin 3) : shellSite i.succ = (1, neighborShift i) := rfl

/-- **The first-shell matrix is the model restricted to four sites**: for `ψ` with the values `x`
on these sites and zero elsewhere, `Hψ` has there the values `firstShell x`. -/
theorem firstShell_eq_truncation (r α : ℝ) (k : ℂ) (x : EuclideanSpace ℂ (Fin 4 × Fin 2))
    (ψ : BMSpace) (hin : ∀ t, ψ (shellSite t) = WithLp.toLp 2 (site x t))
    (hout : ∀ s, (∀ t, s ≠ shellSite t) → ψ s = 0) (t : Fin 4) :
    kineticTerm k ψ (shellSite t) + (α : ℂ) • bmCoupling r ψ (shellSite t)
      = WithLp.toLp 2 (site (shellOperator r α k x) t) := by
  have op : ∀ (j : Fin 3) (v : Fin 2 → ℂ), tunnelOperator r j (WithLp.toLp 2 v)
      = WithLp.toLp 2 (tunnelMatrix r j *ᵥ v) := fun _ _ => rfl
  have kin : ∀ (p : ℂ) (v : Fin 2 → ℂ), toEuclideanLin (diracMatrix p) (WithLp.toLp 2 v)
      = WithLp.toLp 2 (diracMatrix p *ᵥ v) := fun _ _ => rfl
  rw [bmCoupling_apply, kineticTerm, hin, kin]
  induction t using Fin.cases with
  | zero =>
    have n : ∀ j : Fin 3, neighbor (shellSite 0) j = shellSite j.succ := fun j => by
      rw [shellSite_zero, shellSite_succ, neighbor, ite_eq_left rfl]
      exact congrArg (Prod.mk 1) (zero_add _)
    have p : siteMomentum k (shellSite 0) = k := by
      simp [siteMomentum, shellSite_zero]
    simp only [n, hin, op]
    rw [p, site_shellOperator_zero, WithLp.toLp_add, WithLp.toLp_sum, Finset.smul_sum]
    simp only [WithLp.toLp_smul]
  | succ i =>
    have p : siteMomentum k (shellSite i.succ) = k - shellMomentum i := by
      rw [shellSite_succ]
      fin_cases i <;> simp [siteMomentum, neighborShift] <;> ring
    -- only the neighbour `j = i` is one of the four sites
    have n' : ∀ j : Fin 3,
        neighbor (shellSite i.succ) j = (0, neighborShift i - neighborShift j) := fun j => by
      rw [shellSite_succ, neighbor, ite_eq_right one_ne_zero]
    have n : ∀ j : Fin 3, ψ (neighbor (shellSite i.succ) j)
        = if j = i then WithLp.toLp 2 (site x 0) else 0 := fun j => by
      rw [n']
      split_ifs with h
      · rw [h, sub_self]
        exact hin 0
      · refine hout _ fun t => ?_
        induction t using Fin.cases with
        | zero =>
          rw [shellSite_zero, Ne, Prod.ext_iff]
          rintro ⟨-, e⟩
          refine h ?_
          revert e
          fin_cases i <;> fin_cases j <;> simp [neighborShift, Prod.ext_iff]
        | succ l =>
          rw [shellSite_succ, Ne, Prod.ext_iff]
          exact fun e => zero_ne_one e.1
    simp only [n]
    rw [p, site_shellOperator_succ, WithLp.toLp_add, WithLp.toLp_smul, add_comm]
    congr 2
    rw [Finset.sum_eq_single i, ite_eq_left rfl, op]
    · intro j _ hj
      rw [ite_eq_right hj, map_zero]
    · exact fun h => absurd (Finset.mem_univ i) h

end PhysicsMath.CondensedMatter.TwistedBilayer
