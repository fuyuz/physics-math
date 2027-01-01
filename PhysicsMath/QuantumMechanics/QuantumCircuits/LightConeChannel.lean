module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import PhysicsMath.Mathematics.PowerDecay
public import PhysicsMath.QuantumMechanics.QuantumCircuits.LightConeCorrelations

/-!
# Correlations on the edge of the light cone: a one-site channel

In the state of infinite temperature the correlation of a one-site observable `a` with a one-site
observable `b` on the edge of the light cone, `t` layers later, is

`⟨a(t) b⟩ = (1/d) tr (M^t(a) b)`,  `M(a) = (1/d) tr₁ (U† (a ⊗ 1) U)`,

if the gate `U` is the same all along the edge. This holds for every unitary gate; for
dual-unitary gates these are the only correlations that do not vanish
(`LightConeCorrelations`). So these correlations of an interacting many-body system are given by a
`d² × d²` matrix. The map `M` is a channel, unital and trace preserving, and its eigenvalues lie
in the unit disc. If none on the traceless operators lies on the circle, these correlations decay
exponentially; for the swap they never decay.

The gates and the observables are inputs; no new physical assumption is used.

## Main definitions
- `lightConeMap U`: the map `M`
- `rayMap V t`: the composition of the maps of the gates `V 0, …, V (t - 1)` on a ray

## Main results
- `infiniteTempCorr_lightRay`: `⟨a(t) b⟩ = (1/d) tr (M_{t-1} ⋯ M_0(a) b)` along a light ray
- `infiniteTempCorr_brickwork_edge`, `infiniteTempCorr_brickwork_edge_left`: on the two edges of
  a brickwork circuit, `(1/d) tr (M^t(a) b)`
- `lightConeMap_one`, `trace_lightConeMap`, `lightConeMap_eq_sum`: unital, trace preserving,
  completely positive
- `norm_le_one_of_lightConeMap_eq_smul`: the eigenvalues lie in the unit disc
- `lightConeMap_swapGate`: for the swap `M` is the identity
- `exists_norm_trace_lightConeMap_pow_le`: exponential decay of the correlations

## Not covered
The correlations of operators on more than one site.

## References
- B. Bertini, P. Kos, T. Prosen, *Exact correlation functions for dual-unitary lattice models in
  1+1 dimensions*, Phys. Rev. Lett. **123**, 210601 (2019)
- S. Gopalakrishnan, A. Lamacraft, *Unitary circuits of finite depth and infinite width from
  quantum channels*, Phys. Rev. B **100**, 064309 (2019)
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker ComplexOrder ComplexConjugate

namespace PhysicsMath.QuantumMechanics.QuantumCircuits

open ManyBody Mathematics

variable {Λ α : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype α] [DecidableEq α]

/-! ### The map of the edge -/

/-- The **map of the light cone** `M(a) = (1/d) tr₁ (U† (a ⊗ 1) U)`: what the gate `U` carries
from the first site to the second. -/
noncomputable def lightConeMap (U : Matrix (α × α) (α × α) ℂ) :
    Module.End ℂ (Matrix α α ℂ) where
  toFun a := (Fintype.card α : ℂ)⁻¹ • traceFst (star U * (a ⊗ₖ (1 : Matrix α α ℂ)) * U)
  map_add' a b := by
    rw [add_kronecker, mul_add, add_mul, ← smul_add]
    congr 1
    ext i j
    simp only [traceFst_apply, Matrix.add_apply, sum_add_distrib]
  map_smul' c a := by
    rw [smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, smul_comm c]
    congr 1
    ext i j
    simp only [traceFst_apply, Matrix.smul_apply, smul_sum]

theorem lightConeMap_apply (U : Matrix (α × α) (α × α) ℂ) (a : Matrix α α ℂ) :
    lightConeMap U a
      = (Fintype.card α : ℂ)⁻¹ • traceFst (star U * (a ⊗ₖ (1 : Matrix α α ℂ)) * U) := rfl

/-- The adjoint of `M` with respect to the trace. -/
private noncomputable def lightConeAdj (U : Matrix (α × α) (α × α) ℂ) (b : Matrix α α ℂ) :
    Matrix α α ℂ :=
  (Fintype.card α : ℂ)⁻¹ • traceSnd (U * ((1 : Matrix α α ℂ) ⊗ₖ b) * star U)

private theorem trace_lightConeAdj_mul (U : Matrix (α × α) (α × α) ℂ) (a b : Matrix α α ℂ) :
    (lightConeAdj U b * a).trace = (b * lightConeMap U a).trace := by
  rw [lightConeAdj, lightConeMap_apply, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    trace_traceSnd_mul, trace_mul_comm b, trace_traceFst_mul]
  congr 1
  rw [Matrix.mul_assoc (U * _), trace_mul_comm (U * _), ← Matrix.mul_assoc,
    trace_mul_comm _ (_ ⊗ₖ b)]

/-- One gate on the edge: an operator `O` that does not act on the second site `y` of the gate is
correlated with `b` on `y` as it was with `M†(b)` on `x`. -/
private theorem trace_conj_mul_onSite [Nonempty α] (g : Gate Λ α) {O : SiteOp Λ α}
    (hO : ∀ m : Matrix α α ℂ, Commute (onSite (Q := fun _ : Λ => α) g.right m) O)
    (b : Matrix α α ℂ) :
    (star g.op * O * g.op * onSite (Q := fun _ : Λ => α) g.right b).trace
      = (O * onSite (Q := fun _ : Λ => α) g.left (lightConeAdj g.U b)).trace := by
  have hb : onPair g.left_ne_right ((1 : Matrix α α ℂ) ⊗ₖ b)
      = onSite (Q := fun _ : Λ => α) g.right b := by
    rw [onPair_kronecker, map_one, Matrix.one_mul]
  have hc : g.op * onSite (Q := fun _ : Λ => α) g.right b * star g.op
      = onPair g.left_ne_right (g.U * ((1 : Matrix α α ℂ) ⊗ₖ b) * star g.U) := by
    rw [map_mul, map_mul, map_star, hb, Gate.op]
  have h1 : (star g.op * O * g.op * onSite (Q := fun _ : Λ => α) g.right b).trace
      = (O * onPair g.left_ne_right (g.U * ((1 : Matrix α α ℂ) ⊗ₖ b) * star g.U)).trace := by
    rw [← hc, Matrix.mul_assoc (star g.op * O), Matrix.mul_assoc (star g.op),
      trace_mul_comm (star g.op)]
    simp only [Matrix.mul_assoc]
  have h2 := trace_siteTrace g.right
    (O * onPair g.left_ne_right (g.U * ((1 : Matrix α α ℂ) ⊗ₖ b) * star g.U))
  rw [siteTrace_mul_of_commute_left hO, siteTrace_onPair] at h2
  rw [h1, lightConeAdj, map_smul, Matrix.mul_smul, trace_smul, h2, smul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- Gates that commute with `B` do not change the trace of the evolved operator against `B`. -/
private theorem trace_heisenberg_mul {gs : List (Gate Λ α)} {B : SiteOp Λ α}
    (h : ∀ g ∈ gs, Commute g.op B) (W : SiteOp Λ α) :
    (heisenberg gs W * B).trace = (W * B).trace := by
  have hc : Commute (circuitOp gs) B := Commute.list_prod_left _ _ fun x hx => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    exact h g hg
  have e : heisenberg gs W * B = heisenberg gs (W * B) := by
    rw [heisenberg_eq, heisenberg_eq]
    simp only [Matrix.mul_assoc]
    rw [hc.eq]
  rw [e, trace_heisenberg]

private theorem trace_layer_mul [Nonempty α] {L : List (Gate Λ α)} (hL : IsLayer L)
    {g : Gate Λ α} (hmem : g ∈ L ∨ g.swap ∈ L) {X : Finset Λ} {O : SiteOp Λ α}
    (hO : IsSupportedOn X O) (hy : g.right ∉ X) (b : Matrix α α ℂ) :
    (heisenberg L O * onSite (Q := fun _ : Λ => α) g.right b).trace
      = (O * onSite (Q := fun _ : Λ => α) g.left (lightConeAdj g.U b)).trace := by
  obtain ⟨h, hhL, hop, hsites⟩ : ∃ h ∈ L, h.op = g.op ∧ h.sites = g.sites := by
    rcases hmem with h | h
    · exact ⟨g, h, rfl, rfl⟩
    · exact ⟨g.swap, h, g.op_swap, g.sites_swap⟩
  obtain ⟨pre, post, rfl, hpre, h1, h2⟩ := hL.exists_split hhL
  have hx : g.left ∈ g.sites := mem_insert_self _ _
  have hy' : g.right ∈ g.sites := mem_insert_of_mem (mem_singleton_self _)
  have hpre_x : ∀ k ∈ pre, g.left ∉ k.sites := fun k hk hc =>
    Finset.disjoint_left.1 (h1 k hk) hc (hsites ▸ hx)
  have hpre_y : ∀ k ∈ pre, g.right ∉ k.sites := fun k hk hc =>
    Finset.disjoint_left.1 (h1 k hk) hc (hsites ▸ hy')
  have hpost_y : ∀ k ∈ post, g.right ∉ k.sites := fun k hk hc =>
    Finset.disjoint_left.1 (h2 k hk) (hsites ▸ hy') hc
  have hcomm : ∀ {gs : List (Gate Λ α)} {z : Λ}, (∀ k ∈ gs, z ∉ k.sites) →
      ∀ (m : Matrix α α ℂ), ∀ k ∈ gs, Commute k.op (onSite (Q := fun _ : Λ => α) z m) :=
    fun hz m k hk => (commute_onSite_of_notMem k.isSupportedOn_op (hz k hk) m).symm
  set Y : Finset Λ := {z | z ∈ X ∨ ∃ k ∈ pre, z ∈ k.sites} with hY
  have hsupp : IsSupportedOn Y (heisenberg pre O) := by
    refine isSupportedOn_heisenberg_layer hpre hO (fun z hz => ?_) fun k hk _ z hz => ?_
    · exact mem_filter.2 ⟨mem_univ _, Or.inl hz⟩
    · exact mem_filter.2 ⟨mem_univ _, Or.inr ⟨k, hk, hz⟩⟩
  have hcy : ∀ m : Matrix α α ℂ,
      Commute (onSite (Q := fun _ : Λ => α) g.right m) (heisenberg pre O) := by
    refine commute_onSite_of_notMem hsupp ?_
    rw [hY, mem_filter, not_and, not_or]
    exact fun _ => ⟨hy, fun ⟨k, hk, hc⟩ => hpre_y k hk hc⟩
  rw [heisenberg_append, heisenberg_cons, hop, trace_heisenberg_mul (hcomm hpost_y b),
    trace_conj_mul_onSite g hcy, trace_heisenberg_mul (hcomm hpre_x _)]

/-- The composition `M_{t-1} ⋯ M_0` of the maps of the gates on a ray. -/
noncomputable def rayMap (V : ℕ → Matrix (α × α) (α × α) ℂ) :
    ℕ → Matrix α α ℂ → Matrix α α ℂ
  | 0, a => a
  | t + 1, a => lightConeMap (V t) (rayMap V t a)

/-- If the gate is the same on the whole ray, the composition is the power `M^t`. -/
theorem rayMap_of_eq {V : ℕ → Matrix (α × α) (α × α) ℂ} {U : Matrix (α × α) (α × α) ℂ}
    {t : ℕ} (h : ∀ k < t, V k = U) (a : Matrix α α ℂ) :
    rayMap V t a = (lightConeMap U ^ t) a := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [rayMap, ih fun k hk => h k (by omega), h t (by omega), pow_succ',
      mul_apply_eq_comp]

private noncomputable def rayAdj (V : ℕ → Matrix (α × α) (α × α) ℂ) :
    ℕ → Matrix α α ℂ → Matrix α α ℂ
  | 0, b => b
  | t + 1, b => rayAdj V t (lightConeAdj (V t) b)

private theorem trace_rayAdj_mul (V : ℕ → Matrix (α × α) (α × α) ℂ) (t : ℕ)
    (a b : Matrix α α ℂ) : (rayAdj V t b * a).trace = (b * rayMap V t a).trace := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih => rw [rayAdj, ih, trace_lightConeAdj_mul, rayMap]

variable {L : ℕ → List (Gate Λ α)} {z : ℕ → Λ} {X : ℕ → Finset Λ}
  {V : ℕ → Matrix (α × α) (α × α) ℂ} {t : ℕ}

private theorem trace_lightRay_mul [Nonempty α] (h : IsLightRay L z X V t) {O : SiteOp Λ α}
    (hO : IsSupportedOn (X 0) O) (b : Matrix α α ℂ) :
    (heisenberg ((List.range t).flatMap L) O * onSite (Q := fun _ : Λ => α) (z t) b).trace
      = (O * onSite (Q := fun _ : Λ => α) (z 0) (rayAdj V t b)).trace := by
  induction t generalizing b with
  | zero => rfl
  | succ t ih =>
    have ht := h.mono (Nat.le_succ t)
    obtain ⟨g, hg, hl, hr, hU⟩ := h.gate t (by omega)
    have hstep := trace_layer_mul (h.isLayer t (by omega)) hg (ht.isSupportedOn hO)
      (hr ▸ h.ahead t (by omega)) b
    rw [hl, hr, hU, ih ht] at hstep
    rw [List.range_succ, List.flatMap_append, heisenberg_append, List.flatMap_singleton]
    exact hstep

/-- **Correlations along a light ray**: for every unitary gate,
`⟨a(t) b_{z t}⟩ = (1/d) tr (M_{t-1} ⋯ M_0(a) b)`. -/
theorem infiniteTempCorr_lightRay [Nonempty α] (h : IsLightRay L z X V t)
    (hz : z 0 ∈ X 0) (a b : Matrix α α ℂ) :
    infiniteTempCorr (heisenberg ((List.range t).flatMap L)
        (onSite (Q := fun _ : Λ => α) (z 0) a)) (onSite (Q := fun _ : Λ => α) (z t) b)
      = (Fintype.card α : ℂ)⁻¹ * (rayMap V t a * b).trace := by
  have hO : IsSupportedOn (X 0) (onSite (Q := fun _ : Λ => α) (z 0) a) :=
    (isSupportedOn_onSite (Q := fun _ : Λ => α) (z 0) a).mono (singleton_subset_iff.2 hz)
  have htr := trace_siteTrace (z 0) (onSite (Q := fun _ : Λ => α) (z 0) (a * rayAdj V t b))
  rw [siteTrace_onSite, trace_smul, trace_one, smul_eq_mul] at htr
  have hd : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hD : (Fintype.card (Λ → α) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [infiniteTempCorr, trace_lightRay_mul h hO, ← map_mul, trace_mul_comm (rayMap V t a),
    ← trace_rayAdj_mul, trace_mul_comm (rayAdj V t b), div_eq_iff hD]
  rw [mul_comm] at htr
  rw [mul_assoc, mul_comm (a * rayAdj V t b).trace, htr, inv_mul_cancel_left₀ hd]

/-! ### The edges of a brickwork circuit -/

variable {N : ℕ} {G : BrickGates α}

/-- **The correlation on the right edge** of the light cone: if the gate is `U` all along the
edge, `⟨a(t) b_{x+t}⟩ = (1/d) tr (M^t(a) b)`. -/
theorem infiniteTempCorr_brickwork_edge [Nonempty α] (π t : ℕ) (x y : Fin N)
    (hx : x.val % 2 = π % 2) (hy : y.val = x.val + t) {U : Matrix (α × α) (α × α) ℂ}
    (hU : ∀ k < t, G.U k (x.val + k) = U) (a b : Matrix α α ℂ) :
    infiniteTempCorr (heisenberg (brickwork G π t) (onSite (Q := fun _ : Fin N => α) x a))
        (onSite (Q := fun _ : Fin N => α) y b)
      = (Fintype.card α : ℂ)⁻¹ * ((lightConeMap U ^ t) a * b).trace := by
  have ht : x.val + t < N := hy ▸ y.isLt
  have e0 : (⟨min (x.val + 0) (N - 1), by omega⟩ : Fin N) = x :=
    Fin.ext (show min (x.val + 0) (N - 1) = x.val by omega)
  have et : (⟨min (x.val + t) (N - 1), by omega⟩ : Fin N) = y :=
    Fin.ext (show min (x.val + t) (N - 1) = y.val by omega)
  have h := infiniteTempCorr_lightRay (isLightRay_right G π t x hx ht)
    (mem_filter.2 ⟨mem_univ _, by simp⟩) a b
  rw [e0, et, rayMap_of_eq hU] at h
  exact h

/-- The correlation on the left edge: `M` is the map of the gate seen from the other side. -/
theorem infiniteTempCorr_brickwork_edge_left [Nonempty α] (π t : ℕ) (x y : Fin N)
    (hx : x.val % 2 = (π + 1) % 2) (hy : y.val + t = x.val) {U : Matrix (α × α) (α × α) ℂ}
    (hU : ∀ k < t, G.U k (x.val - k - 1) = U) (a b : Matrix α α ℂ) :
    infiniteTempCorr (heisenberg (brickwork G π t) (onSite (Q := fun _ : Fin N => α) x a))
        (onSite (Q := fun _ : Fin N => α) y b)
      = (Fintype.card α : ℂ)⁻¹ * ((lightConeMap (swapLegs U) ^ t) a * b).trace := by
  have ht : t ≤ x.val := by omega
  have e0 : (⟨x.val - 0, by omega⟩ : Fin N) = x := Fin.ext (Nat.sub_zero _)
  have et : (⟨x.val - t, by omega⟩ : Fin N) = y := Fin.ext (show x.val - t = y.val by omega)
  have h := infiniteTempCorr_lightRay (isLightRay_left G π t x hx ht)
    (mem_filter.2 ⟨mem_univ _, by simp⟩) a b
  rw [e0, et, rayMap_of_eq (U := swapLegs U) fun k hk => by rw [hU k hk]] at h
  exact h

/-! ### Properties of the map -/

variable {U : Matrix (α × α) (α × α) ℂ}

/-- `M` is unital. -/
theorem lightConeMap_one [Nonempty α] (hU : U ∈ unitaryGroup (α × α) ℂ) :
    lightConeMap U 1 = 1 := by
  have h : traceFst (1 : Matrix (α × α) (α × α) ℂ)
      = (Fintype.card α : ℂ) • (1 : Matrix α α ℂ) := by
    rw [← one_kronecker_one, traceFst_kronecker, trace_one]
  rw [lightConeMap_apply, one_kronecker_one, Matrix.mul_one, mem_unitaryGroup_iff'.1 hU, h,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]

/-- `M` preserves the trace. -/
theorem trace_lightConeMap [Nonempty α] (hU : U ∈ unitaryGroup (α × α) ℂ) (a : Matrix α α ℂ) :
    (lightConeMap U a).trace = a.trace := by
  rw [lightConeMap_apply, trace_smul, trace_traceFst, trace_mul_cycle,
    mem_unitaryGroup_iff.1 hU, Matrix.one_mul, trace_kronecker, trace_one, smul_eq_mul,
    mul_comm a.trace, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- The Kraus operators of `M`. -/
noncomputable def lightConeKraus (U : Matrix (α × α) (α × α) ℂ) (p : α × α) : Matrix α α ℂ :=
  Matrix.of fun o j => ((Real.sqrt (Fintype.card α))⁻¹ : ℝ) * U (o, p.2) (p.1, j)

/-- **`M` is completely positive**: it has the Kraus form `M(a) = ∑ K† a K`. -/
theorem lightConeMap_eq_sum (U : Matrix (α × α) (α × α) ℂ) (a : Matrix α α ℂ) :
    lightConeMap U a = ∑ p, (lightConeKraus U p)ᴴ * a * lightConeKraus U p := by
  have hs : ((Real.sqrt (Fintype.card α))⁻¹ : ℂ) * ((Real.sqrt (Fintype.card α))⁻¹ : ℂ)
      = (Fintype.card α : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast]
  ext j j'
  have h : ∀ i, (star U * (a ⊗ₖ (1 : Matrix α α ℂ)) * U) (i, j) (i, j')
      = ∑ q, ∑ o', ∑ o, star (U (o, q) (i, j)) * a o o' * U (o', q) (i, j') := by
    intro i
    simp only [Matrix.mul_apply, star_apply, Fintype.sum_prod_type, kroneckerMap_apply,
      Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, sum_mul]
    exact sum_comm
  simp only [lightConeMap_apply, Matrix.smul_apply, traceFst_apply, h, Matrix.sum_apply,
    Matrix.mul_apply, conjTranspose_apply, lightConeKraus, of_apply, Fintype.sum_prod_type,
    smul_eq_mul, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun q _ => sum_congr rfl fun o' _ =>
    sum_congr rfl fun o _ => ?_
  rw [← hs, Complex.ofReal_inv, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
  ring

/-- `M` maps positive matrices to positive matrices. -/
theorem posSemidef_lightConeMap (U : Matrix (α × α) (α × α) ℂ) {a : Matrix α α ℂ}
    (ha : a.PosSemidef) : (lightConeMap U a).PosSemidef := by
  rw [lightConeMap_eq_sum]
  exact posSemidef_sum _ fun p _ => ha.conjTranspose_mul_mul_same _

private theorem trace_conjTranspose_mul_self_eq {m : Type*} [Fintype m] (a : Matrix m m ℂ) :
    (aᴴ * a).trace = ((∑ i, ∑ j, ‖a i j‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    Complex.conj_mul']
  push_cast
  exact sum_comm

/-- **`M` does not increase the Hilbert–Schmidt norm.** -/
theorem sum_norm_sq_lightConeMap_le (hU : U ∈ unitaryGroup (α × α) ℂ) (a : Matrix α α ℂ) :
    ∑ i, ∑ j, ‖lightConeMap U a i j‖ ^ 2 ≤ ∑ i, ∑ j, ‖a i j‖ ^ 2 := by
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  set d := Fintype.card α with hd
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 Fintype.card_pos
  set Y := star U * (a ⊗ₖ (1 : Matrix α α ℂ)) * U with hY
  have hYY : ∑ p, ∑ q, ‖Y p q‖ ^ 2 = d * ∑ i, ∑ j, ‖a i j‖ ^ 2 := by
    apply Complex.ofReal_injective
    have h : (Yᴴ * Y).trace = d * (aᴴ * a).trace := by
      have hc : Yᴴ * Y = star U * ((aᴴ * a) ⊗ₖ (1 : Matrix α α ℂ)) * U := by
        rw [hY, ← star_eq_conjTranspose]
        simp only [star_mul, star_star, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc U, mem_unitaryGroup_iff.1 hU, Matrix.one_mul,
          ← Matrix.mul_assoc (star (a ⊗ₖ (1 : Matrix α α ℂ))), star_eq_conjTranspose
          (a ⊗ₖ (1 : Matrix α α ℂ)), conjTranspose_kronecker, conjTranspose_one,
          ← mul_kronecker_mul, Matrix.mul_one]
      rw [hc, trace_mul_cycle, mem_unitaryGroup_iff.1 hU, Matrix.one_mul, trace_kronecker,
        trace_one, mul_comm, ← hd]
    rw [trace_conjTranspose_mul_self_eq, trace_conjTranspose_mul_self_eq] at h
    rw [h]
    push_cast
    ring
  have hCS : ∀ j j' : α, ‖∑ i, Y (i, j) (i, j')‖ ^ 2 ≤ d * ∑ i, ‖Y (i, j) (i, j')‖ ^ 2 := by
    intro j j'
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    exact sq_sum_le_card_mul_sum_sq
  have hdiag : ∑ j, ∑ j', ∑ i, ‖Y (i, j) (i, j')‖ ^ 2 ≤ ∑ p, ∑ q, ‖Y p q‖ ^ 2 := by
    simp only [Fintype.sum_prod_type]
    calc ∑ j, ∑ j', ∑ i, ‖Y (i, j) (i, j')‖ ^ 2
        = ∑ i, ∑ j, ∑ j', ‖Y (i, j) (i, j')‖ ^ 2 := by
          exact (sum_congr rfl fun _ _ => sum_comm).trans sum_comm
      _ ≤ _ := sum_le_sum fun i _ => sum_le_sum fun j _ =>
          single_le_sum (f := fun i' => ∑ j', ‖Y (i, j) (i', j')‖ ^ 2)
            (fun i' _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  have hM : ∀ j j', ‖lightConeMap U a j j'‖ ^ 2 = (d : ℝ)⁻¹ ^ 2 * ‖∑ i, Y (i, j) (i, j')‖ ^ 2 := by
    intro j j'
    rw [lightConeMap_apply, Matrix.smul_apply, norm_smul, norm_inv, Complex.norm_natCast,
      mul_pow, traceFst_apply]
  simp only [hM, ← mul_sum]
  have h1 : ∑ j, ∑ j', ‖∑ i, Y (i, j) (i, j')‖ ^ 2
      ≤ d * (d * ∑ i, ∑ j, ‖a i j‖ ^ 2) := by
    refine (sum_le_sum fun j _ => sum_le_sum fun j' _ => hCS j j').trans ?_
    simp only [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hYY ▸ hdiag) hd0.le
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
  field_simp

/-- **All eigenvalues of `M` lie in the unit disc.** -/
theorem norm_le_one_of_lightConeMap_eq_smul (hU : U ∈ unitaryGroup (α × α) ℂ) {μ : ℂ}
    {a : Matrix α α ℂ} (ha : a ≠ 0) (h : lightConeMap U a = μ • a) : ‖μ‖ ≤ 1 := by
  have hle := sum_norm_sq_lightConeMap_le hU a
  simp only [h, Matrix.smul_apply, norm_smul, mul_pow, ← mul_sum] at hle
  have hpos : 0 < ∑ i, ∑ j, ‖a i j‖ ^ 2 := by
    obtain ⟨i, j, hij⟩ : ∃ i j, a i j ≠ 0 := by
      by_contra hc
      exact ha (Matrix.ext fun i j => by simpa using not_exists.1 (not_exists.1 hc i) j)
    refine sum_pos' (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) ⟨i, mem_univ _, ?_⟩
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨j, mem_univ _, pow_pos (norm_pos_iff.2 hij) 2⟩
  have h2 : ‖μ‖ ^ 2 ≤ 1 := le_of_mul_le_mul_right (by rwa [one_mul]) hpos
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h2

/-! ### From no decay to exponential decay -/

/-- **For the swap `M` is the identity**: the correlations on the edge never decay. -/
theorem lightConeMap_swapGate [Nonempty α] : lightConeMap (swapGate (α := α)) = 1 := by
  refine LinearMap.ext fun a => ?_
  rw [lightConeMap_apply, star_swapGate_conj_kronecker, traceFst_kronecker, trace_one,
    smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
  rfl

open scoped Matrix.Norms.Elementwise in
/-- **Exponential decay**: if `M` has no eigenvalue of modulus one on the traceless operators, the
correlations on the edge of the light cone of every traceless `a` decay exponentially, with a rate
`r < 1` that does not depend on the operators. -/
theorem exists_norm_trace_lightConeMap_pow_le [Nonempty α] (hU : U ∈ unitaryGroup (α × α) ℂ)
    (h : ∀ (μ : ℂ) (a : Matrix α α ℂ), a ≠ 0 → a.trace = 0 → lightConeMap U a = μ • a →
      ‖μ‖ ≠ 1) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ a b : Matrix α α ℂ, a.trace = 0 →
      ∃ C : ℝ, ∀ t : ℕ, ‖((lightConeMap U ^ t) a * b).trace‖ ≤ C * r ^ t := by
  have hd : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- remove the eigenvalue `1` of the identity
  set P : Module.End ℂ (Matrix α α ℂ) :=
    (traceLinearMap α ℂ ℂ).smulRight ((Fintype.card α : ℂ)⁻¹ • (1 : Matrix α α ℂ)) with hP
  set f := lightConeMap U - P with hf
  have hP0 : ∀ a : Matrix α α ℂ, a.trace = 0 → P a = 0 := fun a ha => by
    rw [hP, LinearMap.smulRight_apply, traceLinearMap_apply, ha, zero_smul]
  have hf0 : ∀ a : Matrix α α ℂ, a.trace = 0 → f a = lightConeMap U a := fun a ha => by
    rw [hf, LinearMap.sub_apply, hP0 a ha, sub_zero]
  have htrP : ∀ a : Matrix α α ℂ, (P a).trace = a.trace := fun a => by
    rw [hP, LinearMap.smulRight_apply, traceLinearMap_apply, trace_smul, trace_smul, trace_one,
      smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hd, mul_one]
  have hpow : ∀ (a : Matrix α α ℂ), a.trace = 0 → ∀ t,
      (f ^ t) a = (lightConeMap U ^ t) a ∧ ((lightConeMap U ^ t) a).trace = 0 := by
    intro a ha t
    induction t with
    | zero => exact ⟨rfl, ha⟩
    | succ t ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih.1, hf0 _ ih.2,
        trace_lightConeMap hU]
      exact ⟨rfl, ih.2⟩
  have heig : ∀ μ : ℂ, Module.End.HasEigenvalue f μ → ‖μ‖ < 1 := by
    intro μ hμ
    obtain ⟨a, ha⟩ := hμ.exists_hasEigenvector
    have he : f a = μ • a := ha.apply_eq_smul
    have htr : μ * a.trace = 0 := by
      have h1 := congrArg Matrix.trace he
      rwa [hf, LinearMap.sub_apply, trace_sub, trace_lightConeMap hU, htrP, sub_self,
        trace_smul, smul_eq_mul, eq_comm] at h1
    rcases mul_eq_zero.1 htr with h0 | h0
    · rw [h0, norm_zero]
      exact one_pos
    · rw [hf0 a h0] at he
      exact lt_of_le_of_ne (norm_le_one_of_lightConeMap_eq_smul hU ha.2 he)
        (h μ a ha.2 h0 he)
  obtain ⟨C, r, hC, hr0, hr1, hb⟩ := exists_norm_pow_apply_le f heig
  refine ⟨r, hr0, hr1, fun a b ha => ?_⟩
  have hbound : ∀ Z : Matrix α α ℂ, ‖(Z * b).trace‖ ≤ (∑ i, ∑ j, ‖b j i‖) * ‖Z‖ := by
    intro Z
    simp only [Matrix.trace, diag_apply, Matrix.mul_apply, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (Matrix.norm_apply_le_norm Z) (norm_nonneg _)
  refine ⟨(∑ i, ∑ j, ‖b j i‖) * (C * ‖a‖), fun t => ?_⟩
  rw [← (hpow a ha t).1]
  refine (hbound _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hb t a)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _)).trans_eq ?_
  ring

end PhysicsMath.QuantumMechanics.QuantumCircuits
