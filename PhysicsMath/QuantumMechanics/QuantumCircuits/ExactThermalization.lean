module

public import PhysicsMath.QuantumMechanics.QuantumCircuits.BellPairs
public import PhysicsMath.QuantumMechanics.QuantumCircuits.LightConeCorrelations

/-!
# Exact approach to equilibrium in dual-unitary circuits

A chain in a pure state in which neighbours form maximally entangled pairs evolves under a
brickwork circuit of dual-unitary gates. The first layer in time is staggered with respect to the
pairs. Then, at time `t`, **every interval of at most `2t` sites** (away from the ends of the chain)
**is exactly in the state of maximal entropy** `1/d^ℓ`, the state of infinite temperature: a closed
system in a pure state reaches equilibrium locally and exactly. Before that time the entanglement
grows at the largest rate that a circuit of this geometry allows: for the left part of `m` sites
`S = min (m, t + 1) · log d` (`EntanglementGrowth` bounds the growth by `2 log d` for every second
layer).

The initial state (`BellPairs`) and the gates are inputs that describe the system; no new
physical assumption is used.

## Main definitions
- `interval N u v`: the sites `u, …, v - 1`

## Main results
- `reducedMatrix_interval_eq`, `entanglementEntropy_interval_eq`: **an interval of `ℓ ≤ 2t` sites
  has the reduced state `1/d^ℓ` and the entropy `ℓ log d`**
- `entanglementEntropy_leftPart_eq`: `S = min (m, t + 1) log d` for the left part of the chain

The sites are `0, …, N - 1`; the layer `t - 1` of the circuit is the first in time and has the
parity `π + t - 1`, the pairs have the parity `π + t`.

## Not covered
Rényi entropies of other initial states (the solvable states of Piroli et al.), intervals that
touch an end of the chain, and the growth of the entropy of an interval before `t = ℓ/2`.

## References
- L. Piroli, B. Bertini, J. I. Cirac, T. Prosen, *Exact dynamics in dual-unitary quantum
  circuits*, Phys. Rev. B **101**, 094304 (2020)
- B. Bertini, P. Kos, T. Prosen, *Entanglement spreading in a minimal model of maximal many-body
  quantum chaos*, Phys. Rev. X **9**, 021033 (2019)
-/

@[expose] public section

open Matrix Finset Real
open scoped Kronecker

namespace PhysicsMath.QuantumMechanics.QuantumCircuits

open Foundations ManyBody Mathematics

variable {Λ α : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype α] [DecidableEq α]

/-! ### The chain -/

variable {N : ℕ}

variable (G : BrickGates α)

/-- The gates of the later layers. -/
def BrickGates.tail : BrickGates α := ⟨fun k => G.U (k + 1), fun k => G.U_mem (k + 1)⟩

private theorem brickwork_succ_eq_cons (p t : ℕ) :
    (brickwork G p (t + 1) : List (Gate (Fin N) α))
      = brickLayer G 0 p ++ brickwork G.tail (p + 1) t := by
  rw [brickwork, brickwork, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
  have h : ∀ k, (brickLayer G (k + 1) (p + (k + 1)) : List (Gate (Fin N) α))
      = brickLayer G.tail k (p + 1 + k) := fun k => by
    have e : p + (k + 1) = p + 1 + k := by omega
    rw [e]
    rfl
  simp only [Nat.succ_eq_add_one, h, Nat.add_zero]

/-- The sites `u, …, v - 1`. -/
def interval (N u v : ℕ) : Finset (Fin N) := {y | u ≤ y.val ∧ y.val < v}

@[simp] theorem mem_interval {u v : ℕ} {y : Fin N} :
    y ∈ interval N u v ↔ u ≤ y.val ∧ y.val < v := by
  simp [interval]

variable {G} [Nonempty α] (hG : ∀ k x, IsDualUnitary (G.U k x))
variable {χ : State (EuclideanSpace ℂ (Config fun _ : Fin N => α))}

include hG in
/-- An operator that ends on the right at `x`, the first leg of its first gate, with `tr_x O = 0`
has no mean value. -/
private theorem mean_eq_zero_right {r p t : ℕ} (hχ : IsBellPaired r χ) (hr : r % 2 = (p + t) % 2)
    (x : Fin N) (hx : x.val % 2 = p % 2) (ht : x.val + t + 1 < N) {Y : Finset (Fin N)}
    (hY : ∀ y ∈ Y, y.val ≤ x.val) {O : SiteOp (Fin N) α} (hO : IsSupportedOn Y O)
    (h0 : siteTrace x O = 0) :
    star ⇑χ.vec ⬝ᵥ (heisenberg (brickwork G p t) O *ᵥ ⇑χ.vec) = 0 := by
  have hray := isLightRay_right G p t x hx (by omega : x.val + t < N)
  have hO0 : IsSupportedOn ({y : Fin N | y.val ≤ x.val + 0} : Finset (Fin N)) O :=
    hO.mono fun y hy => mem_filter.2 ⟨mem_univ _, by simpa using hY y hy⟩
  have h1 := siteTrace_lightRay hray (fun k _ => hG _ _) hO0
  have e0 : (⟨min (x.val + 0) (N - 1), by omega⟩ : Fin N) = x :=
    Fin.ext (show min (x.val + 0) (N - 1) = x.val by omega)
  set z : Fin N := ⟨x.val + t, by omega⟩ with hz
  set w : Fin N := ⟨x.val + t + 1, ht⟩ with hw
  have et : (⟨min (x.val + t) (N - 1), by omega⟩ : Fin N) = z :=
    Fin.ext (show min (x.val + t) (N - 1) = x.val + t by omega)
  rw [e0, et, h0, ← zero_smul ℂ (1 : SiteOp (Fin N) α), heisenberg_smul_one, zero_smul] at h1
  have hsupp := hray.isSupportedOn hO0
  refine dotProduct_eq_zero_of_bellPair (z := z) (w := w) (by simp [hz, hw, Fin.ext_iff])
    (hχ.pair z w (show (x.val + t) % 2 = r % 2 by omega) rfl)
    (commute_onSite_of_notMem hsupp ?_) h1
  simp [hw]

include hG in
/-- The mirror image: an operator that ends on the left at `x`, the second leg of its first gate,
with `tr_x O = 0` has no mean value. -/
private theorem mean_eq_zero_left {r p t : ℕ} (hχ : IsBellPaired r χ) (hr : r % 2 = (p + t) % 2)
    (x : Fin N) (hx : x.val % 2 = (p + 1) % 2) (ht : t + 1 ≤ x.val) {Y : Finset (Fin N)}
    (hY : ∀ y ∈ Y, x.val ≤ y.val) {O : SiteOp (Fin N) α} (hO : IsSupportedOn Y O)
    (h0 : siteTrace x O = 0) :
    star ⇑χ.vec ⬝ᵥ (heisenberg (brickwork G p t) O *ᵥ ⇑χ.vec) = 0 := by
  have hray := isLightRay_left G p t x hx (by omega : t ≤ x.val)
  have hO0 : IsSupportedOn ({y : Fin N | x.val - 0 ≤ y.val} : Finset (Fin N)) O :=
    hO.mono fun y hy => mem_filter.2 ⟨mem_univ _, by simpa using hY y hy⟩
  have h1 := siteTrace_lightRay hray (fun k _ => isDualUnitary_swapLegs (hG _ _)) hO0
  have e0 : (⟨x.val - 0, by omega⟩ : Fin N) = x := Fin.ext (Nat.sub_zero _)
  set z : Fin N := ⟨x.val - t, by omega⟩ with hz
  set w : Fin N := ⟨x.val - t - 1, by omega⟩ with hw
  rw [e0, h0, ← zero_smul ℂ (1 : SiteOp (Fin N) α), heisenberg_smul_one, zero_smul] at h1
  have hsupp := hray.isSupportedOn hO0
  refine dotProduct_eq_zero_of_bellPair (z := z) (w := w)
    (by simp only [hz, hw, ne_eq, Fin.ext_iff]; omega)
    (hχ.pair w z (show (x.val - t - 1) % 2 = r % 2 by omega)
      (show x.val - t = x.val - t - 1 + 1 by omega)).symm
    (commute_onSite_of_notMem hsupp ?_) h1
  simp only [mem_filter, mem_univ, true_and, hw]
  omega

/-- Splitting off the part of `O` that is traceless on the site `x`: to show that `⟨O⟩ = 0` for
all traceless `O` on `X` it suffices to treat those with `tr_x O = 0`, if the claim holds for
`X` without `x`. -/
private theorem forall_mean_eq_zero_of_erase {f : SiteOp (Fin N) α →ₗ[ℂ] ℂ} {X : Finset (Fin N)}
    {x : Fin N} (hx : x ∈ X)
    (h1 : ∀ O : SiteOp (Fin N) α, IsSupportedOn X O → siteTrace x O = 0 → f O = 0)
    (h2 : ∀ O : SiteOp (Fin N) α, IsSupportedOn (X.erase x) O → O.trace = 0 → f O = 0)
    (O : SiteOp (Fin N) α) (hO : IsSupportedOn X O) (htr : O.trace = 0) : f O = 0 := by
  set c : ℂ := (Fintype.card α : ℂ)⁻¹ with hc
  have hd : (Fintype.card α : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  set P := c • siteTrace x O with hP
  have hPs : IsSupportedOn (X.erase x) P := (isSupportedOn_siteTrace hx hO).smul c
  have hPtr : P.trace = 0 := by
    rw [hP, trace_smul, trace_siteTrace, htr, mul_zero, smul_zero]
  have hPx : siteTrace x P = siteTrace x O := by
    rw [siteTrace_of_commute (commute_onSite_of_notMem hPs (notMem_erase _ _)), hP, smul_smul,
      hc, mul_inv_cancel₀ hd, one_smul]
  have hsub : siteTrace x (O - P) = 0 := by
    have h : siteTrace x (O - P) = siteTrace x O - siteTrace x P := by
      have e : O - P = O + (-1 : ℂ) • P := by module
      rw [e, siteTrace_add, siteTrace_smul]
      module
    rw [h, hPx, sub_self]
  have hOP : IsSupportedOn X (O - P) := by
    have e : O - P = O + (-1 : ℂ) • P := by module
    rw [e]
    exact hO.add ((hPs.mono (erase_subset _ _)).smul _)
  have h3 := h1 (O - P) hOP hsub
  rw [map_sub, h2 P hPs hPtr, sub_zero] at h3
  exact h3

include hG in
/-- **Every traceless operator of an interval of at most `2t` sites has the mean value zero** at
time `t`. -/
theorem dotProduct_heisenberg_interval_eq_zero {r p t u v : ℕ} (hχ : IsBellPaired r χ)
    (hr : r % 2 = (p + t) % 2) (hl : v ≤ u + 2 * t) (hu : t + 1 ≤ u) (hv : v + t < N)
    {O : SiteOp (Fin N) α} (hO : IsSupportedOn (interval N u v) O) (htr : O.trace = 0) :
    star ⇑χ.vec ⬝ᵥ (heisenberg (brickwork G p t) O *ᵥ ⇑χ.vec) = 0 := by
  induction t generalizing G p u v O with
  | zero =>
    have h : interval N u v = ∅ := by
      refine eq_empty_of_forall_notMem fun y hy => ?_
      rw [mem_interval] at hy
      omega
    rw [h] at hO
    rw [eq_zero_of_isSupportedOn_empty hO htr, brickwork_zero, heisenberg_nil, zero_mulVec,
      dotProduct_zero]
  | succ t ih =>
    induction hn : v - u using Nat.strong_induction_on generalizing u v O with
    | _ n ihn =>
      rcases le_or_gt v u with huv | huv
      · have h : interval N u v = ∅ := by
          refine eq_empty_of_forall_notMem fun y hy => ?_
          rw [mem_interval] at hy
          omega
        rw [h] at hO
        rw [eq_zero_of_isSupportedOn_empty hO htr, ← zero_smul ℂ (1 : SiteOp (Fin N) α),
          heisenberg_smul_one, zero_smul, zero_mulVec, dotProduct_zero]
      have hx : v - 1 < N := by omega
      have hy : u < N := by omega
      set x : Fin N := ⟨v - 1, hx⟩ with hxdef
      set y : Fin N := ⟨u, hy⟩ with hydef
      have hxI : x ∈ interval N u v := by
        rw [mem_interval]
        exact ⟨show u ≤ v - 1 by omega, show v - 1 < v by omega⟩
      have hyI : y ∈ interval N u v := by
        rw [mem_interval]
        exact ⟨le_rfl, huv⟩
      have ex : (interval N u v).erase x = interval N u (v - 1) := by
        ext z
        simp only [mem_erase, mem_interval, hxdef, ne_eq, Fin.ext_iff]
        omega
      have ey : (interval N u v).erase y = interval N (u + 1) v := by
        ext z
        simp only [mem_erase, mem_interval, hydef, ne_eq, Fin.ext_iff]
        omega
      -- the mean value as a linear functional
      let f : (ρ : ℕ) → (H : BrickGates α) → (s : ℕ) → SiteOp (Fin N) α →ₗ[ℂ] ℂ :=
        fun ρ H s =>
          { toFun := fun A => star ⇑χ.vec ⬝ᵥ (heisenberg (brickwork H ρ s) A *ᵥ ⇑χ.vec)
            map_add' := fun A B => by
              simp only [heisenberg_eq, mul_add, add_mul, add_mulVec, dotProduct_add]
            map_smul' := fun c A => by
              simp only [heisenberg_eq, Matrix.mul_smul, Matrix.smul_mul, smul_mulVec,
                dotProduct_smul, RingHom.id_apply] }
      by_cases h1 : (v - 1) % 2 = p % 2
      · refine forall_mean_eq_zero_of_erase (f := f p G (t + 1)) hxI (fun A hA h0 => ?_)
          (fun A hA hA0 => ?_) O hO htr
        · exact mean_eq_zero_right hG hχ hr x h1 (show v - 1 + (t + 1) + 1 < N by omega)
            (fun z hz => by
              rw [mem_interval] at hz
              exact show z.val ≤ v - 1 by omega) hA h0
        · rw [ex] at hA
          exact ihn (v - 1 - u) (by omega) (by omega) hu (by omega) hA hA0 rfl
      by_cases h2 : u % 2 = (p + 1) % 2
      · refine forall_mean_eq_zero_of_erase (f := f p G (t + 1)) hyI (fun A hA h0 => ?_)
          (fun A hA hA0 => ?_) O hO htr
        · exact mean_eq_zero_left hG hχ hr y h2 hu
            (fun z hz => by
              rw [mem_interval] at hz
              exact hz.1) hA h0
        · rw [ey] at hA
          exact ihn (v - (u + 1)) (by omega) (by omega) (by omega) hv hA hA0 rfl
      -- the interval fits the first layer: apply it, and peel both ends
      have hlayer : IsSupportedOn (interval N u v) (heisenberg (brickLayer G 0 p) O) := by
        refine isSupportedOn_heisenberg_layer (isLayer_brickLayer G _ _) hO subset_rfl
          fun g hg hd z hz => ?_
        obtain ⟨w, hw, hwπ, rfl⟩ := (mem_brickLayer G).1 hg
        obtain ⟨z', hz', h⟩ := Finset.not_disjoint_iff.1 hd
        rw [mem_sites_gate] at hz hz'
        rw [mem_interval] at h ⊢
        omega
      have hsplit : heisenberg (brickwork G p (t + 1)) O
          = heisenberg (brickwork G.tail (p + 1) t) (heisenberg (brickLayer G 0 p) O) := by
        rw [brickwork_succ_eq_cons, heisenberg_append]
      rw [hsplit]
      have htr' : (heisenberg (brickLayer G 0 p) O).trace = 0 := by rw [trace_heisenberg, htr]
      have hG' : ∀ k x, IsDualUnitary (G.tail.U k x) := fun k x => hG _ _
      have hr' : r % 2 = (p + 1 + t) % 2 := by omega
      have ex' : (interval N u (v - 1)).erase y = interval N (u + 1) (v - 1) := by
        ext z
        simp only [mem_erase, mem_interval, hydef, ne_eq, Fin.ext_iff]
        omega
      refine forall_mean_eq_zero_of_erase (f := f (p + 1) G.tail t) hxI (fun A hA h0 => ?_)
        (fun A hA hA0 => ?_) _ hlayer htr'
      · exact mean_eq_zero_right hG' hχ hr' x (show (v - 1) % 2 = (p + 1) % 2 by omega)
          (show v - 1 + t + 1 < N by omega)
          (fun z hz => by
            rw [mem_interval] at hz
            exact show z.val ≤ v - 1 by omega) hA h0
      · rw [ex] at hA
        have hyI' : y ∈ interval N u (v - 1) := by
          rw [mem_interval]
          exact ⟨le_rfl, show u < v - 1 by omega⟩
        refine forall_mean_eq_zero_of_erase (f := f (p + 1) G.tail t) hyI' (fun B hB h0 => ?_)
          (fun B hB hB0 => ?_) A hA hA0
        · exact mean_eq_zero_left hG' hχ hr' y (show u % 2 = (p + 1 + 1) % 2 by omega)
            (show t + 1 ≤ u by omega)
            (fun z hz => by
              rw [mem_interval] at hz
              exact hz.1) hB h0
        · rw [ex'] at hB
          exact ih (G := G.tail) hG' hr' (by omega) (by omega) (by omega) hB hB0

include hG in
private theorem interval_forall {r p t u v : ℕ} (hχ : IsBellPaired r χ)
    (hr : r % 2 = (p + t) % 2) (hl : v ≤ u + 2 * t) (hu : t + 1 ≤ u) (hv : v + t < N)
    (m : Matrix (Inside (fun _ : Fin N => α) (interval N u v))
      (Inside (fun _ : Fin N => α) (interval N u v)) ℂ) (hm : m.trace = 0) :
    star ⇑(applyCircuit (brickwork G p t) χ).vec
      ⬝ᵥ (onSites (Q := fun _ : Fin N => α) (interval N u v) m
        *ᵥ ⇑(applyCircuit (brickwork G p t) χ).vec) = 0 := by
  rw [dotProduct_applyCircuit]
  exact dotProduct_heisenberg_interval_eq_zero hG hχ hr hl hu hv (isSupportedOn_onSites m)
    (by rw [trace_onSites, hm, zero_mul])

include hG in
/-- **Local equilibrium, exactly**: at time `t` the reduced state of an interval of at most `2t`
sites is `1/d^ℓ`. -/
theorem reducedMatrix_interval_eq {r p t u v : ℕ} (hχ : IsBellPaired r χ)
    (hr : r % 2 = (p + t) % 2) (hl : v ≤ u + 2 * t) (hu : t + 1 ≤ u) (hv : v + t < N) :
    reducedMatrix (Q := fun _ : Fin N => α) ⇑(applyCircuit (brickwork G p t) χ).vec
        (interval N u v)
      = (Fintype.card (Inside (fun _ : Fin N => α) (interval N u v)) : ℂ)⁻¹ • 1 :=
  reducedMatrix_eq_of_forall _ _ fun m hm => interval_forall hG hχ hr hl hu hv m hm

include hG in
/-- The entropy of such an interval is the largest possible one, `ℓ log d`. -/
theorem entanglementEntropy_interval_eq {r p t u v : ℕ} (hχ : IsBellPaired r χ)
    (hr : r % 2 = (p + t) % 2) (hl : v ≤ u + 2 * t) (hu : t + 1 ≤ u) (hv : v + t < N) :
    entanglementEntropy (applyCircuit (brickwork G p t) χ) (interval N u v)
      = (interval N u v).card * log (Fintype.card α) :=
  entanglementEntropy_eq_of_forall _ _ fun m hm => interval_forall hG hχ hr hl hu hv m hm

/-! ### The growth of the entropy of the left part -/

private theorem entanglementEntropy_leftPart_zero
    (ψ : State (EuclideanSpace ℂ (Config fun _ : Fin N => α))) :
    entanglementEntropy ψ (leftPart N 0) = 0 := by
  have h : leftPart N 0 = ∅ := by
    ext y
    simp
  rw [h, entanglementEntropy_eq_of_forall ψ ∅ fun m hm => ?_, card_empty, Nat.cast_zero, zero_mul]
  have h0 : onSites (Q := fun _ : Fin N => α) ∅ m = 0 :=
    eq_zero_of_isSupportedOn_empty (isSupportedOn_onSites m) (by rw [trace_onSites, hm, zero_mul])
  rw [h0, zero_mulVec, dotProduct_zero]

omit [Nonempty α] in
private theorem siteTrace_onSites_insert {x : Fin N} {X : Finset (Fin N)} (hx : x ∉ X)
    (M : Matrix (Inside (fun _ : Fin N => α) X × α) (Inside (fun _ : Fin N => α) X × α) ℂ) :
    siteTrace x (onSites (Q := fun _ : Fin N => α) (insert x X)
        (M.submatrix (siteSplit hx) (siteSplit hx)))
      = onSites X (traceSnd M) := by
  have hM : M = ∑ p, ∑ q, M p q • (single p.1 q.1 (1 : ℂ) ⊗ₖ single p.2 q.2 (1 : ℂ)) := by
    conv_lhs => rw [matrix_eq_sum_single M]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [single_kronecker_single, mul_one, smul_single, smul_eq_mul, mul_one]
  have key : ∀ (a : Matrix (Inside (fun _ : Fin N => α) X) (Inside (fun _ : Fin N => α) X) ℂ)
      (b : Matrix α α ℂ),
      siteTrace x (onSites (Q := fun _ : Fin N => α) (insert x X)
          ((a ⊗ₖ b).submatrix (siteSplit hx) (siteSplit hx)))
        = onSites X (traceSnd (a ⊗ₖ b)) := fun a b => by
    rw [onSites_insert_kronecker, siteTrace_mul_of_commute_left
      (commute_onSite_of_notMem (isSupportedOn_onSites a) hx), siteTrace_onSite,
      traceSnd_kronecker, map_smul, Matrix.mul_smul, Matrix.mul_one]
  set L : Matrix (Inside (fun _ : Fin N => α) X × α) (Inside (fun _ : Fin N => α) X × α) ℂ
      →ₗ[ℂ] SiteOp (Fin N) α :=
    { toFun := fun M => siteTrace x (onSites (Q := fun _ : Fin N => α) (insert x X)
        (M.submatrix (siteSplit hx) (siteSplit hx))) - onSites X (traceSnd M)
      map_add' := fun A B => by
        have h2 : (A + B).submatrix (siteSplit hx) (siteSplit hx)
            = A.submatrix (siteSplit hx) (siteSplit hx)
              + B.submatrix (siteSplit hx) (siteSplit hx) := rfl
        rw [traceSnd_add, h2, map_add, map_add, siteTrace_add]
        abel
      map_smul' := fun c A => by
        have h2 : (c • A).submatrix (siteSplit hx) (siteSplit hx)
            = c • A.submatrix (siteSplit hx) (siteSplit hx) := rfl
        rw [traceSnd_smul, h2, map_smul, map_smul, siteTrace_smul, RingHom.id_apply, smul_sub] }
  have hL : L M = 0 := by
    rw [hM]
    simp only [map_sum, map_smul]
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    rw [show L (single p.1 q.1 (1 : ℂ) ⊗ₖ single p.2 q.2 (1 : ℂ)) = 0 from
      sub_eq_zero.2 (key _ _), smul_zero]
  exact sub_eq_zero.1 hL

/-- **The entropy grows at the largest rate**: for a cut that is crossed by a gate of the last
layer, `S = min (m, t + 1) · log d`. -/
theorem entanglementEntropy_leftPart_eq {r p t m : ℕ} (hG : ∀ k x, IsDualUnitary (G.U k x))
    (hχ : IsBellPaired r χ) (hr : r % 2 = (p + t) % 2) (hm : (m + 1) % 2 = p % 2)
    (hN : m + t < N) :
    entanglementEntropy (applyCircuit (brickwork G p t) χ) (leftPart N m)
      = (min m (t + 1) : ℕ) * log (Fintype.card α) := by
  induction t generalizing G p m with
  | zero =>
    rcases m with - | m
    · rw [entanglementEntropy_leftPart_zero, Nat.zero_min, Nat.cast_zero, zero_mul]
    have hx : m < N := by omega
    set x : Fin N := ⟨m, hx⟩ with hxdef
    have hxX : x ∉ leftPart N m := by simp [hxdef]
    have hins : leftPart N (m + 1) = insert x (leftPart N m) := by
      ext y
      simp only [mem_leftPart, mem_insert, hxdef, Fin.ext_iff]
      omega
    have hmin : min (m + 1) (0 + 1) = 1 := by omega
    rw [brickwork_zero, applyCircuit_nil, hins, hmin, Nat.cast_one, one_mul,
      entanglementEntropy_insert_of_forall χ hxX fun M hM => ?_,
      hχ.unentangled m (by omega), zero_add]
    have h := mean_eq_zero_right hG hχ hr x (show m % 2 = p % 2 by omega)
      (show m + 0 + 1 < N by omega) (Y := leftPart N (m + 1))
      (fun y hy => by
        rw [mem_leftPart] at hy
        exact show y.val ≤ m by omega)
      (O := onSites (insert x (leftPart N m)) (M.submatrix (siteSplit hxX) (siteSplit hxX)))
      (by rw [hins]; exact isSupportedOn_onSites _)
      (by rw [siteTrace_onSites_insert, hM, map_zero])
    exact h
  | succ t ih =>
    rcases m with - | m
    · rw [entanglementEntropy_leftPart_zero, Nat.zero_min, Nat.cast_zero, zero_mul]
    have hx : m < N := by omega
    set x : Fin N := ⟨m, hx⟩ with hxdef
    have hxX : x ∉ leftPart N m := by simp [hxdef]
    have hins : leftPart N (m + 1) = insert x (leftPart N m) := by
      ext y
      simp only [mem_leftPart, mem_insert, hxdef, Fin.ext_iff]
      omega
    have hmin : min (m + 1) (t + 1 + 1) = min m (t + 1) + 1 := by omega
    rw [hins, entanglementEntropy_insert_of_forall _ hxX fun M hM => ?_]
    swap
    · rw [dotProduct_applyCircuit]
      refine mean_eq_zero_right hG hχ hr x (show m % 2 = p % 2 by omega)
        (show m + (t + 1) + 1 < N by omega) (Y := leftPart N (m + 1))
        (fun y hy => by
          rw [mem_leftPart] at hy
          exact show y.val ≤ m by omega) (by rw [hins]; exact isSupportedOn_onSites _)
        (by rw [siteTrace_onSites_insert, hM, map_zero])
    have hlayer : entanglementEntropy (applyCircuit (brickwork G p (t + 1)) χ) (leftPart N m)
        = entanglementEntropy (applyCircuit (brickwork G.tail (p + 1) t) χ) (leftPart N m) := by
      rw [brickwork_succ_eq_cons, applyCircuit_append]
      refine entanglementEntropy_applyCircuit_of_not_crosses _ fun g hg => ?_
      obtain ⟨w, hw, hwπ, rfl⟩ := (mem_brickLayer G).1 hg
      rw [crosses_leftPart_iff]
      omega
    have hind := ih (G := G.tail) (p := p + 1) (m := m) (fun k x => hG _ _) (by omega) (by omega)
      (by omega)
    rw [hlayer, hind, hmin]
    push_cast
    ring

end PhysicsMath.QuantumMechanics.QuantumCircuits
