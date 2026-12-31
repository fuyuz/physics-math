module

public import Mathlib.Tactic.Ring
public import PhysicsMath.ParticlePhysics.Anomalies.Examples.StandardModel

/-!
# Which operators can violate baryon number

An operator built from the fields of one generation of the Standard Model is described by the
numbers of its factors: the left-handed fermions `q`, `u^c`, `d^c`, `l`, `e^c` and their
conjugates, Higgs fields `H`, `H†`, covariant derivatives and field strengths of spin `(1, 0)` and
`(0, 1)`. Invariance under the gauge group and the Lorentz group requires hypercharge zero, a
triality of colour zero, an even number of weak doublets, and an even number of spinor indices of
each kind. **These conditions are necessary, not sufficient**: a content that satisfies them need
not give an operator that is invariant and does not vanish.

From them alone: the dimension `d` of an invariant content is an integer, `ΔB - ΔL` is even, and
`(ΔB - ΔL)/2 ≡ d (mod 2)` (Kobach). Hence at dimension five the only contents are `l l H H` and its
conjugate (**Weinberg's operator**, `ΔL = ±2`), and at dimension six **every operator conserves
`B - L`** (Weinberg; Wilczek and Zee): through them a proton, `B - L = 1`, can only decay into final
states with `B - L = 1`, as with an antilepton.

No violation of baryon number has been observed.

## Physical assumptions
The **field content** of the Standard Model with one generation and one Higgs doublet, with the
hypercharges `standardModel`, the weights `3/2`, `1`, `1`, `2` of the dimension, and the gauge and
Lorentz transformations of the fields are inputs.

## Main definitions
- `OperatorContent`, with `dimension`, `hypercharge`, `baryonNumber`, `leptonNumber`
- `OperatorContent.IsInvariant`

## Main results
- `OperatorContent.IsInvariant.half_baryon_sub_lepton`: `(ΔB - ΔL)/2 ≡ d (mod 2)`
- `OperatorContent.IsInvariant.eq_weinberg_of_dimension_five`
- `OperatorContent.IsInvariant.baryon_eq_lepton_of_dimension_six`
- `qqql_isInvariant`: a content of dimension six with `ΔB = ΔL = 1`

## Not covered
Which contents give operators that do not vanish, their number and their coefficients; several
generations (the numbers count fields of all flavours alike, so the results hold for them too, but
nothing is said on flavour); right-handed neutrinos; the rates of decays.

## References
- S. Weinberg, *Baryon- and Lepton-Nonconserving Processes*, Phys. Rev. Lett. **43**, 1566 (1979),
  doi 10.1103/PhysRevLett.43.1566
- F. Wilczek, A. Zee, *Operator Analysis of Nucleon Decay*, Phys. Rev. Lett. **43**, 1571 (1979),
  doi 10.1103/PhysRevLett.43.1571
- A. Kobach, *Baryon number, lepton number, and operator dimension in the Standard Model*,
  Phys. Lett. B **758**, 455 (2016), doi 10.1016/j.physletb.2016.05.050
-/

@[expose] public section

open PhysicsMath.ParticlePhysics.Anomalies.Examples

namespace PhysicsMath.ParticlePhysics.BaryonNumber

/-- The numbers of the factors of an operator. -/
structure OperatorContent where
  /-- Left-handed quark doublets `q`. -/
  q : ℕ := 0
  /-- Fields `u^c`. -/
  uc : ℕ := 0
  /-- Fields `d^c`. -/
  dc : ℕ := 0
  /-- Left-handed lepton doublets `l`. -/
  l : ℕ := 0
  /-- Fields `e^c`. -/
  ec : ℕ := 0
  /-- Conjugates `q†`. -/
  qbar : ℕ := 0
  /-- Conjugates of `u^c`. -/
  ucbar : ℕ := 0
  /-- Conjugates of `d^c`. -/
  dcbar : ℕ := 0
  /-- Conjugates `l†`. -/
  lbar : ℕ := 0
  /-- Conjugates of `e^c`. -/
  ecbar : ℕ := 0
  /-- Higgs doublets `H`. -/
  higgs : ℕ := 0
  /-- Conjugates `H†`. -/
  higgsbar : ℕ := 0
  /-- Covariant derivatives. -/
  deriv : ℕ := 0
  /-- Field strengths of Lorentz spin `(1, 0)`. -/
  fieldL : ℕ := 0
  /-- Field strengths of Lorentz spin `(0, 1)`. -/
  fieldR : ℕ := 0

namespace OperatorContent

variable (O : OperatorContent)

/-- The number of left-handed spinor fields. -/
def leftFermions : ℕ := O.q + O.uc + O.dc + O.l + O.ec

/-- The number of their conjugates, which are right-handed. -/
def rightFermions : ℕ := O.qbar + O.ucbar + O.dcbar + O.lbar + O.ecbar

/-- The mass dimension: `3/2` for a fermion, `1` for a scalar and a derivative, `2` for a field
strength. -/
def dimension : ℚ :=
  3 / 2 * (O.leftFermions + O.rightFermions) + O.higgs + O.higgsbar + O.deriv
    + 2 * (O.fieldL + O.fieldR)

/-- The hypercharge, with that of the Higgs doublet `1/2`. -/
noncomputable def hypercharge : ℝ :=
  standardModel.q * (O.q - O.qbar) + standardModel.u * (O.uc - O.ucbar)
    + standardModel.d * (O.dc - O.dcbar) + standardModel.l * (O.l - O.lbar)
    + standardModel.e * (O.ec - O.ecbar) + 1 / 2 * (O.higgs - O.higgsbar)

/-- The number of colour triplets minus the number of antitriplets. -/
def triality : ℤ := (O.q + O.ucbar + O.dcbar : ℤ) - (O.qbar + O.uc + O.dc)

/-- The number of weak doublets. -/
def doublets : ℕ := O.q + O.qbar + O.l + O.lbar + O.higgs + O.higgsbar

/-- The necessary conditions for invariance under the gauge group and the Lorentz group. -/
structure IsInvariant (O : OperatorContent) : Prop where
  /-- The hypercharge vanishes. -/
  hypercharge_eq : O.hypercharge = 0
  /-- The triality of colour vanishes. -/
  triality_dvd : 3 ∣ O.triality
  /-- The number of weak doublets is even. -/
  doublets_even : 2 ∣ O.doublets
  /-- The number of left-handed spinor indices is even. -/
  left_even : 2 ∣ O.leftFermions + O.deriv + 2 * O.fieldL
  /-- The number of right-handed spinor indices is even. -/
  right_even : 2 ∣ O.rightFermions + O.deriv + 2 * O.fieldR

/-- The change `ΔB` of baryon number: a quark has `1/3`, an antiquark `-1/3`. -/
def baryonNumber : ℚ := ((O.q - O.qbar : ℚ) - (O.uc - O.ucbar) - (O.dc - O.dcbar)) / 3

/-- The change `ΔL` of lepton number. -/
def leptonNumber : ℚ := (O.l - O.lbar : ℚ) - (O.ec - O.ecbar)

variable {O}

/-- Hypercharge zero, multiplied by six. -/
theorem IsInvariant.six_hypercharge (h : O.IsInvariant) :
    ((O.q : ℤ) - O.qbar) - 4 * ((O.uc : ℤ) - O.ucbar) + 2 * ((O.dc : ℤ) - O.dcbar)
      - 3 * ((O.l : ℤ) - O.lbar) + 6 * ((O.ec : ℤ) - O.ecbar)
      + 3 * ((O.higgs : ℤ) - O.higgsbar) = 0 := by
  have h6 := h.hypercharge_eq
  simp only [hypercharge, standardModel] at h6
  rify
  linear_combination 6 * h6

/-- The arithmetic of Kobach's theorem. Here `a, u, v, l, e, h` are the numbers of `q`, `u^c`,
`d^c`, `l`, `e^c`, `H` minus those of their conjugates, `s` is the number of left-handed fermions
and `2n` that of all fermions. -/
private theorem parity_of_charges {a u v l e h t n s D H : ℤ}
    (hY : a - 4 * u + 2 * v - 3 * l + 6 * e + 3 * h = 0) (ht : a - u - v = 3 * t)
    (hw : 2 ∣ a + l + h) (hs : a + u + v + l + e = 2 * s - 2 * n) (hD : 2 ∣ s + D)
    (hH : 2 ∣ H - h) : ∃ k, t - (l - e) = 2 * k ∧ 2 ∣ k - (3 * n + H + D) := by
  have h2 : 2 ∣ t - (l - e) := by omega
  obtain ⟨k, hk⟩ := h2
  exact ⟨k, hk, by omega⟩

/-- The differences `ΔB` and `ΔL` in terms of the triality. -/
private theorem baryon_sub_lepton_eq {t : ℤ} (ht : O.triality = 3 * t) :
    O.baryonNumber - O.leptonNumber
      = (t - (((O.l : ℤ) - O.lbar) - ((O.ec : ℤ) - O.ecbar)) : ℤ) := by
  have htQ : (O.q + O.ucbar + O.dcbar : ℚ) - (O.qbar + O.uc + O.dc) = 3 * t := by
    rw [triality] at ht
    exact_mod_cast ht
  rw [baryonNumber, leptonNumber]
  push_cast
  linear_combination 1 / 3 * htQ

/-- **Kobach's theorem**: the dimension `d` of an invariant content is an integer, `ΔB - ΔL` is
twice an integer, and `(ΔB - ΔL)/2 ≡ d` modulo `2`. -/
theorem IsInvariant.half_baryon_sub_lepton (h : O.IsInvariant) :
    ∃ d k : ℤ, O.dimension = d ∧ O.baryonNumber - O.leptonNumber = 2 * k ∧ 2 ∣ k - d := by
  obtain ⟨t, ht⟩ := h.triality_dvd
  have hN : 2 ∣ (O.leftFermions : ℤ) + O.rightFermions := by
    have ha := h.left_even
    have hb := h.right_even
    omega
  obtain ⟨n, hn⟩ := hN
  have hs : ((O.q : ℤ) - O.qbar) + ((O.uc : ℤ) - O.ucbar) + ((O.dc : ℤ) - O.dcbar)
      + ((O.l : ℤ) - O.lbar) + ((O.ec : ℤ) - O.ecbar) = 2 * (O.leftFermions : ℤ) - 2 * n := by
    simp only [leftFermions, rightFermions] at hn ⊢
    push_cast at hn ⊢
    linear_combination -hn
  have hw : (2 : ℤ) ∣ ((O.q : ℤ) - O.qbar) + ((O.l : ℤ) - O.lbar)
      + ((O.higgs : ℤ) - O.higgsbar) := by
    have := h.doublets_even
    rw [doublets] at this
    omega
  obtain ⟨k, hk, hk2⟩ := parity_of_charges (D := O.deriv) (H := O.higgs + O.higgsbar)
    h.six_hypercharge (t := t) (by rw [triality] at ht; linear_combination ht) hw hs
    (by have := h.left_even; omega) (by omega)
  refine ⟨3 * n + (O.higgs + O.higgsbar) + O.deriv + 2 * (O.fieldL + O.fieldR), k, ?_, ?_,
    by omega⟩
  · have hnQ : (O.leftFermions : ℚ) + O.rightFermions = 2 * n := by exact_mod_cast hn
    rw [dimension, hnQ]
    push_cast
    ring
  · rw [baryon_sub_lepton_eq ht, hk]
    push_cast
    ring

/-- Weinberg's content `l l H H`. -/
def weinberg : OperatorContent := { l := 2, higgs := 2 }

/-- The conjugate content `l† l† H† H†`. -/
def weinbergBar : OperatorContent := { lbar := 2, higgsbar := 2 }

private theorem dimension_eq_natCast {n : ℕ} (h : O.dimension = n) :
    3 * (O.leftFermions + O.rightFermions)
      + 2 * (O.higgs + O.higgsbar + O.deriv + 2 * (O.fieldL + O.fieldR)) = 2 * n := by
  rw [dimension] at h
  have h2 : (3 * (O.leftFermions + O.rightFermions : ℚ)
      + 2 * (O.higgs + O.higgsbar + O.deriv + 2 * (O.fieldL + O.fieldR))) = 2 * n := by
    linear_combination 2 * h
  exact_mod_cast h2

/-- For an invariant content of integer dimension `n`: `ΔB - ΔL = 2k` with `k ≡ n`, written with
the triality `3t`. -/
private theorem IsInvariant.exists_triality_parity (h : O.IsInvariant) {n : ℕ}
    (hd : O.dimension = n) : ∃ t k : ℤ, O.triality = 3 * t
      ∧ t - (((O.l : ℤ) - O.lbar) - ((O.ec : ℤ) - O.ecbar)) = 2 * k ∧ 2 ∣ k - (n : ℤ) := by
  obtain ⟨t, ht⟩ := h.triality_dvd
  obtain ⟨d, k, hd', hk, hkd⟩ := h.half_baryon_sub_lepton
  have hdn : d = n := by exact_mod_cast hd'.symm.trans hd
  rw [baryon_sub_lepton_eq ht] at hk
  exact ⟨t, k, ht, by exact_mod_cast hk, hdn ▸ hkd⟩

/-- The numbers of quarks `Q` and of leptons `L`, with the bounds on their contributions. -/
private theorem exists_counts (O : OperatorContent) {t : ℤ} (ht : O.triality = 3 * t) :
    ∃ Q L : ℕ, Q = O.q + O.uc + O.dc + (O.qbar + O.ucbar + O.dcbar)
      ∧ L = O.l + O.ec + (O.lbar + O.ecbar)
      ∧ Q + L = O.leftFermions + O.rightFermions ∧ (3 * t).natAbs ≤ Q
      ∧ (((O.l : ℤ) - O.lbar) - ((O.ec : ℤ) - O.ecbar)).natAbs ≤ L := by
  refine ⟨_, _, rfl, rfl, ?_, ?_, by omega⟩
  · simp only [leftFermions, rightFermions]
    ring
  · rw [← ht, triality]
    omega

/-- Counting at dimension five: two leptons, no quarks, and two more units of dimension. -/
private theorem counts_five {Q L R : ℕ} {t x k : ℤ} (hd : 3 * (Q + L) + 2 * R = 10)
    (heven : 2 ∣ Q + L) (hQ : (3 * t).natAbs ≤ Q) (hL : x.natAbs ≤ L) (hk : t - x = 2 * k)
    (hodd : 2 ∣ k - 5) : Q = 0 ∧ L = 2 ∧ R = 2 ∧ t = 0 := by
  omega

/-- Counting at dimension six: `ΔB ≠ ΔL` would need four leptons and nothing else. -/
private theorem counts_six {Q L R : ℕ} {t x k : ℤ} (hd : 3 * (Q + L) + 2 * R = 12)
    (heven : 2 ∣ Q + L) (hQ : (3 * t).natAbs ≤ Q) (hL : x.natAbs ≤ L) (hk : t - x = 2 * k)
    (hk2 : 2 ∣ k - 6) (hk0 : k ≠ 0) : Q = 0 ∧ L = 4 ∧ R = 0 ∧ t = 0 := by
  omega

private theorem IsInvariant.two_dvd_fermions (h : O.IsInvariant) :
    2 ∣ O.leftFermions + O.rightFermions := by
  have ha := h.left_even
  have hb := h.right_even
  omega

/-- Two leptons and no quarks at dimension five: the two signs of `ΔL`. -/
private theorem weinberg_arithmetic {l ec lb ecb hg hgb D XL XR : ℕ} {k : ℤ}
    (hlep : l + ec + (lb + ecb) = 2) (hR : hg + hgb + D + 2 * (XL + XR) = 2)
    (hk : -(((l : ℤ) - lb) - ((ec : ℤ) - ecb)) = 2 * k) (hodd : 2 ∣ k - 5)
    (hY : -(3 * ((l : ℤ) - lb)) + 6 * ((ec : ℤ) - ecb) + 3 * ((hg : ℤ) - hgb) = 0) :
    (l = 2 ∧ ec = 0 ∧ lb = 0 ∧ ecb = 0 ∧ hg = 2 ∧ hgb = 0 ∧ D = 0 ∧ XL = 0 ∧ XR = 0)
      ∨ (l = 0 ∧ ec = 0 ∧ lb = 2 ∧ ecb = 0 ∧ hg = 0 ∧ hgb = 2 ∧ D = 0 ∧ XL = 0 ∧ XR = 0) := by
  have hsign : (l + ecb = 2 ∧ lb = 0 ∧ ec = 0) ∨ (lb + ec = 2 ∧ l = 0 ∧ ecb = 0) := by omega
  rcases hsign with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩
  · have h2 : l = 2 ∧ ecb = 0 ∧ hg = 2 ∧ hgb = 0 := by omega
    exact Or.inl (by omega)
  · have h2 : lb = 2 ∧ ec = 0 ∧ hgb = 2 ∧ hg = 0 := by omega
    exact Or.inr (by omega)

/-- **At dimension five there is only Weinberg's operator** and its conjugate. -/
theorem IsInvariant.eq_weinberg_of_dimension_five (h : O.IsInvariant) (hd : O.dimension = 5) :
    O = weinberg ∨ O = weinbergBar := by
  have h5 := dimension_eq_natCast (n := 5) (by exact_mod_cast hd)
  obtain ⟨t, k, ht, hk, hkd⟩ := h.exists_triality_parity (n := 5) (by exact_mod_cast hd)
  obtain ⟨Q, L, hQ, hL, hQL, htQ, hxL⟩ := exists_counts O ht
  obtain ⟨rfl, rfl, hR, rfl⟩ := counts_five (R := O.higgs + O.higgsbar + O.deriv
    + 2 * (O.fieldL + O.fieldR)) (hQL ▸ h5) (hQL ▸ h.two_dvd_fermions) htQ hxL hk hkd
  have hY := h.six_hypercharge
  obtain ⟨q, uc, dc, l, ec, qb, ucb, dcb, lb, ecb, hg, hgb, D, XL, XR⟩ := O
  have hq : q = 0 ∧ uc = 0 ∧ dc = 0 ∧ qb = 0 ∧ ucb = 0 ∧ dcb = 0 := by
    simpa only [eq_comm (a := 0), Nat.add_eq_zero_iff, and_assoc] using hQ
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hq
  simp only [Nat.cast_zero, sub_self, mul_zero, add_zero, zero_sub] at hY hk
  rcases weinberg_arithmetic hL.symm hR hk hkd (by linear_combination hY) with
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The weinberg content is invariant, of dimension five, with `ΔB = 0` and `ΔL = 2`. -/
theorem weinberg_isInvariant : weinberg.IsInvariant ∧ weinberg.dimension = 5
    ∧ weinberg.baryonNumber = 0 ∧ weinberg.leptonNumber = 2 := by
  refine ⟨⟨?_, by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · norm_num [hypercharge, standardModel, weinberg]
  · norm_num [dimension, leftFermions, rightFermions, weinberg]
  · norm_num [baryonNumber, weinberg]
  · norm_num [leptonNumber, weinberg]

/-- Four leptons without Higgs fields cannot have hypercharge zero and `ΔL = ±4`. -/
private theorem four_leptons_false {l ec lb ecb : ℕ} {k : ℤ} (hlep : l + ec + (lb + ecb) = 4)
    (hk : -(((l : ℤ) - lb) - ((ec : ℤ) - ecb)) = 2 * k) (heven : 2 ∣ k - 6) (hk0 : k ≠ 0)
    (hY : -(3 * ((l : ℤ) - lb)) + 6 * ((ec : ℤ) - ecb) = 0) : False := by
  omega

/-- **At dimension six every operator conserves `B - L`.** -/
theorem IsInvariant.baryon_eq_lepton_of_dimension_six (h : O.IsInvariant) (hd : O.dimension = 6) :
    O.baryonNumber = O.leptonNumber := by
  have h6 := dimension_eq_natCast (n := 6) (by exact_mod_cast hd)
  obtain ⟨t, k, ht, hk, hkd⟩ := h.exists_triality_parity (n := 6) (by exact_mod_cast hd)
  have hk0 : k = 0 := by
    by_contra hk0
    obtain ⟨Q, L, hQ, hL, hQL, htQ, hxL⟩ := exists_counts O ht
    obtain ⟨rfl, rfl, hR, rfl⟩ := counts_six (R := O.higgs + O.higgsbar + O.deriv
      + 2 * (O.fieldL + O.fieldR)) (hQL ▸ h6) (hQL ▸ h.two_dvd_fermions) htQ hxL hk hkd hk0
    have hY := h.six_hypercharge
    obtain ⟨q, uc, dc, l, ec, qb, ucb, dcb, lb, ecb, hg, hgb, D, XL, XR⟩ := O
    have hq : q = 0 ∧ uc = 0 ∧ dc = 0 ∧ qb = 0 ∧ ucb = 0 ∧ dcb = 0 := by
      simpa only [eq_comm (a := 0), Nat.add_eq_zero_iff, and_assoc] using hQ
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hq
    simp only [Nat.add_eq_zero_iff, and_assoc] at hR
    obtain ⟨rfl, rfl, -⟩ := hR
    simp only [Nat.cast_zero, sub_self, mul_zero, add_zero, zero_sub] at hY hk
    exact four_leptons_false hL.symm hk hkd hk0 (by linear_combination hY)
  have hBL := baryon_sub_lepton_eq ht
  rw [hk, hk0, mul_zero, Int.cast_zero, sub_eq_zero] at hBL
  exact hBL

/-- The content `q q q l`. -/
def qqql : OperatorContent := { q := 3, l := 1 }

/-- **Baryon number can change at dimension six**: `q q q l` satisfies the conditions, with
`ΔB = ΔL = 1`. -/
theorem qqql_isInvariant : qqql.IsInvariant ∧ qqql.dimension = 6
    ∧ qqql.baryonNumber = 1 ∧ qqql.leptonNumber = 1 := by
  refine ⟨⟨?_, by decide, by decide, by decide, by decide⟩, ?_, ?_, ?_⟩
  · norm_num [hypercharge, standardModel, qqql]
  · norm_num [dimension, leftFermions, rightFermions, qqql]
  · norm_num [baryonNumber, qqql]
  · norm_num [leptonNumber, qqql]

end OperatorContent

end PhysicsMath.ParticlePhysics.BaryonNumber
