module

public import PhysicsMath.Optics.Interfaces.PlaneWave

/-!
# Maxwell's equations with a given electric displacement, and plane waves in crystals

In a crystal `D` is not parallel to `E`. Maxwell's equations are written here with `D` as a field
of its own and `H = B`; the response of the material fixes `D` in terms of `E`. For a crystal
`D = εE` with a real matrix `ε`.

## Physical assumptions
The macroscopic Maxwell equations without free charges and currents, as in `Optics/Interfaces/`,
in a transparent medium with `μ = 1`. The **response of the material** is an input that describes
it: here `D = εE` with a real symmetric positive definite matrix `ε`, the same at every place,
without dispersion (or at one frequency), losses or spatial dispersion.

Not covered: dispersion, absorption, magnetic anisotropy.

## Main definitions
- `MaxwellD`: Maxwell's equations for `E, B, D` with `H = B`
- `IsDisplacementWave`: the conditions on the amplitudes of a plane wave

## Main results
- `maxwellD_iff_maxwellAt`: for `D = εE` with a number `ε` these are the equations of
  `Optics/Interfaces/`
- `maxwellD_planeWave_iff`: the conditions on the amplitudes
- `isDisplacementWave_direction_iff`: with `k = nω s`, `|s| = 1`, a plane wave solves Maxwell's
  equations exactly if `n²(E - s(s·E)) = D` and `B = n s × E`

## References
- M. Born, E. Wolf, *Principles of Optics*, 7th ed., Cambridge University Press (1999)
- L. D. Landau, E. M. Lifshitz, *Electrodynamics of Continuous Media* (Course of Theoretical
  Physics, vol. 8)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces
open scoped Matrix

namespace PhysicsMath.Optics.Crystals

/-- Maxwell's equations without free charges and currents for the fields `E`, `B` and the electric
displacement `D`, with `H = B`, at the event `x`. -/
structure MaxwellD (D E B : VectorField ℂ) (x : FourVector) : Prop where
  /-- Gauss's law `∇ · D = 0`. -/
  gauss : spatialDiv D x = 0
  /-- Ampère–Maxwell law `∇ × B = ∂_t D`. -/
  ampere : ∀ i, spatialCurl B x i = partialDeriv 0 (fun y => D y i) x
  /-- No magnetic charges, `∇ · B = 0`. -/
  gauss_magnetism : spatialDiv B x = 0
  /-- Faraday's law `∇ × E = -∂_t B`. -/
  faraday : ∀ i, spatialCurl E x i = -partialDeriv 0 (fun y => B y i) x

/-- The equations are linear: two solutions can be added. -/
theorem MaxwellD.add {D E B D' E' B' : VectorField ℂ} {x : FourVector} (h : MaxwellD D E B x)
    (h' : MaxwellD D' E' B' x) (hD : Differentiable ℝ D) (hE : Differentiable ℝ E)
    (hB : Differentiable ℝ B) (hD' : Differentiable ℝ D') (hE' : Differentiable ℝ E')
    (hB' : Differentiable ℝ B') : MaxwellD (D + D') (E + E') (B + B') x := by
  have key : ∀ {F G : VectorField ℂ}, Differentiable ℝ F → Differentiable ℝ G →
      ∀ (μ : Fin 4) (i : Fin 3), partialDeriv μ (fun y => (F + G) y i) x
        = partialDeriv μ (fun y => F y i) x + partialDeriv μ (fun y => G y i) x := by
    intro F G hF hG μ i
    simp only [partialDeriv, Pi.add_apply]
    rw [fderiv_fun_add ((differentiable_pi.1 hF i) x) ((differentiable_pi.1 hG i) x),
      _root_.add_apply]
  have dv : ∀ {F G : VectorField ℂ}, Differentiable ℝ F → Differentiable ℝ G →
      spatialDiv (F + G) x = spatialDiv F x + spatialDiv G x := by
    intro F G hF hG
    simp only [spatialDiv, key hF hG, Finset.sum_add_distrib]
  have cl : ∀ {F G : VectorField ℂ}, Differentiable ℝ F → Differentiable ℝ G →
      ∀ i, spatialCurl (F + G) x i = spatialCurl F x i + spatialCurl G x i := by
    intro F G hF hG i
    fin_cases i <;>
      simp only [spatialCurl, key hF hG, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] <;> ring
  refine ⟨?_, fun i => ?_, ?_, fun i => ?_⟩
  · rw [dv hD hD', h.gauss, h'.gauss, add_zero]
  · rw [cl hB hB', key hD hD', h.ampere, h'.ampere]
  · rw [dv hB hB', h.gauss_magnetism, h'.gauss_magnetism, add_zero]
  · rw [cl hE hE', key hB hB', h.faraday, h'.faraday, neg_add]

/-- For an isotropic medium with `μ = 1` these are Maxwell's equations of `Optics/Interfaces/`. -/
theorem maxwellD_iff_maxwellAt (M : Medium) (hμ : M.μ = 1) {E B : VectorField ℂ}
    (hE : Differentiable ℝ E) (x : FourVector) :
    MaxwellD (fun y => (M.ε : ℂ) • E y) E B x ↔ MaxwellAt M E B x := by
  have key : ∀ (μ : Fin 4) (i : Fin 3), partialDeriv μ (fun y => ((M.ε : ℂ) • E y) i) x
      = M.ε • partialDeriv μ (fun y => E y i) x := by
    intro μ i
    simp only [partialDeriv, Pi.smul_apply, smul_eq_mul]
    rw [fderiv_const_mul ((differentiable_pi.1 hE i) x), _root_.smul_apply,
      smul_eq_mul, real_smul]
  have dv : spatialDiv (fun y => (M.ε : ℂ) • E y) x = M.ε • spatialDiv E x := by
    simp only [spatialDiv, key, Finset.smul_sum]
  constructor
  · intro h
    exact ⟨dv ▸ h.gauss, fun i => by rw [hμ, inv_one, one_smul, h.ampere, key],
      h.gauss_magnetism, h.faraday⟩
  · intro h
    refine ⟨dv.trans h.gauss, fun i => ?_, h.gauss_magnetism, h.faraday⟩
    rw [key, ← h.ampere, hμ, inv_one, one_smul]

/-! ### Plane waves -/

/-- The conditions on the amplitudes `e`, `b`, `d` of `E`, `B`, `D` of a plane wave with wave
vector `k` and frequency `ω`. -/
structure IsDisplacementWave (k : Fin 3 → ℂ) (ω : ℝ) (d e b : Fin 3 → ℂ) : Prop where
  /-- `D` is transverse. -/
  transverse_D : k ⬝ᵥ d = 0
  /-- `k × b = -ω d`. -/
  cross_B : k ⨯₃ b = -((ω : ℂ) • d)
  /-- `B` is transverse. -/
  transverse_B : k ⬝ᵥ b = 0
  /-- `k × e = ω b`. -/
  cross_E : k ⨯₃ e = (ω : ℂ) • b

/-- A plane wave solves Maxwell's equations exactly if its amplitudes satisfy
`IsDisplacementWave`. -/
theorem maxwellD_planeWave_iff (k : Fin 3 → ℂ) (ω : ℝ) (d e b : Fin 3 → ℂ) (x : FourVector) :
    MaxwellD (planeWave k ω d) (planeWave k ω e) (planeWave k ω b) x
      ↔ IsDisplacementWave k ω d e b := by
  have hI : I * phase k ω x ≠ 0 := mul_ne_zero I_ne_zero (phase_ne_zero k ω x)
  have hg : ∀ a, spatialDiv (planeWave k ω a) x = 0 ↔ k ⬝ᵥ a = 0 := by
    intro a
    rw [divergence_planeWave, mul_eq_zero, or_iff_right hI]
  have ha : ∀ i, (spatialCurl (planeWave k ω b) x i
      = partialDeriv 0 (fun y => planeWave k ω d y i) x)
      ↔ (k ⨯₃ b) i = -((ω : ℂ) • d) i := by
    intro i
    have h1 : spatialCurl (planeWave k ω b) x i - partialDeriv 0 (fun y => planeWave k ω d y i) x
        = I * phase k ω x * ((k ⨯₃ b) i - -((ω : ℂ) • d) i) := by
      rw [curl_planeWave, partialDeriv_planeWave, phaseExponent_single_zero]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [← sub_eq_zero, h1, mul_eq_zero, or_iff_right hI, sub_eq_zero]
  have hf : ∀ i,
      (spatialCurl (planeWave k ω e) x i = -partialDeriv 0 (fun y => planeWave k ω b y i) x)
      ↔ (k ⨯₃ e) i = ((ω : ℂ) • b) i := by
    intro i
    have h1 : spatialCurl (planeWave k ω e) x i - -partialDeriv 0 (fun y => planeWave k ω b y i) x
        = I * phase k ω x * ((k ⨯₃ e) i - ((ω : ℂ) • b) i) := by
      rw [curl_planeWave, partialDeriv_planeWave, phaseExponent_single_zero]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [← sub_eq_zero, h1, mul_eq_zero, or_iff_right hI, sub_eq_zero]
  constructor
  · intro h
    exact ⟨(hg d).1 h.gauss, funext fun i => (ha i).1 (h.ampere i), (hg b).1 h.gauss_magnetism,
      funext fun i => (hf i).1 (h.faraday i)⟩
  · intro h
    exact ⟨(hg d).2 h.transverse_D, fun i => (ha i).2 (congrFun h.cross_B i),
      (hg b).2 h.transverse_B, fun i => (hf i).2 (congrFun h.cross_E i)⟩

/-- A real vector as a complex amplitude. -/
def complexVector (v : Fin 3 → ℝ) : Fin 3 → ℂ := fun i => (v i : ℂ)

/-- The wave vector `k = nω s` of a wave with the index `n` in the direction `s`. -/
def waveVector (n ω : ℝ) (s : Fin 3 → ℝ) : Fin 3 → ℂ := ((n * ω : ℝ) : ℂ) • complexVector s

theorem complexVector_dotProduct (v w : Fin 3 → ℝ) :
    complexVector v ⬝ᵥ complexVector w = ((v ⬝ᵥ w : ℝ) : ℂ) := by
  simp [complexVector, dotProduct]

/-- **The waves in a given direction**: with `k = nω s`, `|s| = 1` and `ω ≠ 0`, the amplitudes
satisfy Maxwell's equations exactly if `n²(E - s(s·E)) = D` and `B = n s × E`. -/
theorem isDisplacementWave_direction_iff {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1) {n ω : ℝ}
    (hω : ω ≠ 0) (d e b : Fin 3 → ℂ) :
    IsDisplacementWave (waveVector n ω s) ω d e b ↔
      (n : ℂ) ^ 2 • (e - (complexVector s ⬝ᵥ e) • complexVector s) = d ∧
        b = (n : ℂ) • (complexVector s ⨯₃ e) := by
  set σ := complexVector s with hσ
  have hσσ : σ ⬝ᵥ σ = 1 := by rw [hσ, complexVector_dotProduct, hs, ofReal_one]
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hk : waveVector n ω s = ((n : ℂ) * ω) • σ := by rw [waveVector, ofReal_mul]
  have hcc : σ ⨯₃ (σ ⨯₃ e) = -(e - (σ ⬝ᵥ e) • σ) := by
    rw [cross_cross_self, hσσ, one_smul, neg_sub]
  have hE : waveVector n ω s ⨯₃ e = (ω : ℂ) • b ↔ b = (n : ℂ) • (σ ⨯₃ e) := by
    rw [hk, map_smul, LinearMap.smul_apply, mul_comm, mul_smul, smul_right_inj hω', eq_comm]
  have hB : b = (n : ℂ) • (σ ⨯₃ e) →
      (waveVector n ω s ⨯₃ b = -((ω : ℂ) • d) ↔ (n : ℂ) ^ 2 • (e - (σ ⬝ᵥ e) • σ) = d) := by
    intro h
    have : waveVector n ω s ⨯₃ b = -((ω : ℂ) • ((n : ℂ) ^ 2 • (e - (σ ⬝ᵥ e) • σ))) := by
      rw [h, hk, map_smul, map_smul, LinearMap.smul_apply, hcc]
      module
    rw [this, neg_inj, smul_right_inj hω']
  constructor
  · intro h
    have hb := hE.1 h.cross_E
    exact ⟨(hB hb).1 h.cross_B, hb⟩
  · rintro ⟨hd, hb⟩
    refine ⟨?_, (hB hb).2 hd, ?_, hE.2 hb⟩
    · rw [← hd, hk, smul_dotProduct, dotProduct_smul, dotProduct_sub, dotProduct_smul, hσσ,
        smul_eq_mul (σ ⬝ᵥ e), mul_one, sub_self, smul_zero, smul_zero]
    · rw [hb, hk, smul_dotProduct, dotProduct_smul, dot_self_cross, smul_zero, smul_zero]

/-! ### Crystals -/

/-- A real permittivity matrix acting on a complex amplitude. -/
noncomputable def displacement (ε : Matrix (Fin 3) (Fin 3) ℝ) (e : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ε.map ofReal *ᵥ e

theorem displacement_complexVector (ε : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    displacement ε (complexVector v) = complexVector (ε *ᵥ v) := by
  funext i
  simp [displacement, complexVector, Matrix.mulVec, dotProduct]

/-- A plane wave with the index `n` in the direction `s` in the crystal `ε`, with the amplitude
`e` of the electric field: `n²(E - s(s·E)) = εE`. -/
def IsCrystalWave (ε : Matrix (Fin 3) (Fin 3) ℝ) (s : Fin 3 → ℝ) (n : ℝ) (e : Fin 3 → ℂ) : Prop :=
  (n : ℂ) ^ 2 • (e - (complexVector s ⬝ᵥ e) • complexVector s) = displacement ε e

/-- **Plane waves in a crystal**: the fields with `D = εE` and `k = nω s` solve Maxwell's equations
at an event exactly if `n²(E - s(s·E)) = εE` and `B = n s × E`. -/
theorem maxwellD_crystal_iff (ε : Matrix (Fin 3) (Fin 3) ℝ) {s : Fin 3 → ℝ} (hs : s ⬝ᵥ s = 1)
    {n ω : ℝ} (hω : ω ≠ 0) (e b : Fin 3 → ℂ) (x : FourVector) :
    MaxwellD (planeWave (waveVector n ω s) ω (displacement ε e))
        (planeWave (waveVector n ω s) ω e) (planeWave (waveVector n ω s) ω b) x ↔
      IsCrystalWave ε s n e ∧ b = (n : ℂ) • (complexVector s ⨯₃ e) := by
  rw [maxwellD_planeWave_iff, isDisplacementWave_direction_iff hs hω, IsCrystalWave]

/-- The field `D = εE` of a plane wave is the plane wave of the amplitude `εe`. -/
theorem planeWave_displacement (ε : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3 → ℂ) (ω : ℝ)
    (e : Fin 3 → ℂ) (x : FourVector) :
    planeWave k ω (displacement ε e) x = displacement ε (planeWave k ω e x) := by
  funext i
  simp only [planeWave, displacement, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

end PhysicsMath.Optics.Crystals
