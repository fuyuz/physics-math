module

public import PhysicsMath.GaugeTheory.YangMills.GaugeGroups
public import PhysicsMath.Mathematics.AnomalyTraces
public import PhysicsMath.ParticlePhysics.Anomalies.Postulates

/-!
# The representation of one generation of fermions

The gauge algebra `su(N) ⊕ su(2) ⊕ u(1)` and one generation of left-handed Weyl fermions

| field | `su(N)` | `su(2)` | hypercharge |
|---|---|---|---|
| `Q` (left-handed quarks) | `N` | `2` | `y_q` |
| `u^c` (antiparticle of the right-handed up quark) | `N̄` | `1` | `y_u` |
| `d^c` (antiparticle of the right-handed down quark) | `N̄` | `1` | `y_d` |
| `L` (left-handed leptons) | `1` | `2` | `y_l` |
| `e^c` (antiparticle of the right-handed electron) | `1` | `1` | `y_e` |

The number of colours is `N`; nature has `N = 3`. The hypercharges are **unknown** real numbers.
The element `(A, B, t)` of the gauge algebra acts on a field of hypercharge `y` by the matrices of
its representation plus `i t y`. A right-handed neutrino is added as a sixth field `ν^c` without
gauge charges apart from a hypercharge `y_ν`.

## Main definitions
- `Hypercharges`, `GaugeLie N`
- `smRep N h`: the representation on the fields of the table; `nuRep N h ν`: with `ν^c`

## Main results
- `trace_smRep`, `trace_smRep_pow_three`: the two traces of the postulate
- `smRep_lie`: `smRep` is a representation of the Lie algebra

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §20.2
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.GaugeTheory.YangMills
open scoped Kronecker

namespace PhysicsMath.ParticlePhysics.Anomalies

/-- The hypercharges of the five multiplets of a generation, all left-handed. -/
structure Hypercharges where
  /-- Left-handed quark doublet `Q`. -/
  q : ℝ
  /-- Antiparticle `u^c` of the right-handed up quark. -/
  u : ℝ
  /-- Antiparticle `d^c` of the right-handed down quark. -/
  d : ℝ
  /-- Left-handed lepton doublet `L`. -/
  l : ℝ
  /-- Antiparticle `e^c` of the right-handed electron. -/
  e : ℝ

/-- The gauge algebra `su(N) ⊕ su(2) ⊕ u(1)`. -/
abbrev GaugeLie (N : ℕ) :=
  (specialUnitaryAlgebra N).carrier × (specialUnitaryAlgebra 2).carrier × ℝ

variable {N : ℕ}

/-- The `su(N)` matrix `A` of an element of the gauge algebra. -/
noncomputable def colour : GaugeLie N →ₗ[ℝ] CMatrix N :=
  (specialUnitaryAlgebra N).carrier.subtype ∘ₗ LinearMap.fst ℝ _ _

/-- The `su(2)` matrix `B` of an element of the gauge algebra. -/
noncomputable def weak : GaugeLie N →ₗ[ℝ] CMatrix 2 :=
  (specialUnitaryAlgebra 2).carrier.subtype ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _

/-- The `u(1)` parameter `t` of an element of the gauge algebra. -/
noncomputable def abelian : GaugeLie N →ₗ[ℝ] ℝ :=
  LinearMap.snd ℝ _ _ ∘ₗ LinearMap.snd ℝ _ _

/-- The action `i t y` of `u(1)` on a multiplet of hypercharge `y`. -/
noncomputable def phaseRep (N : ℕ) (n : Type*) [DecidableEq n] (y : ℝ) :
    GaugeLie N →ₗ[ℝ] Matrix n n ℂ where
  toFun X := (I * y * abelian X) • 1
  map_add' X Y := by rw [map_add, ofReal_add, mul_add, add_smul]
  map_smul' c X := by
    rw [map_smul, RingHom.id_apply, ← smul_assoc, smul_eq_mul, ofReal_mul, real_smul]
    congr 1
    ring

/-- The representation `(N, 2)` of a quark doublet of hypercharge `y`. -/
noncomputable def quarkDoubletRep (N : ℕ) (y : ℝ) :
    GaugeLie N →ₗ[ℝ] Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  { toFun := fun X => colour X ⊗ₖ (1 : CMatrix 2) + (1 : CMatrix N) ⊗ₖ weak X
    map_add' := fun X Y => by
      rw [map_add, map_add, add_kronecker, kronecker_add]
      abel
    map_smul' := fun c X => by
      rw [map_smul, map_smul, RingHom.id_apply, smul_kronecker, kronecker_smul, smul_add] }
    + phaseRep N _ y

/-- The representation `(N̄, 1)` of hypercharge `y`: the complex conjugate of `A`, which for an
anti-Hermitian matrix is `-Aᵀ`. -/
noncomputable def antiquarkRep (N : ℕ) (y : ℝ) : GaugeLie N →ₗ[ℝ] CMatrix N :=
  { toFun := fun X => -(colour X)ᵀ
    map_add' := fun X Y => by rw [map_add, transpose_add, neg_add]
    map_smul' := fun c X => by rw [map_smul, RingHom.id_apply, transpose_smul, smul_neg] }
    + phaseRep N _ y

/-- The representation `(1, 2)` of hypercharge `y`. -/
noncomputable def doubletRep (N : ℕ) (y : ℝ) : GaugeLie N →ₗ[ℝ] CMatrix 2 :=
  weak + phaseRep N _ y

/-- The labels of the basis states of one generation: `Q`, `u^c`, `d^c`, `L`, `e^c`. -/
abbrev Generation (N : ℕ) := ((Fin N × Fin 2) ⊕ Fin N) ⊕ (Fin N ⊕ Fin 2 ⊕ Fin 1)

/-- The labels of one generation together with `ν^c`. -/
abbrev GenerationNu (N : ℕ) := Generation N ⊕ Fin 1

/-- The representation of the gauge algebra on all left-handed fermions of one generation. -/
noncomputable def smRep (N : ℕ) (h : Hypercharges) :
    GaugeLie N →ₗ[ℝ] Matrix (Generation N) (Generation N) ℂ :=
  blockSum (blockSum (quarkDoubletRep N h.q) (antiquarkRep N h.u))
    (blockSum (antiquarkRep N h.d) (blockSum (doubletRep N h.l) (phaseRep N (Fin 1) h.e)))

/-- One generation with a right-handed neutrino of hypercharge `-ν`, that is `ν^c` of hypercharge
`ν`. -/
noncomputable def nuRep (N : ℕ) (h : Hypercharges) (ν : ℝ) :
    GaugeLie N →ₗ[ℝ] Matrix (GenerationNu N) (GenerationNu N) ℂ :=
  blockSum (smRep N h) (phaseRep N (Fin 1) ν)

theorem trace_colour (X : GaugeLie N) : trace (colour X) = 0 :=
  (mem_specialUnitaryAlgebra.1 X.1.2).2

theorem trace_weak (X : GaugeLie N) : trace (weak X) = 0 :=
  (mem_specialUnitaryAlgebra.1 X.2.1.2).2

theorem phaseRep_apply {n : Type*} [DecidableEq n] (y : ℝ) (X : GaugeLie N) :
    phaseRep N n y X = (I * y * abelian X) • 1 := rfl

theorem quarkDoubletRep_apply (y : ℝ) (X : GaugeLie N) :
    quarkDoubletRep N y X
      = colour X ⊗ₖ (1 : CMatrix 2) + (1 : CMatrix N) ⊗ₖ weak X + (I * y * abelian X) • 1 := rfl

theorem antiquarkRep_apply (y : ℝ) (X : GaugeLie N) :
    antiquarkRep N y X = -(colour X)ᵀ + (I * y * abelian X) • 1 := rfl

theorem doubletRep_apply (y : ℝ) (X : GaugeLie N) :
    doubletRep N y X = weak X + (I * y * abelian X) • 1 := rfl

/-! ### The traces -/

theorem trace_phaseRep {n : Type*} [Fintype n] [DecidableEq n] (y : ℝ) (X : GaugeLie N) :
    trace (phaseRep N n y X) = I * abelian X * (Fintype.card n * y) := by
  rw [phaseRep_apply, trace_smul, trace_one, smul_eq_mul]
  ring

theorem trace_phaseRep_pow_three {n : Type*} [Fintype n] [DecidableEq n] (y : ℝ)
    (X : GaugeLie N) :
    trace (phaseRep N n y X ^ 3) = (I * abelian X) ^ 3 * (Fintype.card n * y ^ 3) := by
  rw [phaseRep_apply, smul_pow, one_pow, trace_smul, trace_one, smul_eq_mul]
  ring

theorem trace_quarkDoubletRep (y : ℝ) (X : GaugeLie N) :
    trace (quarkDoubletRep N y X) = I * abelian X * (2 * N * y) := by
  rw [quarkDoubletRep_apply, trace_add, trace_kronecker_sum, trace_colour, trace_weak, trace_smul,
    trace_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]
  push_cast
  ring

theorem trace_antiquarkRep (y : ℝ) (X : GaugeLie N) :
    trace (antiquarkRep N y X) = I * abelian X * (N * y) := by
  rw [antiquarkRep_apply, trace_add, trace_neg, trace_transpose, trace_colour, trace_smul,
    trace_one, Fintype.card_fin, smul_eq_mul]
  ring

theorem trace_doubletRep (y : ℝ) (X : GaugeLie N) :
    trace (doubletRep N y X) = I * abelian X * (2 * y) := by
  rw [doubletRep_apply, trace_add, trace_weak, trace_smul, trace_one, Fintype.card_fin,
    smul_eq_mul]
  push_cast
  ring

theorem trace_quarkDoubletRep_pow_three (y : ℝ) (X : GaugeLie N) :
    trace (quarkDoubletRep N y X ^ 3)
      = 2 * trace (colour X ^ 3)
        + 3 * (I * abelian X) * y * (2 * trace (colour X ^ 2) + N * trace (weak X ^ 2))
        + (I * abelian X) ^ 3 * (2 * N * y ^ 3) := by
  rw [quarkDoubletRep_apply, trace_add_smul_one_pow_three, trace_kronecker_sum_pow_three,
    trace_kronecker_sum_pow_two, trace_kronecker_sum, trace_colour, trace_weak,
    trace_pow_three_eq_zero_of_trace_eq_zero (trace_weak X), Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  push_cast
  ring

theorem trace_antiquarkRep_pow_three (y : ℝ) (X : GaugeLie N) :
    trace (antiquarkRep N y X ^ 3)
      = -trace (colour X ^ 3) + 3 * (I * abelian X) * y * trace (colour X ^ 2)
        + (I * abelian X) ^ 3 * (N * y ^ 3) := by
  rw [antiquarkRep_apply, trace_add_smul_one_pow_three, trace_neg_transpose_pow_three,
    trace_neg_transpose_pow_two, trace_neg, trace_transpose, trace_colour, Fintype.card_fin]
  ring

theorem trace_doubletRep_pow_three (y : ℝ) (X : GaugeLie N) :
    trace (doubletRep N y X ^ 3)
      = 3 * (I * abelian X) * y * trace (weak X ^ 2) + (I * abelian X) ^ 3 * (2 * y ^ 3) := by
  rw [doubletRep_apply, trace_add_smul_one_pow_three, trace_weak,
    trace_pow_three_eq_zero_of_trace_eq_zero (trace_weak X), Fintype.card_fin]
  push_cast
  ring

/-- The trace of a generator: only the hypercharges contribute. -/
theorem trace_smRep (h : Hypercharges) (X : GaugeLie N) :
    trace (smRep N h X)
      = I * abelian X * (2 * N * h.q + N * h.u + N * h.d + 2 * h.l + h.e) := by
  simp only [smRep, trace_blockSum, trace_quarkDoubletRep, trace_antiquarkRep, trace_doubletRep,
    trace_phaseRep, Fintype.card_fin, Nat.cast_one, one_mul]
  ring

/-- The trace of the cube of a generator. The cubic terms in `A` cancel between `Q`, `u^c` and
`d^c`, and those in `B` vanish for each doublet. -/
theorem trace_smRep_pow_three (h : Hypercharges) (X : GaugeLie N) :
    trace (smRep N h X ^ 3)
      = 3 * (I * abelian X) * ((2 * h.q + h.u + h.d) * trace (colour X ^ 2)
          + (N * h.q + h.l) * trace (weak X ^ 2))
        + (I * abelian X) ^ 3
          * (2 * N * h.q ^ 3 + N * h.u ^ 3 + N * h.d ^ 3 + 2 * h.l ^ 3 + h.e ^ 3) := by
  simp only [smRep, trace_blockSum_pow, trace_quarkDoubletRep_pow_three,
    trace_antiquarkRep_pow_three, trace_doubletRep_pow_three, trace_phaseRep_pow_three,
    Fintype.card_fin, Nat.cast_one, one_mul]
  ring

theorem trace_nuRep (h : Hypercharges) (ν : ℝ) (X : GaugeLie N) :
    trace (nuRep N h ν X) = trace (smRep N h X) + I * abelian X * ν := by
  rw [nuRep, trace_blockSum, trace_phaseRep, Fintype.card_fin, Nat.cast_one, one_mul]

theorem trace_nuRep_pow_three (h : Hypercharges) (ν : ℝ) (X : GaugeLie N) :
    trace (nuRep N h ν X ^ 3) = trace (smRep N h X ^ 3) + (I * abelian X) ^ 3 * ν ^ 3 := by
  rw [nuRep, trace_blockSum_pow, trace_phaseRep_pow_three, Fintype.card_fin, Nat.cast_one,
    one_mul]

/-! ### The Lie algebra representation -/

/-- The bracket of the gauge algebra: commutators in `su(N)` and `su(2)`, zero in `u(1)`. -/
noncomputable def gaugeBracket (X Y : GaugeLie N) : GaugeLie N :=
  (⟨⁅(X.1 : CMatrix N), (Y.1 : CMatrix N)⁆,
      (specialUnitaryAlgebra N).lie_mem _ X.1.2 _ Y.1.2⟩,
    ⟨⁅(X.2.1 : CMatrix 2), (Y.2.1 : CMatrix 2)⁆,
      (specialUnitaryAlgebra 2).lie_mem _ X.2.1.2 _ Y.2.1.2⟩, 0)

theorem colour_gaugeBracket (X Y : GaugeLie N) :
    colour (gaugeBracket X Y) = ⁅colour X, colour Y⁆ := rfl

theorem weak_gaugeBracket (X Y : GaugeLie N) : weak (gaugeBracket X Y) = ⁅weak X, weak Y⁆ := rfl

theorem abelian_gaugeBracket (X Y : GaugeLie N) : abelian (gaugeBracket X Y) = 0 := rfl

private theorem lie_add_smul_one {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ)
    (a b : ℂ) : ⁅A + a • 1, B + b • 1⁆ = ⁅A, B⁆ := by
  simp only [Ring.lie_def, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, mul_comm a b]
  abel

private theorem phaseRep_gaugeBracket {n : Type*} [DecidableEq n] (y : ℝ) (X Y : GaugeLie N) :
    phaseRep N n y (gaugeBracket X Y) = 0 := by
  rw [phaseRep_apply, abelian_gaugeBracket, ofReal_zero, mul_zero, zero_smul]

theorem quarkDoubletRep_lie (y : ℝ) (X Y : GaugeLie N) :
    quarkDoubletRep N y (gaugeBracket X Y)
      = ⁅quarkDoubletRep N y X, quarkDoubletRep N y Y⁆ := by
  rw [quarkDoubletRep_apply y X, quarkDoubletRep_apply y Y, quarkDoubletRep_apply,
    lie_add_smul_one, colour_gaugeBracket, weak_gaugeBracket, abelian_gaugeBracket, ofReal_zero,
    mul_zero, zero_smul, add_zero]
  simp only [Ring.lie_def, Matrix.add_mul, Matrix.mul_add, ← mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, sub_eq_add_neg, add_kronecker, kronecker_add]
  have h1 : ∀ M : CMatrix N, (-M) ⊗ₖ (1 : CMatrix 2) = -(M ⊗ₖ 1) := fun M => by
    rw [← neg_one_smul ℂ M, smul_kronecker, neg_one_smul]
  have h2 : ∀ M : CMatrix 2, (1 : CMatrix N) ⊗ₖ (-M) = -((1 : CMatrix N) ⊗ₖ M) := fun M => by
    rw [← neg_one_smul ℂ M, kronecker_smul, neg_one_smul]
  rw [h1, h2]
  abel

theorem antiquarkRep_lie (y : ℝ) (X Y : GaugeLie N) :
    antiquarkRep N y (gaugeBracket X Y) = ⁅antiquarkRep N y X, antiquarkRep N y Y⁆ := by
  rw [antiquarkRep_apply y X, antiquarkRep_apply y Y, antiquarkRep_apply, lie_add_smul_one,
    colour_gaugeBracket, abelian_gaugeBracket, ofReal_zero, mul_zero, zero_smul, add_zero]
  simp only [Ring.lie_def, transpose_sub, transpose_mul, neg_mul_neg, neg_sub]

theorem doubletRep_lie (y : ℝ) (X Y : GaugeLie N) :
    doubletRep N y (gaugeBracket X Y) = ⁅doubletRep N y X, doubletRep N y Y⁆ := by
  rw [doubletRep_apply y X, doubletRep_apply y Y, doubletRep_apply, lie_add_smul_one,
    weak_gaugeBracket, abelian_gaugeBracket, ofReal_zero, mul_zero, zero_smul, add_zero]

private theorem blockSum_lie {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {f : GaugeLie N →ₗ[ℝ] Matrix m m ℂ} {g : GaugeLie N →ₗ[ℝ] Matrix n n ℂ} {X Y : GaugeLie N}
    (hf : f (gaugeBracket X Y) = ⁅f X, f Y⁆) (hg : g (gaugeBracket X Y) = ⁅g X, g Y⁆) :
    blockSum f g (gaugeBracket X Y) = ⁅blockSum f g X, blockSum f g Y⁆ := by
  simp only [blockSum_apply, Ring.lie_def, fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
    neg_zero, hf, hg]

/-- `smRep` is a representation of the Lie algebra `su(N) ⊕ su(2) ⊕ u(1)`. -/
theorem smRep_lie (h : Hypercharges) (X Y : GaugeLie N) :
    smRep N h (gaugeBracket X Y) = ⁅smRep N h X, smRep N h Y⁆ := by
  have phase : ∀ y : ℝ, phaseRep N (Fin 1) y (gaugeBracket X Y)
      = ⁅phaseRep N (Fin 1) y X, phaseRep N (Fin 1) y Y⁆ := fun y => by
    have key := lie_add_smul_one (0 : Matrix (Fin 1) (Fin 1) ℂ) 0 (I * y * abelian X)
      (I * y * abelian Y)
    rw [zero_add, zero_add] at key
    rw [phaseRep_gaugeBracket, phaseRep_apply, phaseRep_apply, key, Ring.lie_def, mul_zero,
      sub_zero]
  exact blockSum_lie (blockSum_lie (quarkDoubletRep_lie _ X Y) (antiquarkRep_lie _ X Y))
    (blockSum_lie (antiquarkRep_lie _ X Y) (blockSum_lie (doubletRep_lie _ X Y) (phase _)))

end PhysicsMath.ParticlePhysics.Anomalies
