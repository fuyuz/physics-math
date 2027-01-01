module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import PhysicsMath.Mathematics.CrossCurl
public import PhysicsMath.Mathematics.CrossProductCalculus
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.ProductRule
public import PhysicsMath.Mathematics.SpacetimeOperators
public import PhysicsMath.Mathematics.TimeSpaceSplit

/-!
# Gradient, divergence and curl of fields on `ℝ³`

The operators for fields that depend on the position only, as functions on `Fin 3 → ℝ`. The
operators of `Mathematics/SpacetimeOperators` act on fields on spacetime; `spatialCurl_comp_tail`
and its companions say that for a field that does not depend on the time they agree with these, and
the identities of `CrossCurl` and `SpacetimeOperators` are carried over in this way.
Pure analysis; no physical assumption is used.

## Main definitions
- `vecGrad f`, `vecDiv F`, `vecCurl F`
- `vecAdvect a F`: `(a·∇) F`

## Main results
- `vecDiv_cross`: `∇·(a × b) = b·(∇ × a) - a·(∇ × b)`
- `vecCurl_cross`: `∇ × (a × b) = a ∇·b - b ∇·a + (b·∇) a - (a·∇) b`
- `vecDiv_smul`, `vecDiv_vecCurl`
- `integral_vecDiv_eq_zero`, `integral_dotProduct_vecGrad`, `integral_dotProduct_vecCurl`:
  integration by parts for compactly supported fields
- `spatialGradient_comp_tail`, `spatialDiv_comp_tail`, `spatialCurl_comp_tail`
- `spatialDiv_vecCons`, `spatialCurl_vecCons`: the same at a fixed time
-/

@[expose] public section

open MeasureTheory Matrix
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {f : (Fin 3 → ℝ) → ℝ} {a b F : (Fin 3 → ℝ) → Fin 3 → ℝ} {x : Fin 3 → ℝ} {n : ℕ∞ω}

/-- The gradient `∂_i f`. -/
noncomputable def vecGrad (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => partialDeriv i f x

/-- The divergence `∂_i F_i`. -/
noncomputable def vecDiv (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i, partialDeriv i (fun y => F y i) x

/-- The curl `∇ × F`. -/
noncomputable def vecCurl (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![partialDeriv 1 (fun y => F y 2) x - partialDeriv 2 (fun y => F y 1) x,
    partialDeriv 2 (fun y => F y 0) x - partialDeriv 0 (fun y => F y 2) x,
    partialDeriv 0 (fun y => F y 1) x - partialDeriv 1 (fun y => F y 0) x]

/-- The derivative `(a·∇) F` of `F` along the field `a`. -/
noncomputable def vecAdvect (a F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => ∑ j, a x j * partialDeriv j (fun y => F y i) x

theorem contDiff_vecGrad (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (vecGrad f) :=
  contDiff_pi.2 fun _ => contDiff_partialDeriv hf

theorem contDiff_vecDiv (hF : ContDiff ℝ (n + 1) F) : ContDiff ℝ n (vecDiv F) :=
  ContDiff.sum fun i _ => contDiff_partialDeriv (contDiff_pi.1 hF i)

theorem contDiff_vecCurl (hF : ContDiff ℝ (n + 1) F) : ContDiff ℝ n (vecCurl F) := by
  have h : ∀ i j : Fin 3, ContDiff ℝ n (partialDeriv i fun y => F y j) :=
    fun _ j => contDiff_partialDeriv (contDiff_pi.1 hF j)
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> exact (h _ _).sub (h _ _)

theorem vecCurl_neg (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (x : Fin 3 → ℝ) :
    vecCurl (fun y => -F y) x = -vecCurl F x := by
  have h : ∀ i j : Fin 3, partialDeriv i (fun y => -F y j) x = -partialDeriv i (fun y => F y j) x :=
    fun _ _ => partialDeriv_neg
  funext i
  fin_cases i <;>
    simp only [vecCurl, Pi.neg_apply, h, Fin.reduceFinMk, Matrix.cons_val] <;> ring

/-- `∇·(f F) = ∇f·F + f ∇·F`. -/
theorem vecDiv_smul (hf : DifferentiableAt ℝ f x) (hF : DifferentiableAt ℝ F x) :
    vecDiv (fun y => f y • F y) x = vecGrad f x ⬝ᵥ F x + f x * vecDiv F x := by
  simp only [vecDiv, vecGrad, dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib,
    Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact partialDeriv_mul hf (differentiableAt_pi.1 hF i)

/-- `∇·(a × b) = b·(∇ × a) - a·(∇ × b)`. -/
theorem vecDiv_cross (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    vecDiv (fun y => a y ⨯₃ b y) x = b x ⬝ᵥ vecCurl a x - a x ⬝ᵥ vecCurl b x := by
  have ha' := differentiableAt_pi.1 ha
  have hb' := differentiableAt_pi.1 hb
  have h : ∀ (k i j : Fin 3), partialDeriv k (fun y => a y i * b y j - a y j * b y i) x
      = partialDeriv k (fun y => a y i) x * b x j + a x i * partialDeriv k (fun y => b y j) x
        - (partialDeriv k (fun y => a y j) x * b x i
          + a x j * partialDeriv k (fun y => b y i) x) := by
    intro k i j
    rw [partialDeriv_sub (f := fun y => a y i * b y j) (g := fun y => a y j * b y i)
      ((ha' i).mul (hb' j)) ((ha' j).mul (hb' i)),
      partialDeriv_mul (ha' i) (hb' j), partialDeriv_mul (ha' j) (hb' i)]
  simp only [vecDiv, Fin.sum_univ_three, cross_apply, Matrix.cons_val, h, vecCurl, vec3_dotProduct]
  ring

theorem hasCompactSupport_cross (ha : HasCompactSupport a) (b : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    HasCompactSupport fun x => a x ⨯₃ b x :=
  ha.mono fun x hx h => hx <| show a x ⨯₃ b x = 0 by rw [h, map_zero, LinearMap.zero_apply]

theorem hasCompactSupport_component (ha : HasCompactSupport a) (i : Fin 3) :
    HasCompactSupport fun x => a x i :=
  ha.comp_left (g := fun v : Fin 3 → ℝ => v i) rfl

/-! ### Supports -/

theorem vecDiv_eq_zero_of_notMem_tsupport (hx : x ∉ tsupport F) : vecDiv F x = 0 := by
  have h : ∀ i j : Fin 3, partialDeriv i (fun y => F y j) x = 0 := fun i j => by
    have he : (fun y => F y j) =ᶠ[nhds x] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp only [hy, Pi.zero_apply]
    simp only [partialDeriv, he.fderiv_eq, fderiv_fun_const, zero_apply]
  exact Finset.sum_eq_zero fun i _ => h i i

theorem vecCurl_eq_zero_of_notMem_tsupport (hx : x ∉ tsupport F) : vecCurl F x = 0 := by
  have h : ∀ i j : Fin 3, partialDeriv i (fun y => F y j) x = 0 := fun i j => by
    have he : (fun y => F y j) =ᶠ[nhds x] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.1 hx).mono fun y hy => by simp only [hy, Pi.zero_apply]
    simp only [partialDeriv, he.fderiv_eq, fderiv_fun_const, zero_apply]
  funext i
  fin_cases i <;> simp [vecCurl, h]

/-- The integral of the divergence of a compactly supported `C¹` field is zero. -/
theorem integral_vecDiv_eq_zero (hF : ContDiff ℝ 1 F) (hFs : HasCompactSupport F) :
    ∫ x, vecDiv F x = 0 := by
  have hc : ∀ i, ContDiff ℝ 1 fun x => F x i := contDiff_pi.1 hF
  have hs := hasCompactSupport_component hFs
  unfold vecDiv
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun i _ => integral_partialDeriv_eq_zero (hc i) (hs i) i
  · exact fun i _ => (continuous_partialDeriv (hc i)).integrable_of_hasCompactSupport
      (hasCompactSupport_partialDeriv (hs i))

/-- `∫ F·∇f = -∫ (∇·F) f` for a compactly supported `F`. -/
theorem integral_dotProduct_vecGrad (hF : ContDiff ℝ 1 F) (hFs : HasCompactSupport F)
    (hf : ContDiff ℝ 1 f) :
    ∫ x, F x ⬝ᵥ vecGrad f x = -∫ x, vecDiv F x * f x := by
  have hc : ∀ i, ContDiff ℝ 1 fun x => F x i := contDiff_pi.1 hF
  have hs := hasCompactSupport_component hFs
  have h1 : Integrable fun x => F x ⬝ᵥ vecGrad f x :=
    integrable_finsetSum _ fun i _ =>
      ((hc i).continuous.mul (continuous_partialDeriv hf)).integrable_of_hasCompactSupport
        (hs i).mul_right
  have h2 : Integrable fun x => vecDiv F x * f x := by
    simp only [vecDiv, Finset.sum_mul]
    exact integrable_finsetSum _ fun i _ =>
      ((continuous_partialDeriv (hc i)).mul hf.continuous).integrable_of_hasCompactSupport
        (hasCompactSupport_partialDeriv (hs i)).mul_right
  have h : ∫ x, vecDiv (fun y => f y • F y) x = 0 :=
    integral_vecDiv_eq_zero (hf.smul hF) (HasCompactSupport.smul_left (f := f) hFs)
  have e : ∀ x, vecDiv (fun y => f y • F y) x = F x ⬝ᵥ vecGrad f x + vecDiv F x * f x :=
    fun x => by
      rw [vecDiv_smul (hf.differentiable one_ne_zero x) (hF.differentiable one_ne_zero x),
        dotProduct_comm, mul_comm (f x)]
  simp only [e] at h
  rw [integral_add h1 h2] at h
  exact eq_neg_of_add_eq_zero_left h

/-- `∫ a·(∇ × b) = ∫ b·(∇ × a)` if `b` has compact support. -/
theorem integral_dotProduct_vecCurl (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b)
    (hbs : HasCompactSupport b) :
    ∫ x, a x ⬝ᵥ vecCurl b x = ∫ x, b x ⬝ᵥ vecCurl a x := by
  have hi : ∀ {u v : (Fin 3 → ℝ) → Fin 3 → ℝ}, ContDiff ℝ 1 u → ContDiff ℝ 1 v →
      HasCompactSupport b → (∀ x, b x = 0 → u x ⬝ᵥ vecCurl v x = 0) →
      Integrable fun x => u x ⬝ᵥ vecCurl v x := by
    intro u v hu hv hs h0
    exact (continuous_finsetSum _ fun i _ => (continuous_apply i |>.comp hu.continuous).mul
      (continuous_apply i |>.comp (contDiff_vecCurl (n := 0) hv).continuous))
        |>.integrable_of_hasCompactSupport (hs.mono fun x hx h => hx (h0 x h))
  have h1 : Integrable fun x => b x ⬝ᵥ vecCurl a x :=
    hi hb ha hbs fun x h => by rw [h, zero_dotProduct]
  have h2 : Integrable fun x => a x ⬝ᵥ vecCurl b x := by
    refine (continuous_finsetSum _ fun i _ => (continuous_apply i |>.comp ha.continuous).mul
      (continuous_apply i |>.comp (contDiff_vecCurl (n := 0) hb).continuous))
        |>.integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.intro hbs fun x hx => ?_
    show a x ⬝ᵥ vecCurl b x = 0
    rw [vecCurl_eq_zero_of_notMem_tsupport hx, dotProduct_zero]
  have h : ∫ x, vecDiv (fun y => b y ⨯₃ a y) x = 0 :=
    integral_vecDiv_eq_zero (ContDiff.crossProduct hb ha) (hasCompactSupport_cross hbs a)
  simp only [vecDiv_cross (hb.differentiable one_ne_zero _) (ha.differentiable one_ne_zero _)] at h
  rw [integral_sub h2 h1] at h
  exact sub_eq_zero.1 h

/-! ### Fields on spacetime that do not depend on the time -/

/-- A derivative in a direction of space of a field that does not depend on the time. -/
theorem partialDeriv_succ_comp_tail {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin d → ℝ) → E) (i : Fin d) (e : Fin (d + 1) → ℝ) :
    partialDeriv i.succ (fun y => g (Fin.tail y)) e = partialDeriv i g (Fin.tail e) := by
  set L : (Fin (d + 1) → ℝ) ≃L[ℝ] ℝ × (Fin d → ℝ) :=
    (Fin.consEquivL ℝ fun _ : Fin (d + 1) => ℝ).symm with hL
  have e1 : (fun y : Fin (d + 1) → ℝ => g (Fin.tail y)) = (g ∘ Prod.snd) ∘ L := rfl
  have h2 : L (Pi.single i.succ 1) = (0, Pi.single i 1) := by
    refine Prod.ext (show Pi.single i.succ (1 : ℝ) 0 = 0 from
      Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm 1) (funext fun j => ?_)
    have : (Pi.single i.succ (1 : ℝ) : Fin (d + 1) → ℝ) j.succ
        = (Pi.single i (1 : ℝ) : Fin d → ℝ) j := by
      simp only [Pi.single_apply, Fin.succ_inj]
    exact this
  rw [partialDeriv, partialDeriv, e1, L.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, h2]
  by_cases hg : DifferentiableAt ℝ g (Fin.tail e)
  · have hc : HasFDerivAt (g ∘ Prod.snd)
        ((fderiv ℝ g (Fin.tail e)).comp (ContinuousLinearMap.snd ℝ ℝ (Fin d → ℝ))) (L e) :=
      hg.hasFDerivAt.comp (L e) hasFDerivAt_snd
    rw [hc.fderiv]
    rfl
  · have hn : ¬ DifferentiableAt ℝ (g ∘ Prod.snd) (L e) := by
      intro h
      refine hg ?_
      have hk : HasFDerivAt (fun z : Fin d → ℝ => ((L e).1, z))
          (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) (Fin.tail e) :=
        hasFDerivAt_prodMk_right _ _
      exact DifferentiableAt.comp (g := g ∘ Prod.snd) (Fin.tail e) h hk.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt hg,
      zero_apply, zero_apply]

/-- A field that does not depend on the time has no time derivative. -/
theorem partialDeriv_zero_comp_tail {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin d → ℝ) → E) (e : Fin (d + 1) → ℝ) :
    partialDeriv 0 (fun y => g (Fin.tail y)) e = 0 := by
  set L : (Fin (d + 1) → ℝ) ≃L[ℝ] ℝ × (Fin d → ℝ) :=
    (Fin.consEquivL ℝ fun _ : Fin (d + 1) => ℝ).symm with hL
  have e1 : (fun y : Fin (d + 1) → ℝ => g (Fin.tail y)) = (g ∘ Prod.snd) ∘ L := rfl
  have h2 : L (Pi.single 0 1) = (1, 0) := by
    have h0 : (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ) 0 = 1 := Pi.single_eq_same _ _
    have hs : ∀ j : Fin d, (Pi.single 0 (1 : ℝ) : Fin (d + 1) → ℝ) j.succ = 0 :=
      fun j => Pi.single_eq_of_ne (Fin.succ_ne_zero j) 1
    exact Prod.ext h0 (funext hs)
  rw [partialDeriv, e1, L.comp_right_fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, h2]
  by_cases h : DifferentiableAt ℝ (g ∘ Prod.snd) (L e)
  · have hk : HasDerivAt (fun s : ℝ => (s, (L e).2)) ((1 : ℝ), (0 : Fin d → ℝ)) (L e).1 :=
      (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
    have hc := h.hasFDerivAt.comp_hasDerivAt (L e).1 hk
    exact hc.unique (hasDerivAt_const (L e).1 (g (L e).2))
  · rw [fderiv_zero_of_not_differentiableAt h, zero_apply]

theorem spatialGradient_comp_tail (f : (Fin 3 → ℝ) → ℝ) (e : Fin 4 → ℝ) :
    spatialGradient (fun y => f (Fin.tail y)) e = vecGrad f (Fin.tail e) :=
  funext fun i => partialDeriv_succ_comp_tail f i e

theorem spatialDiv_comp_tail (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (e : Fin 4 → ℝ) :
    spatialDiv (fun y => F (Fin.tail y)) e = vecDiv F (Fin.tail e) :=
  Finset.sum_congr rfl fun i _ => partialDeriv_succ_comp_tail (fun z => F z i) i e

theorem spatialCurl_comp_tail (F : (Fin 3 → ℝ) → Fin 3 → ℝ) (e : Fin 4 → ℝ) :
    spatialCurl (fun y => F (Fin.tail y)) e = vecCurl F (Fin.tail e) := by
  have h : ∀ (i j : Fin 3), partialDeriv i.succ (fun y => F (Fin.tail y) j) e
      = partialDeriv i (fun z => F z j) (Fin.tail e) :=
    fun i j => partialDeriv_succ_comp_tail (fun z => F z j) i e
  have h1 : (1 : Fin 4) = (0 : Fin 3).succ := rfl
  have h2 : (2 : Fin 4) = (1 : Fin 3).succ := rfl
  have h3 : (3 : Fin 4) = (2 : Fin 3).succ := rfl
  simp only [spatialCurl, vecCurl, h1, h2, h3, h]

/-- At a fixed time the spatial divergence is the divergence of the field at that time. -/
theorem spatialDiv_vecCons {F : (Fin 4 → ℝ) → Fin 3 → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F (vecCons t x)) :
    spatialDiv F (vecCons t x) = vecDiv (fun w => F (vecCons t w)) x :=
  Finset.sum_congr rfl fun i _ =>
    (partialDeriv_comp_cons (F := fun y => F y i) (differentiableAt_pi.1 hF i) i).symm

/-- At a fixed time the spatial curl is the curl of the field at that time. -/
theorem spatialCurl_vecCons {F : (Fin 4 → ℝ) → Fin 3 → ℝ} {t : ℝ} {x : Fin 3 → ℝ}
    (hF : DifferentiableAt ℝ F (vecCons t x)) :
    spatialCurl F (vecCons t x) = vecCurl (fun w => F (vecCons t w)) x := by
  have h : ∀ i j : Fin 3, partialDeriv i (fun w => F (vecCons t w) j) x
      = partialDeriv i.succ (fun y => F y j) (vecCons t x) :=
    fun i j => partialDeriv_comp_cons (F := fun y => F y j) (differentiableAt_pi.1 hF j) i
  simp only [spatialCurl, vecCurl, h, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 from rfl]

/-! ### Identities that follow from the ones on spacetime -/

theorem convectiveDeriv_comp_tail (a F : (Fin 3 → ℝ) → Fin 3 → ℝ) (e : Fin 4 → ℝ) :
    convectiveDeriv (fun y => a (Fin.tail y)) (fun y => F (Fin.tail y)) e
      = vecAdvect a F (Fin.tail e) :=
  funext fun i => Finset.sum_congr rfl fun j _ =>
    congrArg (_ * ·) (partialDeriv_succ_comp_tail (fun z => F z i) j e)

/-- `∇ × (a × b) = a ∇·b - b ∇·a + (b·∇) a - (a·∇) b`. -/
theorem vecCurl_cross (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b x) :
    vecCurl (fun y => a y ⨯₃ b y) x
      = vecDiv b x • a x - vecDiv a x • b x + vecAdvect b a x - vecAdvect a b x := by
  set e : Fin 4 → ℝ := Fin.cons 0 x with he
  have ht : Fin.tail e = x := Fin.tail_cons _ _
  have hd : ∀ {F : (Fin 3 → ℝ) → Fin 3 → ℝ}, DifferentiableAt ℝ F x →
      DifferentiableAt ℝ (fun y : Fin 4 → ℝ => F (Fin.tail y)) e := fun hF =>
    (ht.symm ▸ hF).comp e ((contDiff_tail (n := 1)).differentiable one_ne_zero e)
  have h := spatialCurl_cross (hd ha) (hd hb)
  rwa [spatialCurl_comp_tail (fun z => a z ⨯₃ b z), spatialDiv_comp_tail, spatialDiv_comp_tail,
    convectiveDeriv_comp_tail, convectiveDeriv_comp_tail, ht] at h

/-- `∇·(∇ × F) = 0` for a `C²` field. -/
theorem vecDiv_vecCurl (hF : ContDiff ℝ 2 F) (x : Fin 3 → ℝ) : vecDiv (vecCurl F) x = 0 := by
  have h := spatialDiv_spatialCurl (F := fun y => F (Fin.tail y))
    (hF.comp contDiff_tail) (Fin.cons 0 x)
  have e : spatialCurl (fun y => F (Fin.tail y)) = fun y => vecCurl F (Fin.tail y) :=
    funext (spatialCurl_comp_tail F)
  rwa [e, spatialDiv_comp_tail, Fin.tail_cons] at h

/-- `∇ × ∇f = 0` for a `C²` function. -/
theorem vecCurl_vecGrad (hf : ContDiff ℝ 2 f) (x : Fin 3 → ℝ) : vecCurl (vecGrad f) x = 0 := by
  have h := spatialCurl_spatialGradient (f := fun y => f (Fin.tail y))
    (hf.comp contDiff_tail) (Fin.cons 0 x)
  have e : spatialGradient (fun y => f (Fin.tail y)) = fun y => vecGrad f (Fin.tail y) :=
    funext (spatialGradient_comp_tail f)
  rwa [e, spatialCurl_comp_tail, Fin.tail_cons] at h

end PhysicsMath.Mathematics
