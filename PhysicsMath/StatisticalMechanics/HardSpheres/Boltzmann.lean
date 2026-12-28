module

public import PhysicsMath.StatisticalMechanics.HardSpheres.Hierarchy
public import PhysicsMath.StatisticalMechanics.KineticTheory.CollisionOperator

/-!
# The collision term of the hierarchy and the Boltzmann collision operator

If the density of two spheres in contact factorizes, `f⁽²⁾(x, v, x + εω, w) = f(x, v) f(x, w)` —
molecular chaos, with the shift `εω` of the position neglected — then the collision term of the
first equation of the hierarchy (`bbgky_one`) is that of the weak Boltzmann equation with the hard
sphere kernel of diameter `ε`,

`ε² collisionTerm = ∫ dx ∫ Q(f_x, f_x)(v) φ(x, v) dv`.

Since that kernel is `ε²` times the kernel of diameter one, the collision term of `bbgky_one`,
`(N - 1) ε²` times `collisionTerm`, is `(N - 1) ε²` times the Boltzmann term of diameter one. It
has the limit of the Boltzmann equation if `N ε²` has a limit.

That `f⁽²⁾` factorizes is not proved here (it is the content of Lanford's theorem, in the limit,
and only before collisions), and is not used elsewhere.

## Main results
- `sq_mul_collisionTerm_factorized`: the identity above

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer,
  1994
-/

@[expose] public section

open MeasureTheory Set Filter Matrix PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.KineticTheory

namespace PhysicsMath.StatisticalMechanics.HardSpheres

variable {ε : ℝ} {f : Space3 → Velocity → ℝ} {φ : State 1 → ℝ}

private theorem collide_neg (n v w : Velocity) : collide (-n) v w = collide n v w := by
  simp only [collide, dotProduct_neg, neg_smul, smul_neg, neg_neg]

private theorem abs_dotProduct_sub_le {v w n : Velocity} (hn : n ⬝ᵥ n = 1) :
    |(v - w) ⬝ᵥ n| ≤ radius v + radius w := by
  have h : ((v - w) ⬝ᵥ n) ^ 2 ≤ radiusSq (v - w) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v - w) n
    have h1 : ∑ i, n i ^ 2 = 1 := by simpa only [dotProduct, sq] using hn
    rwa [h1, mul_one] at h
  refine (Real.abs_le_sqrt h).trans ?_
  have h2 := radius_add_le v (-w)
  rwa [radius_neg, ← sub_eq_add_neg] at h2

/-- The weak form of the hard sphere collision operator with the loss of `ψ` in each collision,
as in the hierarchy. -/
private theorem integral_collisionOperator_hardSphere_mul (ε : ℝ) {g ψ : Velocity → ℝ}
    (hg : Measurable g)
    (hint : Integrable (fun p : CollisionSpace =>
      (1 + radius p.1.1 + radius p.1.2) * (g p.1.1 * g p.1.2)) collisionMeasure)
    (hψ : Measurable ψ) {C : ℝ} (hC : ∀ v, |ψ v| ≤ C) :
    Integrable (fun p : CollisionSpace => ε ^ 2 * max ((p.1.1 - p.1.2) ⬝ᵥ p.2) 0
        * (ψ (collide p.2 p.1.1 p.1.2).1 - ψ p.1.1) * (g p.1.1 * g p.1.2)) collisionMeasure
      ∧ ∫ v, collisionOperator (hardSphereKernel ε) g v * ψ v
        = ∫ p, ε ^ 2 * max ((p.1.1 - p.1.2) ⬝ᵥ p.2) 0
            * (ψ (collide p.2 p.1.1 p.1.2).1 - ψ p.1.1) * (g p.1.1 * g p.1.2)
            ∂collisionMeasure := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set B : CollisionSpace → ℝ := fun p => hardSphereKernel ε (p.1.1 - p.1.2) p.2 with hB
  set gg : CollisionSpace → ℝ := fun p => g p.1.1 * g p.1.2 with hgg
  have hv : Measurable fun p : CollisionSpace => p.1.1 := measurable_fst.comp measurable_fst
  have hw : Measurable fun p : CollisionSpace => p.1.2 := measurable_snd.comp measurable_fst
  have hggm : Measurable gg := (hg.comp hv).mul (hg.comp hw)
  have hBm : Measurable B :=
    (isCollisionKernel_hardSphereKernel ε).measurable.comp
      ((hv.sub hw).prodMk measurable_snd)
  have hc1 : Measurable fun p : CollisionSpace => (collide p.2 p.1.1 p.1.2).1 :=
    measurable_fst.comp continuous_collide.measurable
  -- every integrand with the kernel and two values of the density is integrable
  have key : ∀ (K Ψ : CollisionSpace → ℝ), Measurable K → Measurable Ψ →
      (∀ p : CollisionSpace, p.2 ⬝ᵥ p.2 = 1 → |K p| ≤ ε ^ 2 * (radius p.1.1 + radius p.1.2)) →
      (∀ p, |Ψ p| ≤ 2 * C) → Integrable (fun p => K p * Ψ p * gg p) collisionMeasure := by
    intro K Ψ hK hΨ hKb hΨb
    refine (hint.norm.const_mul (ε ^ 2 * (2 * C))).mono'
      ((hK.mul hΨ).mul hggm).aestronglyMeasurable ?_
    refine ae_unit_collisionMeasure.mono fun p hp => ?_
    have h1 : 0 ≤ radius p.1.1 + radius p.1.2 := add_nonneg (radius_nonneg _) (radius_nonneg _)
    have h2 : radius p.1.1 + radius p.1.2 ≤ |1 + radius p.1.1 + radius p.1.2| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    simp only [Real.norm_eq_abs, abs_mul]
    calc |K p| * |Ψ p| * |gg p|
        ≤ ε ^ 2 * |1 + radius p.1.1 + radius p.1.2| * (2 * C) * |gg p| := by
          gcongr
          · exact (hKb p hp).trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg ε))
          · exact hΨb p
      _ = ε ^ 2 * (2 * C) * (|1 + radius p.1.1 + radius p.1.2| * |g p.1.1 * g p.1.2|) := by
          simp only [hgg]
          ring
      _ = _ := by rw [abs_mul (g p.1.1)]
  have hBb : ∀ p : CollisionSpace, p.2 ⬝ᵥ p.2 = 1 →
      |B p| ≤ ε ^ 2 * (radius p.1.1 + radius p.1.2) := by
    intro p hp
    have h1 := abs_dotProduct_sub_le (v := p.1.1) (w := p.1.2) hp
    have h0 : 0 ≤ ε ^ 2 / 2 := by positivity
    simp only [hB, hardSphereKernel, abs_mul, abs_abs, abs_of_nonneg h0]
    refine mul_le_mul (half_le_self (sq_nonneg ε)) h1 (abs_nonneg _) (sq_nonneg ε)
  have hψ1 : ∀ v, |ψ v| ≤ 2 * C := fun v => (hC v).trans (by linarith)
  have hL : Integrable (fun p => B p * ψ p.1.1 * gg p) collisionMeasure :=
    key B _ hBm (hψ.comp hv) hBb fun p => hψ1 _
  set H : CollisionSpace → ℝ := fun p => B p * ψ (collide p.2 p.1.1 p.1.2).1 * gg p with hHdef
  have hH : Integrable H collisionMeasure := key B _ hBm (hψ.comp hc1) hBb fun p => hψ1 _
  have hHm : Measurable H := (hBm.mul (hψ.comp hc1)).mul hggm
  -- the gain is the reversed collision
  have hgain : (fun p => collisionRate (hardSphereKernel ε) g p * ψ p.1.1)
      =ᵐ[collisionMeasure] fun p => H (collisionMap p) - B p * ψ p.1.1 * gg p := by
    refine ae_unit_collisionMeasure.mono fun p hp => ?_
    have hcc : collide p.2 (collide p.2 p.1.1 p.1.2).1 (collide p.2 p.1.1 p.1.2).2 = p.1 :=
      collide_collide hp p.1.1 p.1.2
    have hBc : B (collisionMap p) = B p := by
      have e : (collide p.2 p.1.1 p.1.2).1 - (collide p.2 p.1.1 p.1.2).2
          = (p.1.1 - p.1.2) - (2 * ((p.1.1 - p.1.2) ⬝ᵥ p.2)) • p.2 := by
        simp only [collide]
        module
      simp only [hB, collisionMap, e]
      exact (isCollisionKernel_hardSphereKernel ε).reflect _ _ hp
    have hHc : H (collisionMap p)
        = B p * ψ p.1.1 * (g (collide p.2 p.1.1 p.1.2).1 * g (collide p.2 p.1.1 p.1.2).2) := by
      simp only [hHdef, hBc]
      simp only [collisionMap, hgg, hcc]
    dsimp only
    rw [hHc]
    simp only [collisionRate, hB, hgg]
    ring
  have hHc : Integrable (fun p => H (collisionMap p)) collisionMeasure :=
    measurePreserving_collisionMap.integrable_comp_of_integrable hH
  have hcol : IsCollisionIntegrable (hardSphereKernel ε) g ψ :=
    (hHc.sub hL).congr hgain.symm
  have hmax : Integrable (fun p : CollisionSpace => ε ^ 2 * max ((p.1.1 - p.1.2) ⬝ᵥ p.2) 0
      * (ψ (collide p.2 p.1.1 p.1.2).1 - ψ p.1.1) * gg p) collisionMeasure := by
    refine key (fun p => ε ^ 2 * max ((p.1.1 - p.1.2) ⬝ᵥ p.2) 0) _ ?_
      ((hψ.comp hc1).sub (hψ.comp hv)) (fun p hp => ?_) fun p => ?_
    · have hd : Measurable fun p : CollisionSpace => (p.1.1 - p.1.2) ⬝ᵥ p.2 := by
        have hc : Continuous fun p : CollisionSpace => (p.1.1 - p.1.2) ⬝ᵥ p.2 := by
          unfold dotProduct
          fun_prop
        exact hc.measurable
      exact (hd.max measurable_const).const_mul _
    · rw [abs_mul, abs_of_nonneg (sq_nonneg ε), abs_of_nonneg (le_max_right _ _)]
      refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (sq_nonneg ε)
      · exact (le_abs_self _).trans (abs_dotProduct_sub_le hp)
      · exact add_nonneg (radius_nonneg _) (radius_nonneg _)
    · exact (abs_sub _ _).trans ((add_le_add (hC _) (hC _)).trans_eq (two_mul C).symm)
  refine ⟨hmax, ?_⟩
  have hdiff : Integrable (fun p => H p - B p * ψ p.1.1 * gg p) collisionMeasure := hH.sub hL
  have hcm : ∫ p, H (collisionMap p) ∂collisionMeasure = ∫ p, H p ∂collisionMeasure := by
    conv_rhs => rw [← measurePreserving_collisionMap.map_eq]
    rw [integral_map measurable_collisionMap.aemeasurable hHm.aestronglyMeasurable]
  have h1 : ∫ v, collisionOperator (hardSphereKernel ε) g v * ψ v
      = ∫ p, (H p - B p * ψ p.1.1 * gg p) ∂collisionMeasure := by
    rw [integral_collisionOperator_mul hcol, integral_congr_ae hgain, integral_sub hHc hL,
      integral_sub hH hL, hcm]
  rw [h1]
  -- the kernel `ε²/2 |g·n|` may be replaced by `ε² (g·n)₊`
  unfold collisionMeasure at hdiff hmax ⊢
  rw [integral_prod _ hdiff, integral_prod _ hmax]
  refine integral_congr_ae ?_
  filter_upwards [hmax.prod_right_ae] with q hq
  set F : Velocity → ℝ := fun n => (ψ (collide n q.1 q.2).1 - ψ q.1) * (g q.1 * g q.2) with hF
  have hFeven : ∀ n, F (-n) = F n := fun n => by simp only [hF, collide_neg]
  have hFint : Integrable (fun n => max ((q.1 - q.2) ⬝ᵥ n) 0 * F n) (sphereMeasure 3) := by
    have hFm : Measurable F := by
      have h : Measurable fun n : Velocity => (collide n q.1 q.2).1 :=
        hc1.comp (measurable_const.prodMk measurable_id)
      exact ((hψ.comp h).sub_const _).mul_const _
    have hd : Continuous fun n : Velocity => (q.1 - q.2) ⬝ᵥ n := by
      unfold dotProduct
      fun_prop
    refine Integrable.mono' (g := fun _ => (radius q.1 + radius q.2) * (2 * C * |g q.1 * g q.2|))
      (integrable_const _) ((hd.measurable.max measurable_const).mul hFm).aestronglyMeasurable ?_
    refine ae_dotProduct_self_eq_one.mono fun n hn => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
    refine mul_le_mul (max_le ((le_abs_self _).trans (abs_dotProduct_sub_le hn))
      (add_nonneg (radius_nonneg _) (radius_nonneg _))) ?_ (abs_nonneg _)
      (add_nonneg (radius_nonneg _) (radius_nonneg _))
    simp only [hF]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans ((add_le_add (hC _) (hC _)).trans_eq (two_mul C).symm)) (abs_nonneg _)
  have e1 : ∀ n, H (q, n) - B (q, n) * ψ q.1 * gg (q, n)
      = hardSphereKernel ε (q.1 - q.2) n * F n := fun n => by
    simp only [hHdef, hB, hgg, hF]
    ring
  have e2 : ∀ n, ε ^ 2 * max ((q.1 - q.2) ⬝ᵥ n) 0 * (ψ (collide n q.1 q.2).1 - ψ q.1)
      * gg (q, n) = ε ^ 2 * max ((q.1 - q.2) ⬝ᵥ n) 0 * F n := fun n => by
    simp only [hgg, hF]
    ring
  simp only [e1, e2]
  exact integral_hardSphereKernel_mul_even ε (q.1 - q.2) hFeven hFint

/-- **The collision term for a factorized density** is that of the Boltzmann equation for hard
spheres of diameter `ε`, in weak form. -/
theorem sq_mul_collisionTerm_factorized (ε : ℝ)
    (hf : Measurable fun p : Space3 × Velocity => f p.1 p.2)
    (hint : Integrable fun p : Space3 × (Velocity × Velocity) =>
      (1 + radius p.2.1 + radius p.2.2) * (f p.1 p.2.1 * f p.1 p.2.2))
    (hφ : Measurable φ) {C : ℝ} (hC : ∀ a, |φ a| ≤ C) :
    ε ^ 2 * collisionTerm ε 0
        (fun w => f (w 0).1 (w 0).2 * f (w 0).1 (w 1).2) φ
      = ∫ x, ∫ v, collisionOperator (hardSphereKernel ε) (f x) v * φ (fun _ => (x, v)) := by
  set ψ : Space3 → Velocity → ℝ := fun x v => φ (fun _ => (x, v)) with hψ
  have hψm : ∀ x, Measurable (ψ x) := fun x =>
    hφ.comp (Measurable.of_eval fun _ => measurable_prodMk_left)
  set G : Space3 × CollisionSpace → ℝ := fun q => ε ^ 2
    * max ((q.2.1.1 - q.2.1.2) ⬝ᵥ q.2.2) 0
    * (ψ q.1 (collide q.2.2 q.2.1.1 q.2.1.2).1 - ψ q.1 q.2.1.1)
    * (f q.1 q.2.1.1 * f q.1 q.2.1.2) with hG
  have hW : ∀ᵐ x : Space3, Integrable (fun p : CollisionSpace =>
      (1 + radius p.1.1 + radius p.1.2) * (f x p.1.1 * f x p.1.2)) collisionMeasure := by
    rw [Measure.volume_eq_prod] at hint
    refine hint.prod_right_ae.mono fun x hx => ?_
    rw [Measure.volume_eq_prod] at hx
    exact hx.comp_fst (sphereMeasure 3)
  have hfx : ∀ x, Measurable (f x) := fun x => hf.comp measurable_prodMk_left
  have hGx := hW.mono fun x hx => integral_collisionOperator_hardSphere_mul ε (hfx x) hx
    (hψm x) (C := C) fun v => hC _
  have : SFinite collisionMeasure := by
    unfold collisionMeasure
    apply Measure.prod.instSFinite
  -- the integrability on the positions and velocities together
  have hGint : Integrable G (volume.prod collisionMeasure) := by
    have hWint : Integrable (fun q : Space3 × CollisionSpace =>
        (1 + radius q.2.1.1 + radius q.2.1.2) * (f q.1 q.2.1.1 * f q.1 q.2.1.2))
        (volume.prod collisionMeasure) := by
      have h1 := hint.comp_fst (sphereMeasure 3)
      rw [Measure.volume_eq_prod, Measure.volume_eq_prod] at h1
      exact ((measurePreserving_prodAssoc (volume : Measure Space3)
        ((volume : Measure Velocity).prod (volume : Measure Velocity))
        (sphereMeasure 3)).integrable_comp_emb MeasurableEquiv.prodAssoc.measurableEmbedding).1 h1
    have hGm : Measurable G := by
      have hv : Measurable fun q : Space3 × CollisionSpace => q.2.1.1 := by fun_prop
      have hw : Measurable fun q : Space3 × CollisionSpace => q.2.1.2 := by fun_prop
      have hc : Measurable fun q : Space3 × CollisionSpace =>
          (collide q.2.2 q.2.1.1 q.2.1.2).1 :=
        measurable_fst.comp (continuous_collide.measurable.comp measurable_snd)
      have hd : Measurable fun q : Space3 × CollisionSpace => (q.2.1.1 - q.2.1.2) ⬝ᵥ q.2.2 := by
        have h : Continuous fun q : Space3 × CollisionSpace => (q.2.1.1 - q.2.1.2) ⬝ᵥ q.2.2 := by
          unfold dotProduct
          fun_prop
        exact h.measurable
      have hψc : Measurable fun q : Space3 × CollisionSpace =>
          ψ q.1 (collide q.2.2 q.2.1.1 q.2.1.2).1 :=
        hφ.comp (Measurable.of_eval fun _ => measurable_fst.prodMk hc)
      have hψv : Measurable fun q : Space3 × CollisionSpace => ψ q.1 q.2.1.1 :=
        hφ.comp (Measurable.of_eval fun _ => measurable_fst.prodMk hv)
      exact (((hd.max measurable_const).const_mul _).mul (hψc.sub hψv)).mul
        ((hf.comp (measurable_fst.prodMk hv)).mul (hf.comp (measurable_fst.prodMk hw)))
    refine (hWint.norm.const_mul (ε ^ 2 * (2 * C))).mono' hGm.aestronglyMeasurable ?_
    refine (Measure.quasiMeasurePreserving_snd.ae ae_unit_collisionMeasure).mono fun q hq => ?_
    have h1 : 0 ≤ radius q.2.1.1 + radius q.2.1.2 :=
      add_nonneg (radius_nonneg _) (radius_nonneg _)
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    have h2 : max ((q.2.1.1 - q.2.1.2) ⬝ᵥ q.2.2) 0 ≤ |1 + radius q.2.1.1 + radius q.2.1.2| := by
      refine le_trans (max_le ((le_abs_self _).trans (abs_dotProduct_sub_le hq)) h1) ?_
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h3 : |ψ q.1 (collide q.2.2 q.2.1.1 q.2.1.2).1 - ψ q.1 q.2.1.1| ≤ 2 * C :=
      (abs_sub _ _).trans ((add_le_add (hC _) (hC _)).trans_eq (two_mul C).symm)
    simp only [hG, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ε),
      abs_of_nonneg (le_max_right ((q.2.1.1 - q.2.1.2) ⬝ᵥ q.2.2) 0)]
    calc ε ^ 2 * max ((q.2.1.1 - q.2.1.2) ⬝ᵥ q.2.2) 0
          * |ψ q.1 (collide q.2.2 q.2.1.1 q.2.1.2).1 - ψ q.1 q.2.1.1|
          * (|f q.1 q.2.1.1| * |f q.1 q.2.1.2|)
        ≤ ε ^ 2 * |1 + radius q.2.1.1 + radius q.2.1.2| * (2 * C)
            * (|f q.1 q.2.1.1| * |f q.1 q.2.1.2|) := by gcongr
      _ = _ := by ring
  have hR : ∫ x, ∫ v, collisionOperator (hardSphereKernel ε) (f x) v * ψ x v
      = ∫ q, G q ∂volume.prod collisionMeasure := by
    rw [integral_prod _ hGint]
    exact integral_congr_ae (hGx.mono fun x hx => hx.2)
  rw [hR]
  -- the same integral in the variables of the hierarchy
  set T : (Space3 × Velocity) × (Velocity × Velocity) → Space3 × CollisionSpace :=
    fun r => (r.1.1, ((r.1.2, r.2.1), r.2.2)) with hT
  have hTmp : MeasurePreserving T
      (((volume : Measure Space3).prod (volume : Measure Velocity)).prod
        ((volume : Measure Velocity).prod (sphereMeasure 3)))
      (volume.prod collisionMeasure) := by
    have h1 := measurePreserving_prodAssoc (volume : Measure Space3) (volume : Measure Velocity)
      ((volume : Measure Velocity).prod (sphereMeasure 3))
    have h2 := (MeasurePreserving.id (volume : Measure Space3)).prod
      (measurePreserving_prodAssoc (volume : Measure Velocity) (volume : Measure Velocity)
        (sphereMeasure 3)).symm
    exact h2.comp h1
  have hTe : MeasurableEmbedding T :=
    ((MeasurableEquiv.prodAssoc.trans ((MeasurableEquiv.refl Space3).prodCongr
      MeasurableEquiv.prodAssoc.symm) :
        (Space3 × Velocity) × (Velocity × Velocity) ≃ᵐ Space3 × CollisionSpace)).measurableEmbedding
  have hint' := (hTmp.integrable_comp_emb hTe).2 hGint
  have hfub := integral_prod _ hint'
  simp only [Function.comp_apply] at hfub
  rw [← hTmp.integral_comp hTe, hfub, ← Measure.volume_eq_prod,
    ← (volume_preserving_funUnique (Fin 1) Particle).integral_comp', collisionTerm,
    ← integral_const_mul]
  have hsec := (volume_preserving_funUnique (Fin 1) Particle).quasiMeasurePreserving.ae
    (Measure.volume_eq_prod Space3 Velocity ▸ hint'.prod_right_ae)
  refine integral_congr_ae (hsec.mono fun a ha => ?_)
  have ha0 : MeasurableEquiv.funUnique (Fin 1) Particle a = a 0 := rfl
  dsimp only
  rw [ha0] at ha ⊢
  have hfub2 := integral_prod _ ha
  simp only [Function.comp_apply] at hfub2
  rw [hfub2, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun n => ?_)
  have e1 : a = fun _ => ((a 0).1, (a 0).2) :=
    funext fun i => congrArg a (Subsingleton.elim i 0)
  have e2 : afterAdded a 0 w n = fun _ => ((a 0).1, (collide n (a 0).2 w).1) := by
    funext i
    rw [Subsingleton.elim i 0, afterAdded, Function.update_self]
    refine Prod.ext rfl ?_
    have h : (w - (a 0).2) ⬝ᵥ n = -(((a 0).2 - w) ⬝ᵥ n) := by
      rw [← neg_dotProduct, neg_sub]
    simp only [collide, h, neg_smul, ← sub_eq_add_neg]
  have e3 : -((w - (a 0).2) ⬝ᵥ n) = ((a 0).2 - w) ⬝ᵥ n := by
    rw [← neg_dotProduct, neg_sub]
  have e4 : φ a = ψ (a 0).1 (a 0).2 := congrArg φ e1
  have e5 : addSphere ε a 0 w n 0 = a 0 := rfl
  have e6 : (addSphere ε a 0 w n 1).2 = w := rfl
  have e7 : φ (afterAdded a 0 w n) = ψ (a 0).1 (collide n (a 0).2 w).1 := congrArg φ e2
  dsimp only
  rw [e3, e4, e5, e6, e7]
  simp only [hG, hT]
  ring

end PhysicsMath.StatisticalMechanics.HardSpheres
