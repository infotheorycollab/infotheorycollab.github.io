import InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.NonCssRateCeilings
import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogAsymptotics

/-!
# End-to-End Closure of Theorem 1(b) (`thm:rate-ceilings`)

Wires `ExistsBinaryStabilizerCode n k d w` (with `d_n / ln n → ∞`) directly through:
1. `lem_quantum_deletion` (weighted quantum deletion),
2. `A3, A4, A5` + `V_sel` + `lem_graph_moore` (`I5, I6, budget, origin`),
3. Single-site syndrome-basis extension `P` (`H|_{∏ U_full}` surjective),
4. Coordinate-aligned `SiteCode` instances for `W_J` (`siteCode_I3_from_deletion` → `I3`) and
   `W_J^0` (`siteCode_WJ0_LP_rows` → `I4, I7, I8, I9'', I10–I13`),
5. `RateDual.{dual_three, dual_four, dual_wide}` and `RateCeilings.thm_rate_ceilings_noncss_limsup`,

proving the full end-to-end asymptotic non-CSS rate ceilings of Theorem 1(b):
- `w = 3`: `limsup (k_n / n) ≤ 0`,
- `w = 4`: `limsup (k_n / n) ≤ 5 / 42`,
- `w ≥ 5`: `limsup (k_n / n) ≤ (w - 3) * (w - 2) / (w^2 + 1)`.
-/

noncomputable section

open scoped BigOperators Matrix
open Filter Topology

namespace InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.NonCssRateCeilingsEndToEnd

open InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.WeightedDeletion
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.IncidenceMoore
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.SuperlogConverses
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateDual
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.RateCeilings
open InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.NonCssRateCeilings

/-! ### 1. Symplectic Nondegeneracy & Single-Site Syndrome Basis Extension -/

/-- Binary symplectic inner product on a single qubit `(ZMod 2 × ZMod 2)`. -/
def symp1 (u v : ZMod 2 × ZMod 2) : ZMod 2 := u.1 * v.2 + u.2 * v.1

/-- Single-qubit symplectic orthogonal complement `U^⊥ ≤ ZMod 2 × ZMod 2`. -/
def symp1Perp (U : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) : Submodule (ZMod 2) (ZMod 2 × ZMod 2) where
  carrier := {v | ∀ u ∈ U, symp1 u v = 0}
  zero_mem' := fun _ _ => by simp [symp1]
  add_mem' := fun {a b} ha hb u hu => by
    simp only [Set.mem_ofPred_eq, symp1, Prod.fst_add, Prod.snd_add] at ha hb ⊢
    calc u.1 * (a.2 + b.2) + u.2 * (a.1 + b.1)
        = (u.1 * a.2 + u.2 * a.1) + (u.1 * b.2 + u.2 * b.1) := by ring
      _ = 0 + 0 := by rw [ha u hu, hb u hu]
      _ = 0 := zero_add 0
  smul_mem' := fun c {a} ha u hu => by
    simp only [Set.mem_ofPred_eq, symp1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at ha ⊢
    calc u.1 * (c * a.2) + u.2 * (c * a.1) = c * (u.1 * a.2 + u.2 * a.1) := by ring
      _ = c * 0 := by rw [ha u hu]
      _ = 0 := mul_zero c

lemma finrank_symp1Perp (U : Submodule (ZMod 2) (ZMod 2 × ZMod 2)) :
    Module.finrank (ZMod 2) (symp1Perp U) + Module.finrank (ZMod 2) U = 2 := by
  classical
  have hle2 : Module.finrank (ZMod 2) U ≤ 2 := by
    have := Submodule.finrank_le U
    simpa [Module.finrank_prod, Module.finrank_self] using this
  by_cases h0 : Module.finrank (ZMod 2) U = 0
  · have hbot : U = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro x hx; by_contra hne
      have h1 : 1 ≤ Module.finrank (ZMod 2) U :=
        (finrank_span_singleton (K := ZMod 2) hne) ▸
          Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      omega
    have htop : symp1Perp U = ⊤ := by
      ext v; simp [symp1Perp, hbot, symp1]
    rw [h0, htop, add_zero]
    simp [Module.finrank_prod, Module.finrank_self]
  · by_cases h2 : Module.finrank (ZMod 2) U = 2
    · have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq (by
        simpa [Module.finrank_prod, Module.finrank_self] using h2)
      have hbot : symp1Perp U = ⊥ := by
        ext ⟨a, b⟩
        simp only [Submodule.mem_bot, symp1Perp, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, htop, Submodule.mem_top, true_implies]
        constructor
        · intro h
          have h1 := h (1, 0)
          have h2' := h (0, 1)
          simp [symp1] at h1 h2'
          exact Prod.ext h2' h1
        · intro h u
          rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
          simp [symp1]
      rw [h2, hbot, finrank_bot, zero_add]
    · have h1 : Module.finrank (ZMod 2) U = 1 := by omega
      have hne_bot : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at h1; omega
      obtain ⟨p, hpU, hp0⟩ : ∃ p ∈ U, p ≠ 0 := by
        by_contra hnone; push Not at hnone; apply hne_bot; rw [Submodule.eq_bot_iff]; exact hnone
      have hU_eq : U = Submodule.span (ZMod 2) {p} := by
        symm
        apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpU))
        rw [finrank_span_singleton hp0, h1]
      have hperp_eq : symp1Perp U = U := by
        ext ⟨a, b⟩
        rw [hU_eq]
        simp only [symp1Perp, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
          Set.mem_ofPred_eq, Submodule.mem_span_singleton]
        rcases p with ⟨px, pz⟩
        constructor
        · intro h
          have hp := h (px, pz) ⟨1, one_smul _ _⟩
          simp only [symp1] at hp
          fin_cases px <;> fin_cases pz <;> fin_cases a <;> fin_cases b
          all_goals first
            | exact absurd rfl hp0
            | exact ⟨0, by decide⟩
            | exact ⟨1, by decide⟩
            | (exfalso; revert hp; decide)
        · rintro ⟨c, hc⟩ u ⟨d, rfl⟩
          rw [← hc]
          simp only [symp1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          have hz2 : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
          calc d * px * (c * pz) + d * pz * (c * px) = (d * c * px * pz) + (d * c * px * pz) := by ring
            _ = 0 := hz2 _
      rw [hperp_eq, h1]

/-- For linearly independent `R : Fin s → Pauli m`, the syndrome linear map
`syndromeLin R : Pauli m →ₗ[ZMod 2] (Fin s → ZMod 2)` is surjective! -/
def syndromeLin {m s : ℕ} (R : Fin s → Pauli m) : Pauli m →ₗ[ZMod 2] (Fin s → ZMod 2) where
  toFun := syndrome R
  map_add' u v := funext fun a => symp_add_right (R a) u v
  map_smul' c u := funext fun a => symp_smul_right c (R a) u

lemma syndromeLin_surjective {m s : ℕ} {R : Fin s → Pauli m} (hli : LinearIndependent (ZMod 2) R) :
    Function.Surjective (syndromeLin R) := by
  classical
  let M : Matrix (Fin s) (Fin m ⊕ Fin m) (ZMod 2) := fun a j =>
    match j with
    | Sum.inl q => (R a).2 q
    | Sum.inr q => (R a).1 q
  have hM_li : LinearIndependent (ZMod 2) (fun a : Fin s => M a) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    apply Fintype.linearIndependent_iff.mp hli c
    apply Prod.ext <;> funext q
    · have h := congrFun hc (Sum.inr q)
      simpa [M, Prod.fst_sum, Finset.sum_apply, smul_eq_mul] using h
    · have h := congrFun hc (Sum.inl q)
      simpa [M, Prod.snd_sum, Finset.sum_apply, smul_eq_mul] using h
  have hrank : M.rank = s := by
    rw [Matrix.rank_eq_finrank_span_row]
    have := linearIndependent_iff_card_eq_finrank_span.mp hM_li
    rw [Fintype.card_fin] at this
    exact this.symm
  let e : Pauli m →ₗ[ZMod 2] (Fin m ⊕ Fin m → ZMod 2) :=
    { toFun := fun v j => match j with | Sum.inl q => v.1 q | Sum.inr q => v.2 q
      map_add' := fun u v => funext fun j => by cases j <;> rfl
      map_smul' := fun c u => funext fun j => by cases j <;> rfl }
  have he_surj : Function.Surjective e := by
    intro f; refine ⟨(fun q => f (Sum.inl q), fun q => f (Sum.inr q)), funext fun j => by cases j <;> rfl⟩
  have hcomp : syndromeLin R = M.mulVecLin.comp e := by
    apply LinearMap.ext; intro v; funext a
    change symp (R a) v = (M *ᵥ e v) a
    simp only [symp, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, M, e, LinearMap.coe_mk, AddHom.coe_mk]
    rw [add_comm]
  have hrange_M : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← Matrix.rank, hrank, Module.finrank_pi, Fintype.card_fin]
  intro y
  have hy : y ∈ LinearMap.range M.mulVecLin := hrange_M ▸ Submodule.mem_top
  obtain ⟨f, hf⟩ := hy
  obtain ⟨v, rfl⟩ := he_surj f
  exact ⟨v, by rw [hcomp]; exact hf⟩

/-- Extending any subspace `W ≤ (Fin s → ZMod 2)` of codimension `k = s - finrank W` to `⊤`
using `k` single-site Paulis `P : Fin k → (Fin m × (ZMod 2 × ZMod 2))`! -/
lemma exists_single_site_extension {m s : ℕ} {R : Fin s → Pauli m}
    (hsurj : Function.Surjective (syndromeLin R)) :
    ∀ (k : ℕ) (W : Submodule (ZMod 2) (Fin s → ZMod 2)),
      Module.finrank (ZMod 2) W + k = s →
      ∃ P : Fin k → (Fin m × (ZMod 2 × ZMod 2)),
        (∀ i, (P i).2 ≠ 0) ∧
        W ⊔ Submodule.span (ZMod 2) (Set.range fun i => syndrome R (singlePauli (P i).1 (P i).2)) = ⊤ := by
  intro k
  induction k with
  | zero =>
    intro W hdim
    have htop : W = ⊤ := Submodule.eq_top_of_finrank_eq (by
      rw [Module.finrank_pi, Fintype.card_fin]; omega)
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, by rw [htop, top_sup_eq]⟩
  | succ k ih =>
    intro W hdim
    have hne_top : W ≠ ⊤ := fun h => by
      rw [h, finrank_top, Module.finrank_pi, Fintype.card_fin] at hdim; omega
    -- Some single-site Pauli `(q, p)` has `syndrome R (singlePauli q p) ∉ W`!
    have hex : ∃ qp : Fin m × (ZMod 2 × ZMod 2), syndrome R (singlePauli qp.1 qp.2) ∉ W := by
      by_contra hnone; push Not at hnone
      apply hne_top; rw [eq_top_iff]; intro y _
      obtain ⟨v, hv⟩ := hsurj y
      rw [← hv]
      have hv_sum : v = ∑ q : Fin m, singlePauli q (v.1 q, v.2 q) := by
        apply Prod.ext <;> funext q
        · simp only [Prod.fst_sum, Finset.sum_apply, singlePauli]
          rw [Finset.sum_eq_single q (fun q' _ hne => Pi.single_eq_of_ne (Ne.symm hne) _)
            (fun h => absurd (Finset.mem_univ q) h), Pi.single_eq_same]
        · simp only [Prod.snd_sum, Finset.sum_apply, singlePauli]
          rw [Finset.sum_eq_single q (fun q' _ hne => Pi.single_eq_of_ne (Ne.symm hne) _)
            (fun h => absurd (Finset.mem_univ q) h), Pi.single_eq_same]
      have hsyn_sum : syndromeLin R v = ∑ q : Fin m, syndrome R (singlePauli q (v.1 q, v.2 q)) := by
        conv_lhs => rw [hv_sum]
        rw [map_sum]; rfl
      rw [hsyn_sum]
      exact Submodule.sum_mem W fun q _ => hnone (q, (v.1 q, v.2 q))
    obtain ⟨qp0, hqp0⟩ := hex
    let W' := W ⊔ Submodule.span (ZMod 2) {syndrome R (singlePauli qp0.1 qp0.2)}
    have hdim' : Module.finrank (ZMod 2) W' = Module.finrank (ZMod 2) W + 1 := by
      have hinf : W ⊓ Submodule.span (ZMod 2) {syndrome R (singlePauli qp0.1 qp0.2)} = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro x hx
        obtain ⟨hxW, hxS⟩ := Submodule.mem_inf.mp hx
        rw [Submodule.mem_span_singleton] at hxS
        obtain ⟨c, rfl⟩ := hxS
        rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
        · simp
        · rw [one_smul] at hxW; exact absurd hxW hqp0
      have hne0 : syndrome R (singlePauli qp0.1 qp0.2) ≠ 0 := fun h0 => hqp0 (h0 ▸ W.zero_mem)
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq W
        (Submodule.span (ZMod 2) {syndrome R (singlePauli qp0.1 qp0.2)})
      rw [hinf, finrank_bot, add_zero, finrank_span_singleton hne0] at hmod
      exact hmod
    obtain ⟨P', hP'_ne, hP'⟩ := ih W' (by omega)
    have hqp0_ne : qp0.2 ≠ 0 := by
      intro h0
      apply hqp0
      have hsyn0 : syndrome R (singlePauli qp0.1 qp0.2) = 0 := by
        funext a; simp [syndrome, symp_single, h0]
      rw [hsyn0]; exact W.zero_mem
    let P : Fin (k + 1) → (Fin m × (ZMod 2 × ZMod 2)) := Fin.cons qp0 P'
    refine ⟨P, fun i => Fin.cases hqp0_ne hP'_ne i, ?_⟩
    rw [← hP', sup_assoc]
    congr 1
    ext x
    simp only [Submodule.mem_sup, Submodule.mem_span_singleton, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c 0 • syndrome R (singlePauli qp0.1 qp0.2), ⟨c 0, rfl⟩,
              ∑ i : Fin k, c i.succ • syndrome R (singlePauli (P' i).1 (P' i).2),
              ⟨fun i => c i.succ, rfl⟩, ?_⟩
      rw [Fin.sum_univ_succ]; rfl
    · rintro ⟨_, ⟨c0, rfl⟩, _, ⟨c, rfl⟩, rfl⟩
      refine ⟨Fin.cons c0 c, ?_⟩
      rw [Fin.sum_univ_succ]; rfl

/-- Given `R : Fin s → Pauli m`, a coordinate-aligned subspace `U`, and a subspace `K_sub ≤ (Fin s → ZMod 2)`
of dimension `≥ t` whose linear combinations of `R` are orthogonal to `inSiteSpace U`, there exists
a subset `kept : Finset (Fin s)` of original rows of `R` with:
- `kept.card + t ≤ s`,
- Every `w ∈ inSiteSpace U` orthogonal to `kept` is orthogonal to ALL of `R`! -/
lemma exists_row_basis_on_siteSpace {m s t : ℕ} (R : Fin s → Pauli m)
    (U : Fin m → Submodule (ZMod 2) (ZMod 2 × ZMod 2))
    (K_sub : Submodule (ZMod 2) (Fin s → ZMod 2))
    (ht : t ≤ Module.finrank (ZMod 2) K_sub)
    (hK_orth : ∀ c ∈ K_sub, ∀ w : Pauli m, inSiteSpace U w →
      symp (∑ a : Fin s, c a • R a) w = 0) :
    ∃ kept : Finset (Fin s),
      kept.card + t ≤ s ∧
      ∀ w : Pauli m, inSiteSpace U w → (∀ a ∈ kept, symp (R a) w = 0) →
        ∀ a : Fin s, symp (R a) w = 0 := by
  classical
  -- Linear map `Ψ : (Fin s → ZMod 2) →ₗ[ZMod 2] ((∀ q, U q) →ₗ[ZMod 2] ZMod 2)`
  let Ψ : (Fin s → ZMod 2) →ₗ[ZMod 2] ((∀ q : Fin m, U q) →ₗ[ZMod 2] ZMod 2) :=
    { toFun := fun c =>
        { toFun := fun w => ∑ a : Fin s, c a * symp (R a) (fun q => (w q).1.1, fun q => (w q).1.2)
          map_add' := fun w1 w2 => by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← mul_add, ← symp_add_right]; rfl
          map_smul' := fun r w => by
            simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            have h1 : symp (R a) (fun q => ((r • w) q).1.1, fun q => ((r • w) q).1.2) =
                r * symp (R a) (fun q => (w q).1.1, fun q => (w q).1.2) := by
              have heq : ((fun q => ((r • w) q).1.1, fun q => ((r • w) q).1.2) : Pauli m) =
                  r • (fun q => (w q).1.1, fun q => (w q).1.2) := by
                apply Prod.ext <;> funext q <;> rfl
              rw [heq, symp_smul_right]
            rw [h1]; ring }
      map_add' := fun c1 c2 => by
        apply LinearMap.ext; intro w
        change ∑ a : Fin s, (c1 a + c2 a) * _ = (∑ a : Fin s, c1 a * _) + (∑ a : Fin s, c2 a * _)
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => by ring
      map_smul' := fun r c => by
        apply LinearMap.ext; intro w; change ∑ a : Fin s, (r * c a) * _ = r * ∑ a : Fin s, c a * _
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring }
  have hK_ker : K_sub ≤ LinearMap.ker Ψ := by
    intro c hc
    rw [LinearMap.mem_ker]; apply LinearMap.ext; intro w
    have hw_in : inSiteSpace U (fun q => (w q).1.1, fun q => (w q).1.2) := fun q => (w q).2
    have h0 := hK_orth c hc _ hw_in
    rw [symp_sum_left] at h0
    simpa [Ψ, symp_smul_left] using h0
  have hrk_le : Module.finrank (ZMod 2) (LinearMap.range Ψ) + t ≤ s := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [Module.finrank_pi, Fintype.card_fin] at h1
    have h2 : t ≤ Module.finrank (ZMod 2) (LinearMap.ker Ψ) := ht.trans (Submodule.finrank_mono hK_ker)
    omega
  -- Extract a basis of `range Ψ` from `{Ψ (Pi.single a 1) | a : Fin s}`
  let φ (a : Fin s) := Ψ (Pi.single a 1)
  have hspan_range : Submodule.span (ZMod 2) (Set.range φ) = LinearMap.range Ψ := by
    ext f
    rw [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      have hc : c = ∑ a : Fin s, c a • Pi.single a (1 : ZMod 2) := by
        funext a; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hc]
      rw [map_sum]; simp only [map_smul, φ]
    · rintro ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      have hc : c = ∑ a : Fin s, c a • Pi.single a (1 : ZMod 2) := by
        funext a; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hc]
      rw [map_sum]; simp only [map_smul, φ]
  obtain ⟨B_set, hB_sub, hB_span, hB_li⟩ := exists_linearIndependent (ZMod 2) (Set.range φ)
  have hB_fin : B_set.Finite := (Set.finite_range φ).subset hB_sub
  let _ : Fintype B_set := hB_fin.fintype
  have hB_card : B_set.toFinset.card = Module.finrank (ZMod 2) (LinearMap.range Ψ) := by
    rw [← hspan_range, ← hB_span]
    have hrange_eq : Set.range (Subtype.val : B_set → _) = B_set := Subtype.range_val
    have := linearIndependent_iff_card_eq_finrank_span.mp hB_li
    rw [Set.finrank, hrange_eq] at this
    simpa [Set.toFinset_card] using this
  -- Pick one index `a ∈ Fin s` for each element `b ∈ B_set`
  have hpick : ∀ b ∈ B_set.toFinset, ∃ a : Fin s, φ a = b := fun b hb =>
    hB_sub (Set.mem_toFinset.mp hb)
  let kept : Finset (Fin s) := B_set.toFinset.attach.image fun b => (hpick b.1 b.2).choose
  refine ⟨kept, ?_, ?_⟩
  · have hle : kept.card ≤ B_set.toFinset.card :=
      (Finset.card_image_le).trans_eq (Finset.card_attach)
    omega
  · intro w hwU horth a
    have hmem : φ a ∈ Submodule.span (ZMod 2) B_set := by
      rw [hB_span]; exact Submodule.subset_span ⟨a, rfl⟩
    have hB_sub_img : B_set ⊆ φ '' (kept : Set (Fin s)) := by
      intro b hb
      have hb' : b ∈ B_set.toFinset := Set.mem_toFinset.mpr hb
      exact ⟨(hpick b hb').choose, Finset.mem_image.mpr ⟨⟨b, hb'⟩, Finset.mem_attach _ _, rfl⟩,
        (hpick b hb').choose_spec⟩
    have hmem' : φ a ∈ Submodule.span (ZMod 2) (φ '' (kept : Set (Fin s))) :=
      Submodule.span_mono hB_sub_img hmem
    let w' : ∀ q : Fin m, U q := fun q => ⟨(w.1 q, w.2 q), hwU q⟩
    have heval : ∀ f ∈ Submodule.span (ZMod 2) (φ '' (kept : Set (Fin s))), f w' = 0 := by
      intro f hf
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
      · rintro _ ⟨b, hb, rfl⟩
        simp only [φ, Ψ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.sum_eq_single b (fun a' _ hne => by simp [Pi.single_eq_of_ne hne])
          (fun h => absurd (Finset.mem_univ b) h)]
        simp only [Pi.single_eq_same, one_mul]
        exact horth b hb
      · simp
      · intro f1 f2 _ _ h1 h2; simp [h1, h2]
      · intro r f1 _ h1; simp [h1]
    have h0 := heval (φ a) hmem'
    simp only [φ, Ψ, LinearMap.coe_mk, AddHom.coe_mk] at h0
    rw [Finset.sum_eq_single a (fun a' _ hne => by simp [Pi.single_eq_of_ne hne])
      (fun h => absurd (Finset.mem_univ a) h)] at h0
    simpa [w'] using h0

/-! ### 2. End-to-End Assembly: `ExistsBinaryStabilizerCode` → `RateDual.Rows` → Theorem 1(b) -/

/-- Helper: block rank `r_q(kept')` of the `U_full`-syndrome matrix restricted to rows `kept'`. -/
def blockRank {m s : ℕ} (R : Fin s → Pauli m)
    (U_full : Fin m → Submodule (ZMod 2) (ZMod 2 × ZMod 2))
    (kept' : Finset (Fin s)) (q : Fin m) : ℕ :=
  let φ : U_full q →ₗ[ZMod 2] (kept' → ZMod 2) :=
    { toFun := fun u a => symp (R a.1) (singlePauli q u.1)
      map_add' := fun u1 u2 => funext fun a => by
        change symp (R a.1) (singlePauli q (u1.1 + u2.1)) = _
        have hadd : singlePauli q (u1.1 + u2.1) = singlePauli q u1.1 + singlePauli q u2.1 := by
          apply Prod.ext <;> funext q' <;> simp [singlePauli, Pi.single_apply] <;> split_ifs <;> simp
        rw [hadd, symp_add_right]; rfl
      map_smul' := fun c u => funext fun a => by
        change symp (R a.1) (singlePauli q (c • u.1)) = c * _
        have hsm : singlePauli q (c • u.1) = c • singlePauli q u.1 := by
          apply Prod.ext <;> funext q' <;> simp [singlePauli, Pi.single_apply]
        rw [hsm, symp_smul_right] }
  Module.finrank (ZMod 2) (LinearMap.range φ)

lemma blockRank_le_finrank {m s : ℕ} (R : Fin s → Pauli m)
    (U_full : Fin m → Submodule (ZMod 2) (ZMod 2 × ZMod 2))
    (kept' : Finset (Fin s)) (q : Fin m) :
    blockRank R U_full kept' q ≤ Module.finrank (ZMod 2) (U_full q) :=
  LinearMap.finrank_range_le _

lemma blockRank_le_inc {m s : ℕ} (R : Fin s → Pauli m)
    (U_full : Fin m → Submodule (ZMod 2) (ZMod 2 × ZMod 2))
    (kept' : Finset (Fin s)) (q : Fin m) :
    blockRank R U_full kept' q ≤
      (kept'.filter fun a => (R a).1 q ≠ 0 ∨ (R a).2 q ≠ 0).card := by
  classical
  let Inc : Finset kept' := Finset.univ.filter fun a : kept' => (R a.1).1 q ≠ 0 ∨ (R a.1).2 q ≠ 0
  let W_inc : Submodule (ZMod 2) (kept' → ZMod 2) :=
    { carrier := {f | ∀ a : kept', a ∉ Inc → f a = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun ha hb a hnot => by simp [ha a hnot, hb a hnot]
      smul_mem' := fun c _ ha a hnot => by simp [ha a hnot] }
  have hle : LinearMap.range
      ({ toFun := fun u : U_full q => fun a : kept' => symp (R a.1) (singlePauli q u.1)
         map_add' := fun u1 u2 => funext fun a => by
           have hadd : singlePauli q (u1.1 + u2.1) = singlePauli q u1.1 + singlePauli q u2.1 := by
             apply Prod.ext <;> funext q' <;> simp [singlePauli, Pi.single_apply] <;> split_ifs <;> simp
           exact (congrArg (symp (R a.1)) hadd).trans (symp_add_right _ _ _)
         map_smul' := fun c u => funext fun a => by
           have hsm : singlePauli q (c • u.1) = c • singlePauli q u.1 := by
             apply Prod.ext <;> funext q' <;> simp [singlePauli, Pi.single_apply]
           exact (congrArg (symp (R a.1)) hsm).trans (symp_smul_right _ _ _) } :
        U_full q →ₗ[ZMod 2] (kept' → ZMod 2)) ≤ W_inc := by
    rintro _ ⟨u, rfl⟩ a hnot
    simp only [Inc, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_not] at hnot
    change symp (R a.1) (singlePauli q u.1) = 0
    rw [symp_single, hnot.1, hnot.2]; simp
  have hW_dim : Module.finrank (ZMod 2) W_inc ≤ Inc.card := by
    -- Inject `W_inc` into `Inc → ZMod 2` by restriction
    let res : W_inc →ₗ[ZMod 2] (Inc → ZMod 2) :=
      { toFun := fun f a => f.1 a.1
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hinj : Function.Injective res := by
      intro f1 f2 heq
      apply Subtype.ext; funext a
      by_cases ha : a ∈ Inc
      · exact congrFun heq ⟨a, ha⟩
      · rw [f1.2 a ha, f2.2 a ha]
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_pi, Fintype.card_coe] using h1
  have hInc_card : Inc.card = (kept'.filter fun a => (R a).1 q ≠ 0 ∨ (R a).2 q ≠ 0).card := by
    refine Finset.card_bij (fun a _ => a.1)
      (fun a ha => Finset.mem_filter.mpr ⟨a.2, (Finset.mem_filter.mp ha).2⟩)
      (fun a1 _ a2 _ h => Subtype.ext h)
      (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩)
  exact (Submodule.finrank_mono hle).trans (hW_dim.trans_eq hInc_card)

lemma card_le_sum_blockRank {m s : ℕ} (R : Fin s → Pauli m)
    (U_full : Fin m → Submodule (ZMod 2) (ZMod 2 × ZMod 2))
    (hsurj_full : ∀ y : Fin s → ZMod 2, ∃ v : Pauli m, inSiteSpace U_full v ∧ syndrome R v = y)
    (kept' : Finset (Fin s)) :
    kept'.card ≤ ∑ q : Fin m, blockRank R U_full kept' q := by
  classical
  -- Map `Φ : (∀ q, U_full q) →ₗ[ZMod 2] (kept' → ZMod 2)` is surjective, and `range Φ ≤ ⨆ q, range φ_q`!
  let φ (q : Fin m) : U_full q →ₗ[ZMod 2] (kept' → ZMod 2) :=
    { toFun := fun u a => symp (R a.1) (singlePauli q u.1)
      map_add' := fun u1 u2 => funext fun a => by
        have hadd : singlePauli q (u1.1 + u2.1) = singlePauli q u1.1 + singlePauli q u2.1 := by
          apply Prod.ext <;> funext q' <;> simp [singlePauli, Pi.single_apply] <;> split_ifs <;> simp
        exact (congrArg (symp (R a.1)) hadd).trans (symp_add_right _ _ _)
      map_smul' := fun c u => funext fun a => by
        have hsm : singlePauli q (c • u.1) = c • singlePauli q u.1 := by
          apply Prod.ext <;> funext q' <;> simp [singlePauli, Pi.single_apply]
        exact (congrArg (symp (R a.1)) hsm).trans (symp_smul_right _ _ _) }
  have hsup_top : (⨆ q : Fin m, LinearMap.range (φ q)) = ⊤ := by
    rw [eq_top_iff]; intro f _
    let y : Fin s → ZMod 2 := fun a => if ha : a ∈ kept' then f ⟨a, ha⟩ else 0
    obtain ⟨v, hvU, hvy⟩ := hsurj_full y
    have hf_eq : f = ∑ q : Fin m, φ q ⟨(v.1 q, v.2 q), hvU q⟩ := by
      funext a
      have ha_eq : y a.1 = f a := by simp [y, a.2]
      rw [← ha_eq, ← congrFun hvy a.1]
      have hv_sum : v = ∑ q : Fin m, singlePauli q (v.1 q, v.2 q) := by
        apply Prod.ext <;> funext q
        · simp only [Prod.fst_sum, Finset.sum_apply, singlePauli]
          rw [Finset.sum_eq_single q (fun q' _ hne => Pi.single_eq_of_ne (Ne.symm hne) _)
            (fun h => absurd (Finset.mem_univ q) h), Pi.single_eq_same]
        · simp only [Prod.snd_sum, Finset.sum_apply, singlePauli]
          rw [Finset.sum_eq_single q (fun q' _ hne => Pi.single_eq_of_ne (Ne.symm hne) _)
            (fun h => absurd (Finset.mem_univ q) h), Pi.single_eq_same]
      simp only [syndrome, Finset.sum_apply, φ, LinearMap.coe_mk, AddHom.coe_mk]
      conv_lhs => rw [hv_sum]
      exact symp_sum_right Finset.univ (R a.1) _
    rw [hf_eq]
    exact Submodule.sum_mem _ fun q _ => Submodule.mem_iSup_of_mem q ⟨⟨(v.1 q, v.2 q), hvU q⟩, rfl⟩
  have hfin_sup : ∀ S : Finset (Fin m),
      Module.finrank (ZMod 2) (↥(⨆ q ∈ S, LinearMap.range (φ q))) ≤ ∑ q ∈ S, blockRank R U_full kept' q := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert q0 S hq0 ih =>
      rw [Finset.iSup_insert, Finset.sum_insert hq0]
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range (φ q0))
        (⨆ q ∈ S, LinearMap.range (φ q))
      have hle1 : Module.finrank (ZMod 2) (↥(LinearMap.range (φ q0) ⊔ ⨆ q ∈ S, LinearMap.range (φ q))) ≤
          blockRank R U_full kept' q0 + Module.finrank (ZMod 2) (↥(⨆ q ∈ S, LinearMap.range (φ q))) := by
        change _ ≤ Module.finrank (ZMod 2) (LinearMap.range (φ q0)) + _
        omega
      omega
  have h1 := hfin_sup Finset.univ
  have htop_eq : (⨆ q ∈ (Finset.univ : Finset (Fin m)), LinearMap.range (φ q)) = ⊤ := by
    simpa using hsup_top
  rw [htop_eq, finrank_top, Module.finrank_pi, Fintype.card_coe] at h1
  exact h1

set_option maxHeartbeats 1200000 in
/-- **Finite-Length Derivation of `RateDual.Rows` from `ExistsBinaryStabilizerCode`:**
For any binary stabilizer code `[[n, k, d]]` of check weight `≤ w` (`w ≥ 3`, `n ≥ 1`, `T ≥ 1`)
with `8 * (w + 1)^(6 * T) * ln(2n) ≤ d`, there exists a `RateDual.Profile z` with
`z.k = k`, `z.n = n`, `z.a ≤ z.s`, and `RateDual.Rows z w ε D` where
`ε = 17 * (n / B) + 20 * w * n / T` and `D = n / B + (w + 1) * n / T` (`B = (w + 1)^T`)! -/
theorem noncss_superlog_rows {n k w T : ℕ} {d : ℝ}
    (hn : 1 ≤ n) (hw : 3 ≤ w) (hT : 1 ≤ T)
    (hcode : ExistsBinaryStabilizerCode n k d w)
    (hd : 8 * ((w + 1 : ℕ) : ℝ) ^ (6 * T) * Real.log (2 * (n : ℝ)) ≤ d) :
    let B : ℝ := ((w + 1 : ℕ) : ℝ) ^ T
    let D : ℝ := (n : ℝ) / B + ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ)
    let ε : ℝ := 17 * ((n : ℝ) / B) + 20 * (w : ℝ) * (n : ℝ) / (T : ℝ)
    ∃ z : Profile, z.k = (k : ℝ) ∧ z.n = (n : ℝ) ∧ z.a ≤ z.s ∧ Rows z w ε D := by
  classical
  intro B D ε
  obtain ⟨r, R, hkr, hli, hcomm, hwt, hdist⟩ := hcode
  let st0 : StabState w d false :=
    { m := n, s := r, R := R, c := fun _ => 1, c_pos := fun _ => one_pos,
      li := hli, comm := hcomm, row_wt := hwt, pure_ok := (fun h => by cases h),
      dist_ok := fun v hv hnot => by simpa [pauliCost, pauliWeight] using hdist v hv hnot }
  have hd4 : 8 * ((w + 1 : ℕ) : ℝ) ^ (4 * T) * Real.log (2 * (n : ℝ)) ≤ d := by
    have hpow : ((w + 1 : ℕ) : ℝ) ^ (4 * T) ≤ ((w + 1 : ℕ) : ℝ) ^ (6 * T) :=
      pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ w + 1)) (by omega)
    have hlog : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
    nlinarith
  obtain ⟨st, hm, hs, hdim, hcost, hbad⟩ :=
    lem_quantum_deletion hw hT hn hd4 st0 rfl (by simp [StabState.totalCost, st0])
  have hst0_m : st0.m = n := rfl
  have hst0_s : st0.s = r := rfl
  have hst_ms : st.m = k + st.s := by omega
  have hst_sk : st.s + k ≤ n := by omega
  set M : ℝ := B ^ 3
  set E : ℝ := (n : ℝ) / B
  set g : ℝ := 8 * B * Real.log (2 * (n : ℝ))
  have hB_ge4 : 4 ≤ B := by
    calc (4 : ℝ) = ((4 : ℕ) : ℝ) ^ 1 := by norm_num
      _ ≤ ((w + 1 : ℕ) : ℝ) ^ T := by
          have : 4 ^ 1 ≤ (w + 1) ^ T :=
            (Nat.pow_le_pow_left (by omega : 4 ≤ w + 1) 1).trans
              (Nat.pow_le_pow_right (by omega : 1 ≤ w + 1) hT)
          exact_mod_cast this
  have hB_pos : 0 < B := by linarith
  let LG : Finset (Fin st.m) := Finset.univ.filter fun q => st.IsLightGood M q
  let degSt (q : Fin st.m) : ℕ :=
    (Finset.univ.filter fun a : Fin st.s => (st.R a).1 q ≠ 0 ∨ (st.R a).2 q ≠ 0).card
  let A3 : Finset (Fin st.m) := LG.filter fun q => degSt q = 3
  let A4 : Finset (Fin st.m) := LG.filter fun q => degSt q = 4
  let A5 : Finset (Fin st.m) := LG.filter fun q => 5 ≤ degSt q
  -- Local weight-2-syndrome Pauli selection on `A3` (2 Paulis) and `A4` (1 Pauli)
  have hdeg_ge3 : ∀ q ∈ LG, 3 ≤ degSt q := by
    intro q hq
    let S_q := Finset.univ.filter fun a : Fin st.s => (st.R a).1 q ≠ 0 ∨ (st.R a).2 q ≠ 0
    let SX := S_q.filter fun a => (st.R a).1 q = 1 ∧ (st.R a).2 q = 0
    let SZ := S_q.filter fun a => (st.R a).1 q = 0 ∧ (st.R a).2 q = 1
    let SY := S_q.filter fun a => (st.R a).1 q = 1 ∧ (st.R a).2 q = 1
    have hz01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hsum : SX.card + SZ.card + SY.card = degSt q := by
      have hcov : (SX ∪ SZ) ∪ SY = S_q := by
        ext a; simp only [Finset.mem_union, SX, SZ, SY, Finset.mem_filter, S_q, Finset.mem_univ, true_and]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;> simp [h1, h2]
      have hd1 : Disjoint SX SZ := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have hd2 : Disjoint (SX ∪ SZ) SY := Finset.disjoint_left.mpr fun a h1 h2 => by
        rcases Finset.mem_union.mp h1 with h1 | h1
        · exact one_ne_zero ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
        · exact one_ne_zero ((Finset.mem_filter.mp h2).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
      change SX.card + SZ.card + SY.card = S_q.card
      rw [← hcov, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hlg := (Finset.mem_filter.mp hq).2.2
    have hgeX : 2 ≤ SZ.card + SY.card := by
      have h := hlg (1, 0) (by decide)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (1, 0)) a ≠ 0) = SZ ∪ SY := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_zero, zero_add, mul_one, Finset.mem_union, SZ, SY, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;> simp [h1, h2]
      have hd' : Disjoint SZ SY := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h2).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
      unfold binWeight at h; rw [heq, Finset.card_union_of_disjoint hd'] at h; exact h
    have hgeZ : 2 ≤ SX.card + SY.card := by
      have h := hlg (0, 1) (by decide)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (0, 1)) a ≠ 0) = SX ∪ SY := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_zero, add_zero, mul_one, Finset.mem_union, SX, SY, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;> simp [h1, h2]
      have hd' : Disjoint SX SY := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
      unfold binWeight at h; rw [heq, Finset.card_union_of_disjoint hd'] at h; exact h
    have hgeY : 2 ≤ SX.card + SZ.card := by
      have h := hlg (1, 1) (by decide)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (1, 1)) a ≠ 0) = SX ∪ SZ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_one, Finset.mem_union, SX, SZ, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;>
          simp [h1, h2, CharTwo.add_self_eq_zero]
      have hd' : Disjoint SX SZ := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      unfold binWeight at h; rw [heq, Finset.card_union_of_disjoint hd'] at h; exact h
    omega
  have hA_cov : A3 ∪ A4 ∪ A5 = LG := by
    ext q; simp only [Finset.mem_union, A3, A4, A5, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hq; have h3 := hdeg_ge3 q hq
      rcases (show degSt q = 3 ∨ degSt q = 4 ∨ 5 ≤ degSt q by omega) with h | h | h
      · exact Or.inl (Or.inl ⟨hq, h⟩)
      · exact Or.inl (Or.inr ⟨hq, h⟩)
      · exact Or.inr ⟨hq, h⟩
  have hA4_pick : ∀ q ∈ A4, ∃ p : ZMod 2 × ZMod 2, p ≠ 0 ∧ binWeight (syndrome st.R (singlePauli q p)) = 2 := by
    intro q hq
    have hqLG := (Finset.mem_filter.mp hq).1
    have hq4 := (Finset.mem_filter.mp hq).2
    let S_q := Finset.univ.filter fun a : Fin st.s => (st.R a).1 q ≠ 0 ∨ (st.R a).2 q ≠ 0
    let SX := S_q.filter fun a => (st.R a).1 q = 1 ∧ (st.R a).2 q = 0
    let SZ := S_q.filter fun a => (st.R a).1 q = 0 ∧ (st.R a).2 q = 1
    let SY := S_q.filter fun a => (st.R a).1 q = 1 ∧ (st.R a).2 q = 1
    have hz01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hsum : SX.card + SZ.card + SY.card = 4 := by
      have hcov : (SX ∪ SZ) ∪ SY = S_q := by
        ext a; simp only [Finset.mem_union, SX, SZ, SY, Finset.mem_filter, S_q, Finset.mem_univ, true_and]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;> simp [h1, h2]
      have hd1 : Disjoint SX SZ := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have hd2 : Disjoint (SX ∪ SZ) SY := Finset.disjoint_left.mpr fun a h1 h2 => by
        rcases Finset.mem_union.mp h1 with h1 | h1
        · exact one_ne_zero ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
        · exact one_ne_zero ((Finset.mem_filter.mp h2).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
      rw [← hq4]; change SX.card + SZ.card + SY.card = S_q.card
      rw [← hcov, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hlg := (Finset.mem_filter.mp hqLG).2.2
    have hwtX : binWeight (syndrome st.R (singlePauli q (1, 0))) = SZ.card + SY.card := by
      unfold binWeight
      have hd' : Disjoint SZ SY := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h2).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (1, 0)) a ≠ 0) = SZ ∪ SY := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_zero, zero_add, mul_one, Finset.mem_union, SZ, SY, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;> simp [h1, h2]
      rw [heq, Finset.card_union_of_disjoint hd']
    have hwtZ : binWeight (syndrome st.R (singlePauli q (0, 1))) = SX.card + SY.card := by
      unfold binWeight
      have hd' : Disjoint SX SY := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (0, 1)) a ≠ 0) = SX ∪ SY := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_zero, add_zero, mul_one, Finset.mem_union, SX, SY, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;> simp [h1, h2]
      rw [heq, Finset.card_union_of_disjoint hd']
    have hwtY : binWeight (syndrome st.R (singlePauli q (1, 1))) = SX.card + SZ.card := by
      unfold binWeight
      have hd' : Disjoint SX SZ := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (1, 1)) a ≠ 0) = SX ∪ SZ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_one, Finset.mem_union, SX, SZ, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;>
          simp [h1, h2, CharTwo.add_self_eq_zero]
      rw [heq, Finset.card_union_of_disjoint hd']
    have hgeX : 2 ≤ SZ.card + SY.card := hwtX ▸ hlg (1, 0) (by decide)
    have hgeZ : 2 ≤ SX.card + SY.card := hwtZ ▸ hlg (0, 1) (by decide)
    have hgeY : 2 ≤ SX.card + SZ.card := hwtY ▸ hlg (1, 1) (by decide)
    have hor : SX.card = 2 ∨ SZ.card = 2 ∨ SY.card = 2 := by omega
    rcases hor with h | h | h
    · exact ⟨(1, 0), by decide, by rw [hwtX]; omega⟩
    · exact ⟨(0, 1), by decide, by rw [hwtZ]; omega⟩
    · exact ⟨(1, 1), by decide, by rw [hwtY]; omega⟩
  have hA3_wt : ∀ q ∈ A3, binWeight (syndrome st.R (singlePauli q (1, 0))) = 2 ∧
      binWeight (syndrome st.R (singlePauli q (0, 1))) = 2 := by
    intro q hq
    have hqLG := (Finset.mem_filter.mp hq).1
    have hq3 := (Finset.mem_filter.mp hq).2
    let S_q := Finset.univ.filter fun a : Fin st.s => (st.R a).1 q ≠ 0 ∨ (st.R a).2 q ≠ 0
    let SX := S_q.filter fun a => (st.R a).1 q = 1 ∧ (st.R a).2 q = 0
    let SZ := S_q.filter fun a => (st.R a).1 q = 0 ∧ (st.R a).2 q = 1
    let SY := S_q.filter fun a => (st.R a).1 q = 1 ∧ (st.R a).2 q = 1
    have hz01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hsum : SX.card + SZ.card + SY.card = 3 := by
      have hcov : (SX ∪ SZ) ∪ SY = S_q := by
        ext a; simp only [Finset.mem_union, SX, SZ, SY, Finset.mem_filter, S_q, Finset.mem_univ, true_and]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;> simp [h1, h2]
      have hd1 : Disjoint SX SZ := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have hd2 : Disjoint (SX ∪ SZ) SY := Finset.disjoint_left.mpr fun a h1 h2 => by
        rcases Finset.mem_union.mp h1 with h1 | h1
        · exact one_ne_zero ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
        · exact one_ne_zero ((Finset.mem_filter.mp h2).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
      rw [← hq3]; change SX.card + SZ.card + SY.card = S_q.card
      rw [← hcov, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hlg := (Finset.mem_filter.mp hqLG).2.2
    have hwtX : binWeight (syndrome st.R (singlePauli q (1, 0))) = SZ.card + SY.card := by
      unfold binWeight
      have hd' : Disjoint SZ SY := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h2).2.1.symm.trans (Finset.mem_filter.mp h1).2.1)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (1, 0)) a ≠ 0) = SZ ∪ SY := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_zero, zero_add, mul_one, Finset.mem_union, SZ, SY, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;> simp [h1, h2]
      rw [heq, Finset.card_union_of_disjoint hd']
    have hwtZ : binWeight (syndrome st.R (singlePauli q (0, 1))) = SX.card + SY.card := by
      unfold binWeight
      have hd' : Disjoint SX SY := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h2).2.2.symm.trans (Finset.mem_filter.mp h1).2.2)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (0, 1)) a ≠ 0) = SX ∪ SY := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_zero, add_zero, mul_one, Finset.mem_union, SX, SY, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;> simp [h1, h2]
      rw [heq, Finset.card_union_of_disjoint hd']
    have hwtY : binWeight (syndrome st.R (singlePauli q (1, 1))) = SX.card + SZ.card := by
      unfold binWeight
      have hd' : Disjoint SX SZ := Finset.disjoint_left.mpr fun a h1 h2 =>
        one_ne_zero ((Finset.mem_filter.mp h1).2.1.symm.trans (Finset.mem_filter.mp h2).2.1)
      have heq : (Finset.univ.filter fun a => syndrome st.R (singlePauli q (1, 1)) a ≠ 0) = SX ∪ SZ := by
        ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, syndrome, symp_single,
          mul_one, Finset.mem_union, SX, SZ, S_q]
        rcases hz01 ((st.R a).1 q) with h1 | h1 <;> rcases hz01 ((st.R a).2 q) with h2 | h2 <;>
          simp [h1, h2, CharTwo.add_self_eq_zero]
      rw [heq, Finset.card_union_of_disjoint hd']
    have hgeX : 2 ≤ SZ.card + SY.card := hwtX ▸ hlg (1, 0) (by decide)
    have hgeZ : 2 ≤ SX.card + SY.card := hwtZ ▸ hlg (0, 1) (by decide)
    have hgeY : 2 ≤ SX.card + SZ.card := hwtY ▸ hlg (1, 1) (by decide)
    exact ⟨by omega, by omega⟩
  -- Build `U_sel : Fin st.m → Submodule (ZMod 2) (ZMod 2 × ZMod 2)` and `ε : Fin l → Pauli st.m`
  let listSel (q : Fin st.m) : List (ZMod 2 × ZMod 2) :=
    if h3 : q ∈ A3 then [(1, 0), (0, 1)]
    else if h4 : q ∈ A4 then [(hA4_pick q h4).choose]
    else []
  let U_sel (q : Fin st.m) : Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
    if h3 : q ∈ A3 then ⊤
    else if h4 : q ∈ A4 then Submodule.span (ZMod 2) {(hA4_pick q h4).choose}
    else ⊥
  let l := Fintype.card (Σ q : Fin st.m, Fin (listSel q).length)
  let eL : Fin l ≃ (Σ q : Fin st.m, Fin (listSel q).length) := (Fintype.equivFin _).symm
  let ε_sel : Fin l → Pauli st.m := fun idx =>
    let ⟨q, i⟩ := eL idx
    singlePauli q (listSel q)[i.val]
  have hd_A3_A4 : Disjoint A3 A4 := Finset.disjoint_left.mpr fun q h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd_A3_A5 : Disjoint A3 A5 := Finset.disjoint_left.mpr fun q h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hd_A4_A5 : Disjoint A4 A5 := Finset.disjoint_left.mpr fun q h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hl_eq : l = 2 * A3.card + A4.card := by
    rw [show l = Fintype.card _ from rfl, Fintype.card_sigma]; simp only [Fintype.card_fin]
    have hsupp : ∀ q : Fin st.m, q ∉ A3 ∪ A4 → (listSel q).length = 0 := fun q hq => by
      have h3 : q ∉ A3 := fun h => hq (Finset.mem_union_left _ h)
      have h4 : q ∉ A4 := fun h => hq (Finset.mem_union_right _ h)
      simp [listSel, h3, h4]
    rw [← Finset.sum_subset (Finset.subset_univ (A3 ∪ A4)) (fun q _ hq => hsupp q hq),
        Finset.sum_union hd_A3_A4]
    congr 1
    · trans (∑ _q ∈ A3, 2)
      · refine Finset.sum_congr rfl fun q hq => by simp [listSel, hq]
      · rw [Finset.sum_const, smul_eq_mul, mul_comm]
    · trans (∑ _q ∈ A4, 1)
      · refine Finset.sum_congr rfl fun q hq => by
          have h3 : q ∉ A3 := Finset.disjoint_right.mp hd_A3_A4 hq
          simp [listSel, h3, hq]
      · simp
  -- Apply `lem_graph_moore` on `ε_sel` to get `a`, `t`, and `l - a - t < E` (`I6`)!
  let H_sel : Matrix (Fin st.s) (Fin l) (ZMod 2) := syndromeMatrix st.R ε_sel
  let S_stab : Submodule (ZMod 2) (Pauli st.m) := Submodule.span (ZMod 2) (Set.range st.R)
  let V_sel : Submodule (ZMod 2) (Pauli st.m) := Submodule.span (ZMod 2) (Set.range ε_sel)
  set a_nat : ℕ := H_sel.rank
  set t_nat : ℕ := Module.finrank (ZMod 2) ↥(S_stab ⊓ V_sel)
  have hli_sel : LinearIndependent (ZMod 2) ε_sel := by
    have hli_q : ∀ q : Fin st.m, LinearIndependent (ZMod 2) (fun i : Fin (listSel q).length => (listSel q)[i.val]) := by
      intro q
      have hgen : ∀ L : List (ZMod 2 × ZMod 2), L = listSel q →
          LinearIndependent (ZMod 2) (fun i : Fin L.length => L[i.val]) := by
        intro L hL
        by_cases h3 : q ∈ A3
        · have hL' : L = [(1, 0), (0, 1)] := hL.trans (by simp [listSel, h3])
          subst hL'
          rw [Fintype.linearIndependent_iff]; intro c hc
          have h1 := congrArg Prod.fst hc; have h2 := congrArg Prod.snd hc
          simp [Fin.sum_univ_two] at h1 h2; intro i; fin_cases i <;> assumption
        · by_cases h4 : q ∈ A4
          · have hL' : L = [(hA4_pick q h4).choose] := hL.trans (by simp [listSel, h3, h4])
            subst hL'
            rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
            have hc0 : c 0 • (hA4_pick q h4).choose = 0 := by simpa using hc
            rcases (show ∀ x : ZMod 2, x = 0 ∨ x = 1 by decide) (c 0) with h0 | h1
            · exact h0
            · rw [h1, one_smul] at hc0; exact absurd hc0 (hA4_pick q h4).choose_spec.1
          · have hL' : L = [] := hL.trans (by simp [listSel, h3, h4])
            subst hL'; rw [Fintype.linearIndependent_iff]; intro _ _ i; exact Fin.elim0 i
      exact hgen (listSel q) rfl
    rw [Fintype.linearIndependent_iff]; intro c hc idx
    obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
    have hpt : ∑ j : Fin (listSel q).length, c (eL.symm ⟨q, j⟩) • (listSel q)[j.val] = 0 := by
      have hq1 := congrFun (congrArg Prod.fst hc) q
      have hq2 := congrFun (congrArg Prod.snd hc) q
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Prod.fst_zero, Pi.zero_apply] at hq1 ⊢
        have hsum_eq : ∑ j : Fin (listSel q).length, c (eL.symm ⟨q, j⟩) * (listSel q)[j.val].1 =
            ∑ idx : Fin l, c idx * (ε_sel idx).1 q := by
          symm; rw [← eL.symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single q]
          · refine Finset.sum_congr rfl fun j _ => by
              have hε : ε_sel (eL.symm ⟨q, j⟩) = singlePauli q (listSel q)[j.val] := by
                dsimp only [ε_sel]; rw [Equiv.apply_symm_apply]
              rw [hε]; simp [singlePauli]
          · intro q' _ hne; apply Finset.sum_eq_zero; intro j _
            have hε : ε_sel (eL.symm ⟨q', j⟩) = singlePauli q' (listSel q')[j.val] := by
              dsimp only [ε_sel]; rw [Equiv.apply_symm_apply]
            rw [hε]; simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact hsum_eq.trans hq1
      · simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Prod.snd_zero, Pi.zero_apply] at hq2 ⊢
        have hsum_eq : ∑ j : Fin (listSel q).length, c (eL.symm ⟨q, j⟩) * (listSel q)[j.val].2 =
            ∑ idx : Fin l, c idx * (ε_sel idx).2 q := by
          symm; rw [← eL.symm.sum_comp, Fintype.sum_sigma, Finset.sum_eq_single q]
          · refine Finset.sum_congr rfl fun j _ => by
              have hε : ε_sel (eL.symm ⟨q, j⟩) = singlePauli q (listSel q)[j.val] := by
                dsimp only [ε_sel]; rw [Equiv.apply_symm_apply]
              rw [hε]; simp [singlePauli]
          · intro q' _ hne; apply Finset.sum_eq_zero; intro j _
            have hε : ε_sel (eL.symm ⟨q', j⟩) = singlePauli q' (listSel q')[j.val] := by
              dsimp only [ε_sel]; rw [Equiv.apply_symm_apply]
            rw [hε]; simp [singlePauli, Pi.single_eq_of_ne (Ne.symm hne)]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact hsum_eq.trans hq2
    have h0 := Fintype.linearIndependent_iff.mp (hli_q q) _ hpt i
    have hidx : eL.symm ⟨q, i⟩ = idx := eL.symm_apply_eq.mpr he.symm
    simpa [hidx] using h0
  have hcol_sel : ∀ idx : Fin l, binWeight (fun a : Fin st.s => H_sel a idx) = 2 := by
    intro idx
    obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
    have hε : ε_sel idx = singlePauli q (listSel q)[i.val] := by dsimp only [ε_sel]; rw [he]
    have hf : (fun a => H_sel a idx) = syndrome st.R (singlePauli q (listSel q)[i.val]) :=
      funext fun a => by dsimp only [H_sel, syndromeMatrix, syndrome]; rw [hε]
    rw [hf]
    set p0 := (listSel q)[i.val]
    have hmem : p0 ∈ listSel q := List.getElem_mem i.isLt
    by_cases h3 : q ∈ A3
    · simp only [listSel, h3, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h <;> rw [h]
      · exact (hA3_wt q h3).1
      · exact (hA3_wt q h3).2
    · by_cases h4 : q ∈ A4
      · simp only [listSel, h3, h4, ↓reduceDIte, List.mem_singleton] at hmem
        rw [hmem]; exact (hA4_pick q h4).choose_spec.2
      · simp [listSel, h3, h4] at hmem
  have hS_ker : ∀ c : Fin l → ZMod 2, (∑ idx : Fin l, c idx • ε_sel idx) ∈ S_stab → H_sel *ᵥ c = 0 := by
    intro c hc
    have hmem_span : ∀ v ∈ S_stab, ∀ a : Fin st.s, symp (st.R a) v = 0 := fun v hv a => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, rfl⟩; exact st.comm a b
      · simp [symp]
      · intro u1 u2 _ _ h1 h2; rw [symp_add_right, h1, h2, add_zero]
      · intro r u _ hu; rw [symp_smul_right, hu, mul_zero]
    funext a
    have h0 := hmem_span _ hc a
    rw [symp_sum_right] at h0
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, H_sel, syndromeMatrix]
    rw [← h0]; exact Finset.sum_congr rfl fun idx _ => by rw [symp_smul_right, mul_comm]
  have hM_pos : 0 < M := pow_pos hB_pos 3
  have hgM_le : g * M ≤ d := by
    have hB4 : ((w + 1 : ℕ) : ℝ) ^ (4 * T) = B ^ 4 := by
      rw [show B = ((w + 1 : ℕ) : ℝ) ^ T from rfl, ← pow_mul, mul_comm]
    rw [hB4] at hd4
    simpa [g, M, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hd4
  have hshort_sel : ∀ C : Finset (Fin l), C.Nonempty → C.card < Nat.floor g →
      (∀ a : Fin st.s, ∑ idx ∈ C, H_sel a idx = 0) → (∑ idx ∈ C, ε_sel idx) ∈ S_stab := by
    intro C _ hClt hCcyc
    have hv_syn : syndrome st.R (∑ idx ∈ C, ε_sel idx) = 0 := funext fun a => by
      rw [syndrome, symp_sum_right]; exact hCcyc a
    have hsum_le : ∀ T : Finset (Fin l), pauliCost st.c (∑ idx ∈ T, ε_sel idx) ≤ ∑ idx ∈ T, pauliCost st.c (ε_sel idx) := by
      intro T; induction T using Finset.induction_on with
      | empty => simp [pauliCost, pauliSupp]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (pauliCost_add_le (fun q => (st.c_pos q).le) _ _).trans (by linarith)
    have hv_cost : pauliCost st.c (∑ idx ∈ C, ε_sel idx) < d :=
      calc pauliCost st.c (∑ idx ∈ C, ε_sel idx)
          ≤ ∑ idx ∈ C, pauliCost st.c (ε_sel idx) := hsum_le C
        _ ≤ ∑ _idx ∈ C, M := Finset.sum_le_sum fun idx _ => by
            obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
            have hε : ε_sel idx = singlePauli q (listSel q)[i.val] := by dsimp only [ε_sel]; rw [he]
            set p0 := (listSel q)[i.val]
            have hmem : p0 ∈ listSel q := List.getElem_mem i.isLt
            have hqLG_hp0 : q ∈ LG ∧ p0 ≠ 0 := by
              by_cases h3 : q ∈ A3
              · simp only [listSel, h3, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
                exact ⟨(Finset.mem_filter.mp h3).1, by rcases hmem with h | h <;> rw [h] <;> decide⟩
              · by_cases h4 : q ∈ A4
                · simp only [listSel, h3, h4, ↓reduceDIte, List.mem_singleton] at hmem
                  exact ⟨(Finset.mem_filter.mp h4).1, by rw [hmem]; exact (hA4_pick q h4).choose_spec.1⟩
                · simp [listSel, h3, h4] at hmem
            rw [hε, pauliCost, pauliSupp_single_of_ne q hqLG_hp0.2, Finset.sum_singleton]
            exact (Finset.mem_filter.mp hqLG_hp0.1).2.1
        _ = (C.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < (Nat.floor g : ℝ) * M := mul_lt_mul_of_pos_right (by exact_mod_cast hClt) hM_pos
        _ ≤ g * M := mul_le_mul_of_nonneg_right (Nat.floor_le (by
            have : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * n))
            positivity)) hM_pos.le
        _ ≤ d := hgM_le
    by_contra hnot
    exact (not_le_of_gt hv_cost) (st.dist_ok _ hv_syn hnot)
  have hsn : st.s ≤ n := (stab_s_le_m st).trans hm
  have hgm := lem_graph_moore hn (Or.inl hsn) H_sel hcol_sel S_stab ε_sel hli_sel hS_ker hB_ge4 (le_refl g) hshort_sel
  have ha_le_s : a_nat ≤ st.s := by
    rw [show a_nat = H_sel.rank from rfl, Matrix.rank]
    exact (Submodule.finrank_le _).trans_eq (by rw [Module.finrank_pi, Fintype.card_fin])
  have hI6_lt : (l : ℝ) - (a_nat : ℝ) - (t_nat : ℝ) < E := by
    have h1 : a_nat + t_nat ≤ l := hgm.1
    have h2 : ((l - a_nat - t_nat : ℕ) : ℝ) < E := hgm.2
    rw [Nat.cast_sub (by omega : t_nat ≤ l - a_nat), Nat.cast_sub (by omega : a_nat ≤ l)] at h2
    exact h2
  -- Extend `range (H_sel.mulVecLin)` (dim `a_nat`) to `⊤` via `s - a_nat` single-site Paulis `P`
  have hW_dim : Module.finrank (ZMod 2) (LinearMap.range H_sel.mulVecLin) + (st.s - a_nat) = st.s := by
    change a_nat + (st.s - a_nat) = st.s; omega
  obtain ⟨P, hP_ne, hP_span⟩ := exists_single_site_extension (syndromeLin_surjective st.li) (st.s - a_nat)
    (LinearMap.range H_sel.mulVecLin) hW_dim
  -- Define `U_full q = U_sel q ⊔ span {p | ∃ i, P i = (q, p)}`, `U_WJ q = (U_full q)^⊥`, `U_WJ0 q`
  let U_P (q : Fin st.m) : Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
    Submodule.span (ZMod 2) {p | ∃ i : Fin (st.s - a_nat), P i = (q, p)}
  let U_full (q : Fin st.m) : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := U_sel q ⊔ U_P q
  let U_WJ (q : Fin st.m) : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := symp1Perp (U_full q)
  let suppP : Finset (Fin st.m) := Finset.univ.image fun i : Fin (st.s - a_nat) => (P i).1
  let U_WJ0 (q : Fin st.m) : Submodule (ZMod 2) (ZMod 2 × ZMod 2) :=
    if q ∈ suppP then ⊥ else U_WJ q
  -- Key properties of `U_full`, `U_WJ`, `U_WJ0`
  have hsurj_full : ∀ y : Fin st.s → ZMod 2, ∃ v : Pauli st.m, inSiteSpace U_full v ∧ syndrome st.R v = y := by
    intro y
    have hy : y ∈ LinearMap.range H_sel.mulVecLin ⊔
        Submodule.span (ZMod 2) (Set.range fun i => syndrome st.R (singlePauli (P i).1 (P i).2)) :=
      hP_span ▸ Submodule.mem_top
    obtain ⟨y1, hy1, y2, hy2, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨c1, rfl⟩ := LinearMap.mem_range.mp hy1
    rw [Submodule.mem_span_range_iff_exists_fun] at hy2
    obtain ⟨c2, rfl⟩ := hy2
    let v1 : Pauli st.m := ∑ idx : Fin l, c1 idx • ε_sel idx
    let v2 : Pauli st.m := ∑ i : Fin (st.s - a_nat), c2 i • singlePauli (P i).1 (P i).2
    refine ⟨v1 + v2, ?_, ?_⟩
    · intro q
      have h1 : (v1.1 q, v1.2 q) ∈ U_sel q := by
        have hv1 : (v1.1 q, v1.2 q) = ∑ idx : Fin l, c1 idx • ((ε_sel idx).1 q, (ε_sel idx).2 q) := by
          apply Prod.ext <;> simp [v1, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, smul_eq_mul]
        rw [hv1]; refine Submodule.sum_mem _ fun idx _ => Submodule.smul_mem _ _ ?_
        obtain ⟨⟨q', i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
        have hε : ε_sel idx = singlePauli q' (listSel q')[i.val] := by dsimp only [ε_sel]; rw [he]
        rw [hε]
        by_cases hqq' : q = q'
        · subst hqq'
          simp only [singlePauli, Pi.single_eq_same]
          set p0 := (listSel q)[i.val]
          have hmem : p0 ∈ listSel q := List.getElem_mem i.isLt
          by_cases h3 : q ∈ A3
          · simp [U_sel, h3]
          · by_cases h4 : q ∈ A4
            · simp only [listSel, h3, h4, ↓reduceDIte, List.mem_singleton] at hmem
              rw [hmem]; simp only [U_sel, h3, h4, ↓reduceDIte]; exact Submodule.subset_span (Set.mem_singleton _)
            · simp [listSel, h3, h4] at hmem
        · simp only [singlePauli, Pi.single_eq_of_ne hqq']; exact (U_sel q).zero_mem
      have h2 : (v2.1 q, v2.2 q) ∈ U_P q := by
        have hv2 : (v2.1 q, v2.2 q) = ∑ i : Fin (st.s - a_nat), c2 i • ((singlePauli (P i).1 (P i).2).1 q, (singlePauli (P i).1 (P i).2).2 q) := by
          apply Prod.ext <;> simp [v2, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, smul_eq_mul]
        rw [hv2]; refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        by_cases hqi : q = (P i).1
        · subst hqi; simp only [singlePauli, Pi.single_eq_same]
          exact Submodule.subset_span ⟨i, Prod.ext rfl rfl⟩
        · simp only [singlePauli, Pi.single_eq_of_ne hqi]; exact (U_P q).zero_mem
      exact Submodule.add_mem (U_full q) (Submodule.mem_sup_left h1) (Submodule.mem_sup_right h2)
    · funext a
      change symp (st.R a) (v1 + v2) = (H_sel *ᵥ c1) a + (∑ i, c2 i • syndrome st.R (singlePauli (P i).1 (P i).2)) a
      rw [symp_add_right]
      congr 1
      · simp only [v1, symp_sum_right, symp_smul_right, Matrix.mulVec, dotProduct, H_sel, syndromeMatrix]
        refine Finset.sum_congr rfl fun idx _ => mul_comm _ _
      · simp only [v2, symp_sum_right, symp_smul_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, syndrome]
  -- Any `w ∈ inSiteSpace U_WJ` with `syndrome st.R w = 0` and `w ≠ 0` is a nontrivial logical (`pauliCost ≥ d`)!
  have hWJ_dist : ∀ w : Pauli st.m, inSiteSpace U_WJ w → w ≠ 0 →
      (∀ a : Fin st.s, symp (st.R a) w = 0) → d ≤ pauliCost st.c w := by
    intro w hwU hw0 horth
    apply st.dist_ok w (funext horth)
    intro hwS
    have hwS' : w ∈ Submodule.span (ZMod 2) (Set.range st.R) := hwS
    rw [Submodule.mem_span_range_iff_exists_fun] at hwS'
    obtain ⟨c, rfl⟩ := hwS'
    have hc0 : c = 0 := by
      funext a
      obtain ⟨v, hvU, hvy⟩ := hsurj_full (Pi.single a 1)
      have hsymp0 : symp (∑ b : Fin st.s, c b • st.R b) v = 0 := by
        have hsum_q : symp (∑ b : Fin st.s, c b • st.R b) v =
            ∑ q : Fin st.m, symp1 (v.1 q, v.2 q) ((∑ b : Fin st.s, c b • st.R b).1 q, (∑ b : Fin st.s, c b • st.R b).2 q) := by
          simp only [symp, dotProduct, symp1, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [hsum_q]; exact Finset.sum_eq_zero fun q _ => hwU q (v.1 q, v.2 q) (hvU q)
      rw [symp_sum_left] at hsymp0
      have heval : ∑ b : Fin st.s, symp (c b • st.R b) v = c a := by
        have h1 : ∀ b : Fin st.s, symp (c b • st.R b) v = c b * ((Pi.single a (1 : ZMod 2) : Fin st.s → ZMod 2) b) := fun b => by
          have hvy_b : symp (st.R b) v = (Pi.single a (1 : ZMod 2) : Fin st.s → ZMod 2) b := congrFun hvy b
          rw [symp_smul_left, hvy_b]
        simp_rw [h1]
        rw [Finset.sum_eq_single a (fun b _ hne => by simp [Pi.single_eq_of_ne hne])
          (fun h => absurd (Finset.mem_univ a) h)]
        simp
      rw [heval] at hsymp0; exact hsymp0
    exact hw0 (by simp [hc0])
  -- Embed `S_stab ⊓ V_sel` (dim `t_nat`) into `K_sub ≤ (Fin st.s → ZMod 2)` orthogonal to `U_WJ`!
  let K_sub : Submodule (ZMod 2) (Fin st.s → ZMod 2) :=
    { carrier := {c | (∑ a : Fin st.s, c a • st.R a) ∈ S_stab ⊓ V_sel}
      zero_mem' := by simp
      add_mem' := fun {c1 c2} h1 h2 => by
        simp only [Set.mem_ofPred_eq, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        exact Submodule.add_mem _ h1 h2
      smul_mem' := fun r {c} hc => by
        simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul]
        have : ∑ a : Fin st.s, (r * c a) • st.R a = r • ∑ a : Fin st.s, c a • st.R a := by
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => mul_smul _ _ _
        rw [this]; exact Submodule.smul_mem _ r hc }
  have hK_dim : t_nat ≤ Module.finrank (ZMod 2) K_sub := by
    let φK : K_sub →ₗ[ZMod 2] ↥(S_stab ⊓ V_sel) :=
      { toFun := fun c => ⟨∑ a : Fin st.s, c.1 a • st.R a, c.2⟩
        map_add' := fun c1 c2 => Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
        map_smul' := fun r c => Subtype.ext (by
          change ∑ a : Fin st.s, (r * c.1 a) • st.R a = r • ∑ a : Fin st.s, c.1 a • st.R a
          rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ => mul_smul _ _ _) }
    have hsurjK : Function.Surjective φK := by
      rintro ⟨v, hv⟩
      have hv1 : v ∈ Submodule.span (ZMod 2) (Set.range st.R) := (Submodule.mem_inf.mp hv).1
      rw [Submodule.mem_span_range_iff_exists_fun] at hv1
      obtain ⟨c, rfl⟩ := hv1
      exact ⟨⟨c, hv⟩, rfl⟩
    exact LinearMap.finrank_le_finrank_of_surjective hsurjK
  have hK_orth_WJ : ∀ c ∈ K_sub, ∀ w : Pauli st.m, inSiteSpace U_WJ w →
      symp (∑ a : Fin st.s, c a • st.R a) w = 0 := by
    intro c hc w hwU
    have hvV : (∑ a : Fin st.s, c a • st.R a) ∈ Submodule.span (ZMod 2) (Set.range ε_sel) := (Submodule.mem_inf.mp hc).2
    rw [Submodule.mem_span_range_iff_exists_fun] at hvV
    obtain ⟨d_vec, hd_eq⟩ := hvV
    rw [← hd_eq, symp_sum_left]
    refine Finset.sum_eq_zero fun idx _ => ?_
    rw [symp_smul_left]
    obtain ⟨⟨q, i⟩, he⟩ : ∃ p, eL idx = p := ⟨eL idx, rfl⟩
    have hε : ε_sel idx = singlePauli q (listSel q)[i.val] := by dsimp only [ε_sel]; rw [he]
    rw [hε, symp_comm, symp_single]
    have hmemU : (listSel q)[i.val] ∈ U_full q := by
      apply Submodule.mem_sup_left
      set p0 := (listSel q)[i.val]
      have hmem : p0 ∈ listSel q := List.getElem_mem i.isLt
      by_cases h3 : q ∈ A3
      · simp [U_sel, h3]
      · by_cases h4 : q ∈ A4
        · simp only [listSel, h3, h4, ↓reduceDIte, List.mem_singleton] at hmem
          rw [hmem]; simp only [U_sel, h3, h4, ↓reduceDIte]; exact Submodule.subset_span (Set.mem_singleton _)
        · simp [listSel, h3, h4] at hmem
    have h0 := hwU q (listSel q)[i.val] hmemU
    simp only [symp1] at h0
    have h0' : w.1 q * (listSel q)[i.val].2 + w.2 q * (listSel q)[i.val].1 = 0 := by
      calc w.1 q * (listSel q)[i.val].2 + w.2 q * (listSel q)[i.val].1
          = (listSel q)[i.val].1 * w.2 q + (listSel q)[i.val].2 * w.1 q := by ring
        _ = 0 := h0
    rw [h0', mul_zero]
  -- Extract row bases `kept_WJ` and `kept_WJ0` with `card + t_nat ≤ st.s`
  obtain ⟨kept_WJ, hkeptWJ_le, hkeptWJ_span⟩ :=
    exists_row_basis_on_siteSpace st.R U_WJ K_sub hK_dim hK_orth_WJ
  have hWJ0_le_WJ : ∀ q, U_WJ0 q ≤ U_WJ q := fun q => by
    dsimp only [U_WJ0]; split_ifs
    · exact bot_le
    · exact le_rfl
  obtain ⟨kept_WJ0, hkeptWJ0_le, hkeptWJ0_span⟩ :=
    exists_row_basis_on_siteSpace st.R U_WJ0 K_sub hK_dim
      (fun c hc w hwU => hK_orth_WJ c hc w fun q => hWJ0_le_WJ q (hwU q))
  -- Build `sc0_WJ` and `sc0_WJ0`
  let sc0_WJ : SiteCode st.m st.s w d :=
    { R := st.R, row_wt := st.row_wt, kept := kept_WJ, U := U_WJ, c := st.c, c_pos := st.c_pos,
      ker_dist := fun w hwU hw0 horth => hWJ_dist w hwU hw0 (hkeptWJ_span w hwU horth) }
  let sc0_WJ0 : SiteCode st.m st.s w d :=
    { R := st.R, row_wt := st.row_wt, kept := kept_WJ0, U := U_WJ0, c := st.c, c_pos := st.c_pos,
      ker_dist := fun w hwU hw0 horth =>
        hWJ_dist w (fun q => hWJ0_le_WJ q (hwU q)) hw0 (hkeptWJ0_span w hwU horth) }
  -- Dimension lower bounds on `sc0_WJ.totalDim` and `sc0_WJ0.totalDim`
  have hsum_Ufull : ∑ q : Fin st.m, Module.finrank (ZMod 2) (U_full q) ≤ l + (st.s - a_nat) := by
    have h1 : ∑ q : Fin st.m, Module.finrank (ZMod 2) (U_sel q) = l := by
      rw [hl_eq]
      have hsupp : ∀ q : Fin st.m, q ∉ A3 ∪ A4 → Module.finrank (ZMod 2) (U_sel q) = 0 := fun q hq => by
        have h3 : q ∉ A3 := fun h => hq (Finset.mem_union_left _ h)
        have h4 : q ∉ A4 := fun h => hq (Finset.mem_union_right _ h)
        simp [U_sel, h3, h4]
      rw [← Finset.sum_subset (Finset.subset_univ (A3 ∪ A4)) (fun q _ hq => hsupp q hq),
          Finset.sum_union hd_A3_A4]
      congr 1
      · trans (∑ _q ∈ A3, 2)
        · refine Finset.sum_congr rfl fun q hq => ?_
          have hU : U_sel q = ⊤ := by simp [U_sel, hq]
          rw [hU]; simp [Module.finrank_prod, Module.finrank_self]
        · rw [Finset.sum_const, smul_eq_mul, mul_comm]
      · trans (∑ _q ∈ A4, 1)
        · refine Finset.sum_congr rfl fun q hq => ?_
          have h3 : q ∉ A3 := Finset.disjoint_right.mp hd_A3_A4 hq
          have hU : U_sel q = Submodule.span (ZMod 2) {(hA4_pick q hq).choose} := by simp [U_sel, h3, hq]
          rw [hU, finrank_span_singleton (hA4_pick q hq).choose_spec.1]
        · simp
    have h2 : ∑ q : Fin st.m, Module.finrank (ZMod 2) (U_P q) ≤ st.s - a_nat := by
      have hq_le : ∀ q : Fin st.m, Module.finrank (ZMod 2) (U_P q) ≤
          (Finset.univ.filter fun i : Fin (st.s - a_nat) => (P i).1 = q).card := by
        intro q
        let Sq : Finset (ZMod 2 × ZMod 2) :=
          (Finset.univ.filter fun i : Fin (st.s - a_nat) => (P i).1 = q).image fun i => (P i).2
        have hset : {p | ∃ i : Fin (st.s - a_nat), P i = (q, p)} = (Sq : Set (ZMod 2 × ZMod 2)) := by
          ext p; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Sq, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro ⟨i, hi⟩; exact ⟨i, congrArg Prod.fst hi, congrArg Prod.snd hi⟩
          · rintro ⟨i, h1, h2⟩; exact ⟨i, Prod.ext h1 h2⟩
        have hUP_eq : U_P q = Submodule.span (ZMod 2) (Sq : Set (ZMod 2 × ZMod 2)) := by
          dsimp only [U_P]; rw [hset]
        rw [hUP_eq]
        exact (finrank_span_le_card (R := ZMod 2) (Sq : Set (ZMod 2 × ZMod 2))).trans
          (by simpa [Set.toFinset_card] using Finset.card_image_le)
      calc ∑ q : Fin st.m, Module.finrank (ZMod 2) (U_P q)
          ≤ ∑ q : Fin st.m, (Finset.univ.filter fun i : Fin (st.s - a_nat) => (P i).1 = q).card :=
            Finset.sum_le_sum fun q _ => hq_le q
        _ = st.s - a_nat := by
            rw [← Finset.card_biUnion (fun q1 _ q2 _ hne => Finset.disjoint_left.mpr fun i h1 h2 =>
              hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
            have huniv : (Finset.univ.biUnion fun q : Fin st.m =>
                Finset.univ.filter fun i : Fin (st.s - a_nat) => (P i).1 = q) = Finset.univ := by
              ext i; simp
            rw [huniv, Finset.card_univ, Fintype.card_fin]
    have hsup_le : ∀ q : Fin st.m, Module.finrank (ZMod 2) (U_full q) ≤
        Module.finrank (ZMod 2) (U_sel q) + Module.finrank (ZMod 2) (U_P q) := fun q => by
      dsimp only [U_full]
      have := Submodule.finrank_sup_add_finrank_inf_eq (U_sel q) (U_P q); omega
    calc ∑ q : Fin st.m, Module.finrank (ZMod 2) (U_full q)
        ≤ ∑ q : Fin st.m, (Module.finrank (ZMod 2) (U_sel q) + Module.finrank (ZMod 2) (U_P q)) :=
          Finset.sum_le_sum fun q _ => hsup_le q
      _ = (∑ q : Fin st.m, Module.finrank (ZMod 2) (U_sel q)) +
          ∑ q : Fin st.m, Module.finrank (ZMod 2) (U_P q) := Finset.sum_add_distrib
      _ ≤ l + (st.s - a_nat) := Nat.add_le_add h1.le h2
  have hWJ_dim : sc0_WJ.totalDim + (∑ q : Fin st.m, Module.finrank (ZMod 2) (U_full q)) = 2 * st.m := by
    unfold SiteCode.totalDim; dsimp only [sc0_WJ]
    rw [← Finset.sum_add_distrib]
    calc ∑ q : Fin st.m, (Module.finrank (ZMod 2) (U_WJ q) + Module.finrank (ZMod 2) (U_full q))
        = ∑ _q : Fin st.m, 2 := Finset.sum_congr rfl fun q _ => finrank_symp1Perp (U_full q)
      _ = 2 * st.m := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  have hWJ0_dim : sc0_WJ.totalDim ≤ sc0_WJ0.totalDim + (st.s - a_nat) := by
    have hq_le : ∀ q : Fin st.m, Module.finrank (ZMod 2) (U_WJ q) ≤
        Module.finrank (ZMod 2) (U_WJ0 q) + (if q ∈ suppP then 1 else 0) := by
      intro q
      by_cases hqP : q ∈ suppP
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hqP
        have hmem : (P i).2 ∈ U_full q :=
          Submodule.mem_sup_right (Submodule.subset_span ⟨i, Prod.ext hi rfl⟩)
        have hge1 : 1 ≤ Module.finrank (ZMod 2) (U_full q) :=
          (finrank_span_singleton (K := ZMod 2) (hP_ne i)) ▸
            Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
        have hperp := finrank_symp1Perp (U_full q)
        have hbot0 : U_WJ0 q = ⊥ := by simp [U_WJ0, hqP]
        rw [hbot0, finrank_bot, zero_add, ite_eq_left hqP]
        change Module.finrank (ZMod 2) (symp1Perp (U_full q)) ≤ 1
        omega
      · have hEq : U_WJ0 q = U_WJ q := by simp [U_WJ0, hqP]
        rw [hEq, ite_eq_right hqP, add_zero]
    have hsupp_card : suppP.card ≤ st.s - a_nat :=
      (Finset.card_image_le).trans_eq (by simp)
    calc sc0_WJ.totalDim
        ≤ ∑ q : Fin st.m, (Module.finrank (ZMod 2) (U_WJ0 q) + if q ∈ suppP then 1 else 0) :=
          Finset.sum_le_sum fun q _ => hq_le q
      _ = sc0_WJ0.totalDim + ∑ q : Fin st.m, (if q ∈ suppP then 1 else 0) := Finset.sum_add_distrib
      _ = sc0_WJ0.totalDim + suppP.card := by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]; simp
      _ ≤ sc0_WJ0.totalDim + (st.s - a_nat) := Nat.add_le_add_left hsupp_card _
  -- Apply `siteCode_I3_from_deletion` to `sc0_WJ` → `I3`!
  have hWJ_dim_le : sc0_WJ.totalDim ≤ 2 * n := by omega
  have hWJ_kept_le : sc0_WJ.kept.card ≤ n := by change kept_WJ.card ≤ n; omega
  have hI3_raw := siteCode_I3_from_deletion hn hw hT sc0_WJ hWJ_kept_le hWJ_dim_le hcost hd
  -- Apply `siteCode_WJ0_LP_rows` to `sc0_WJ0` → `p, x, y, u, Q, E2`!
  have hWJ0_dim_le : sc0_WJ0.totalDim ≤ 2 * n := by
    have hle : sc0_WJ0.totalDim ≤ sc0_WJ.totalDim :=
      Finset.sum_le_sum fun q _ => Submodule.finrank_mono (hWJ0_le_WJ q)
    omega
  have hNonLG : (((A3 ∪ A4 ∪ A5)ᶜ : Finset (Fin st.m)).card : ℝ) ≤ D := by
    rw [hA_cov]
    have hcomp : LGᶜ = Finset.univ.filter fun q => ¬ st.IsLightGood M q := by
      ext q; simp [LG]
    rw [hcomp]; exact hbad
  have hA3_bot : ∀ q ∈ A3, sc0_WJ0.U q = ⊥ := fun q hq => by
    change U_WJ0 q = ⊥
    dsimp only [U_WJ0]; split_ifs
    · rfl
    · have htop : U_full q = ⊤ := eq_top_iff.mpr (by
        have : U_sel q = ⊤ := by simp [U_sel, hq]
        rw [← this]; exact le_sup_left)
      have hdim0 : Module.finrank (ZMod 2) (U_WJ q) = 0 := by
        have h1 := finrank_symp1Perp (U_full q)
        have htop_dim : Module.finrank (ZMod 2) (U_full q) = 2 := by
          rw [htop]; simp [Module.finrank_prod, Module.finrank_self]
        change Module.finrank (ZMod 2) (symp1Perp (U_full q)) = 0
        omega
      rw [Submodule.eq_bot_iff]; intro x hx; by_contra hne
      have : 1 ≤ Module.finrank (ZMod 2) (U_WJ q) :=
        (finrank_span_singleton (K := ZMod 2) hne) ▸
          Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx))
      omega
  have hA4_prop : ∀ q ∈ A4, Module.finrank (ZMod 2) (sc0_WJ0.U q) ≤ 1 ∧
      ∀ p ∈ sc0_WJ0.U q, sc0_WJ0.keptSyndWt q p ≤ 2 := fun q hq => by
    by_cases hqP : q ∈ suppP
    · have hbot : sc0_WJ0.U q = ⊥ := by simp [sc0_WJ0, U_WJ0, hqP]
      refine ⟨by rw [hbot, finrank_bot]; exact Nat.zero_le 1, fun p hp => ?_⟩
      rw [hbot] at hp
      have hp0 : p = 0 := by simpa using hp
      subst hp0; simp [SiteCode.keptSyndWt, singlePauli, symp]
    · have hEq : sc0_WJ0.U q = U_WJ q := by simp [sc0_WJ0, U_WJ0, hqP]
      have h3 : q ∉ A3 := Finset.disjoint_right.mp hd_A3_A4 hq
      have hUP_bot : U_P q = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro p hp
        refine Submodule.span_induction ?_ rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2])
          (fun _ _ _ h1 => by simp [h1]) hp
        rintro p ⟨i, hi⟩
        exfalso; exact hqP (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Prod.fst hi⟩)
      have hUfull_eq : U_full q = Submodule.span (ZMod 2) {(hA4_pick q hq).choose} := by
        dsimp only [U_full]; rw [hUP_bot, sup_bot_eq]; simp [U_sel, h3, hq]
      have hdim1 : Module.finrank (ZMod 2) (U_WJ q) = 1 := by
        have h1 := finrank_symp1Perp (U_full q)
        have h2 : Module.finrank (ZMod 2) (U_full q) = 1 := by
          rw [hUfull_eq, finrank_span_singleton (hA4_pick q hq).choose_spec.1]
        change Module.finrank (ZMod 2) (symp1Perp (U_full q)) = 1
        omega
      refine ⟨by rw [hEq, hdim1], fun p hp => ?_⟩
      rw [hEq] at hp
      have hmem_span : p ∈ Submodule.span (ZMod 2) {(hA4_pick q hq).choose} := by
        have hperpeq : U_WJ q = U_full q := by
          have hsub : U_full q ≤ U_WJ q := by
            rw [hUfull_eq, Submodule.span_le, Set.singleton_subset_iff]
            intro u hu
            rw [hUfull_eq, Submodule.mem_span_singleton] at hu
            obtain ⟨c, rfl⟩ := hu
            simp only [symp1, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
            have hz2 : ∀ x : ZMod 2, x + x = 0 := CharTwo.add_self_eq_zero
            calc c * (hA4_pick q hq).choose.1 * (hA4_pick q hq).choose.2 +
                 c * (hA4_pick q hq).choose.2 * (hA4_pick q hq).choose.1
                = (c * (hA4_pick q hq).choose.1 * (hA4_pick q hq).choose.2) +
                  (c * (hA4_pick q hq).choose.1 * (hA4_pick q hq).choose.2) := by ring
              _ = 0 := hz2 _
          symm; exact Submodule.eq_of_le_of_finrank_eq hsub (by
            rw [hUfull_eq, finrank_span_singleton (hA4_pick q hq).choose_spec.1]
            exact hdim1.symm)
        rw [← hUfull_eq, ← hperpeq]; exact hp
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hmem_span
      rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
      · simp [SiteCode.keptSyndWt, singlePauli, symp]
      · rw [one_smul]
        calc sc0_WJ0.keptSyndWt q (hA4_pick q hq).choose
            ≤ binWeight (syndrome st.R (singlePauli q (hA4_pick q hq).choose)) :=
              Finset.card_le_card fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
          _ = 2 := (hA4_pick q hq).choose_spec.2
  -- Verify `blockRank` hypotheses for `siteCode_WJ0_LP_rows`
  have hr_sum : ∀ kept' ⊆ sc0_WJ0.kept, kept'.card ≤ ∑ q : Fin st.m, blockRank st.R U_full kept' q :=
    fun kept' _ => card_le_sum_blockRank st.R U_full hsurj_full kept'
  have hr_le : ∀ kept' ⊆ sc0_WJ0.kept, ∀ q : Fin st.m,
      blockRank st.R U_full kept' q ≤ (kept'.filter fun a => (st.R a).1 q ≠ 0 ∨ (st.R a).2 q ≠ 0).card :=
    fun kept' _ q => blockRank_le_inc st.R U_full kept' q
  have hr_dim2 : ∀ kept' ⊆ sc0_WJ0.kept, ∀ q : Fin st.m,
      Module.finrank (ZMod 2) (sc0_WJ0.U q) = 2 → blockRank st.R U_full kept' q = 0 := by
    intro kept' _ q hd2
    have hqP : q ∉ suppP := by
      intro h
      have hbot : sc0_WJ0.U q = ⊥ := by simp [sc0_WJ0, U_WJ0, h]
      rw [hbot, finrank_bot] at hd2; omega
    have hEq : sc0_WJ0.U q = symp1Perp (U_full q) := by simp [sc0_WJ0, U_WJ0, hqP, U_WJ]
    rw [hEq] at hd2
    have hfull0 : Module.finrank (ZMod 2) (U_full q) = 0 := by
      have := finrank_symp1Perp (U_full q); omega
    have := blockRank_le_finrank st.R U_full kept' q; omega
  have hr_wt3 : ∀ kept' ⊆ sc0_WJ0.kept, ∀ q : Fin st.m,
      (∃ p ∈ sc0_WJ0.U q, p ≠ 0 ∧ 3 ≤ sc0_WJ0.keptSyndWt q p) → blockRank st.R U_full kept' q = 0 := by
    intro kept' _ q ⟨p, hpU, hp0, hwt3⟩
    have hqP : q ∉ suppP := by
      intro h
      have hbot : sc0_WJ0.U q = ⊥ := by simp [sc0_WJ0, U_WJ0, h]
      rw [hbot] at hpU; exact hp0 (by simpa using hpU)
    have hqA3 : q ∉ A3 := fun h3 => hp0 (by rw [hA3_bot q h3] at hpU; simpa using hpU)
    have hqA4 : q ∉ A4 := fun h4 => by have := (hA4_prop q h4).2 p hpU; omega
    have hUP_bot : U_P q = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro p' hp'
      refine Submodule.span_induction ?_ rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2])
        (fun _ _ _ h1 => by simp [h1]) hp'
      rintro p' ⟨i, hi⟩; exfalso
      exact hqP (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Prod.fst hi⟩)
    have hUfull_bot : U_full q = ⊥ := by
      dsimp only [U_full]; rw [hUP_bot, sup_bot_eq]; simp [U_sel, hqA3, hqA4]
    have := blockRank_le_finrank st.R U_full kept' q; rw [hUfull_bot, finrank_bot] at this; omega
  have hr_ne_bot : ∀ kept' ⊆ sc0_WJ0.kept, ∀ q : Fin st.m,
      sc0_WJ0.U q ≠ ⊥ → blockRank st.R U_full kept' q ≤ 1 := by
    intro kept' _ q hne
    have hqP : q ∉ suppP := fun h => hne (by simp [sc0_WJ0, U_WJ0, h])
    have hqA3 : q ∉ A3 := fun h3 => hne (hA3_bot q h3)
    have hUP_bot : U_P q = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro p' hp'
      refine Submodule.span_induction ?_ rfl (fun _ _ _ _ h1 h2 => by simp [h1, h2])
        (fun _ _ _ h1 => by simp [h1]) hp'
      rintro p' ⟨i, hi⟩; exfalso
      exact hqP (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Prod.fst hi⟩)
    have hfull_le1 : Module.finrank (ZMod 2) (U_full q) ≤ 1 := by
      by_cases h4 : q ∈ A4
      · have hEq : U_full q = Submodule.span (ZMod 2) {(hA4_pick q h4).choose} := by
          dsimp only [U_full]; rw [hUP_bot, sup_bot_eq]; simp [U_sel, hqA3, h4]
        rw [hEq, finrank_span_singleton (hA4_pick q h4).choose_spec.1]
      · have hEq : U_full q = ⊥ := by
          dsimp only [U_full]; rw [hUP_bot, sup_bot_eq]; simp [U_sel, hqA3, h4]
        rw [hEq, finrank_bot]; exact Nat.zero_le 1
    exact (blockRank_le_finrank st.R U_full kept' q).trans hfull_le1
  have hK0 : 2 * (k : ℝ) - ((st.s : ℝ) - (a_nat : ℝ)) - (n : ℝ) / B ≤
      (sc0_WJ0.totalDim : ℝ) - (sc0_WJ0.kept.card : ℝ) := by
    have hm_eq : (st.m : ℝ) = (k : ℝ) + (st.s : ℝ) := by exact_mod_cast hst_ms
    have h1 : 2 * (st.m : ℝ) ≤ (sc0_WJ.totalDim : ℝ) + (l : ℝ) + ((st.s : ℝ) - (a_nat : ℝ)) := by
      have hnat : 2 * st.m ≤ sc0_WJ.totalDim + l + (st.s - a_nat) := by omega
      have hcast : 2 * (st.m : ℝ) ≤ (sc0_WJ.totalDim : ℝ) + (l : ℝ) + ((st.s - a_nat : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub ha_le_s] at hcast; linarith
    have h2 : (sc0_WJ.totalDim : ℝ) ≤ (sc0_WJ0.totalDim : ℝ) + ((st.s : ℝ) - (a_nat : ℝ)) := by
      have hcast : (sc0_WJ.totalDim : ℝ) ≤ (sc0_WJ0.totalDim : ℝ) + ((st.s - a_nat : ℕ) : ℝ) := by exact_mod_cast hWJ0_dim
      rw [Nat.cast_sub ha_le_s] at hcast; exact hcast
    have h3 : (sc0_WJ0.kept.card : ℝ) + (t_nat : ℝ) ≤ (st.s : ℝ) := by exact_mod_cast hkeptWJ0_le
    linarith
  have hWJ0_kept_le : sc0_WJ0.kept.card ≤ n := by change kept_WJ0.card ≤ n; omega
  obtain ⟨p_r, x_r, y_r, u_r, Q_r, E2_r, hy_nn, hI4, hI7, hI8, hI9, hI10, hI11, hI12, hI13⟩ :=
    siteCode_WJ0_LP_rows hn hw hT sc0_WJ0 hkeptWJ0_le hWJ0_kept_le hWJ0_dim_le hcost hd hK0
      A3 A4 A5 hNonLG hA3_bot hA4_prop (blockRank st.R U_full)
      hr_sum hr_le hr_dim2 hr_wt3 hr_ne_bot
  -- Assemble the `Profile` and verify all `Rows z w ε D`!
  let z : Profile :=
    { k := (k : ℝ), n := (n : ℝ), s := (st.s : ℝ), a := (a_nat : ℝ), t := (t_nat : ℝ),
      m3 := (A3.card : ℝ), m4 := (A4.card : ℝ), m5 := (A5.card : ℝ),
      p := p_r, x := x_r, y := y_r, u := u_r, Q := Q_r, E := E2_r }
  have hslack_le_ε : max (3 * ((n : ℝ) / B) + 4 * (w : ℝ) * (n : ℝ) / (T : ℝ)) D ≤ ε := by
    have hD_def : D = (n : ℝ) / B + ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ) := rfl
    have hε_def : ε = 17 * ((n : ℝ) / B) + 20 * (w : ℝ) * (n : ℝ) / (T : ℝ) := rfl
    apply max_le
    · have : 0 ≤ (n : ℝ) / B := by positivity
      have hwn : 0 ≤ (w : ℝ) * (n : ℝ) / (T : ℝ) := by positivity
      have h4 : 4 * (w : ℝ) * (n : ℝ) / (T : ℝ) = 4 * ((w : ℝ) * (n : ℝ) / (T : ℝ)) := by ring
      have h20 : 20 * (w : ℝ) * (n : ℝ) / (T : ℝ) = 20 * ((w : ℝ) * (n : ℝ) / (T : ℝ)) := by ring
      linarith
    · have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
      have hw3 : ((w + 1 : ℕ) : ℝ) ≤ 20 * (w : ℝ) := by push_cast; linarith [show (3 : ℝ) ≤ (w : ℝ) by exact_mod_cast hw]
      have hdiv : ((w + 1 : ℕ) : ℝ) * (n : ℝ) / (T : ℝ) ≤ 20 * (w : ℝ) * (n : ℝ) / (T : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw3 (Nat.cast_nonneg n)) hT_pos.le
      have : 0 ≤ (n : ℝ) / B := by positivity
      linarith
  refine ⟨z, rfl, rfl, by change (a_nat : ℝ) ≤ (st.s : ℝ); exact_mod_cast ha_le_s, ?_⟩
  refine
    { budget := by
        have hcast : (st.s : ℝ) + (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hst_sk
        change (st.s : ℝ) ≤ (n : ℝ) - (k : ℝ); linarith
      origin := by
        have hdisj1 : Disjoint (A3 ∪ A4) A5 := Finset.disjoint_union_left.mpr ⟨hd_A3_A5, hd_A4_A5⟩
        have hLG_card : LG.card = A3.card + A4.card + A5.card := by
          rw [← hA_cov, Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hd_A3_A4]
        have htot : LG.card + LGᶜ.card = st.m := by
          simp [Fintype.card_fin]
        have hcast : (A3.card : ℝ) + (A4.card : ℝ) + (A5.card : ℝ) + (LGᶜ.card : ℝ) = (k : ℝ) + (st.s : ℝ) := by
          exact_mod_cast (by omega : A3.card + A4.card + A5.card + LGᶜ.card = k + st.s)
        rw [hA_cov] at hNonLG
        linarith
      nonneg := hy_nn
      i3 := by
        have hm_eq : (st.m : ℝ) = (k : ℝ) + (st.s : ℝ) := by exact_mod_cast hst_ms
        have h1 : 2 * (st.m : ℝ) ≤ (sc0_WJ.totalDim : ℝ) + (l : ℝ) + ((st.s : ℝ) - (a_nat : ℝ)) := by
          have hnat : 2 * st.m ≤ sc0_WJ.totalDim + l + (st.s - a_nat) := by omega
          have hcast : 2 * (st.m : ℝ) ≤ (sc0_WJ.totalDim : ℝ) + (l : ℝ) + ((st.s - a_nat : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub ha_le_s] at hcast; linarith
        have hkept_st : (sc0_WJ.kept.card : ℝ) ≤ (st.s : ℝ) - (t_nat : ℝ) := by
          have : (sc0_WJ.kept.card : ℝ) + (t_nat : ℝ) ≤ (st.s : ℝ) := by exact_mod_cast hkeptWJ_le
          linarith
        have h2w2 : 0 ≤ 2 * (w : ℝ) + 2 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hkept_st h2w2
        linarith
      i4 := hI4.trans hslack_le_ε
      i5 := by
        have hrow : ∑ a : Fin st.s, pauliWeight (st.R a) ≤ w * st.s :=
          (Finset.sum_le_sum fun a _ => st.row_wt a).trans_eq
            (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm])
        have hswap : ∑ a : Fin st.s, pauliWeight (st.R a) = ∑ q : Fin st.m, degSt q := by
          simp only [degSt, pauliWeight, pauliSupp, Finset.card_eq_sum_ones]
          simp_rw [Finset.sum_filter]; exact Finset.sum_comm
        rw [hswap] at hrow
        have hdisj1 : Disjoint (A3 ∪ A4) A5 := Finset.disjoint_union_left.mpr ⟨hd_A3_A5, hd_A4_A5⟩
        have hsub : ∑ q ∈ (A3 ∪ A4) ∪ A5, degSt q ≤ w * st.s :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _).trans hrow
        rw [Finset.sum_union hdisj1, Finset.sum_union hd_A3_A4] at hsub
        have h3 : 3 * A3.card = ∑ q ∈ A3, degSt q := by
          trans (∑ _q ∈ A3, 3)
          · rw [Finset.sum_const, smul_eq_mul, mul_comm]
          · exact Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp hq).2.symm
        have h4 : 4 * A4.card = ∑ q ∈ A4, degSt q := by
          trans (∑ _q ∈ A4, 4)
          · rw [Finset.sum_const, smul_eq_mul, mul_comm]
          · exact Finset.sum_congr rfl fun q hq => (Finset.mem_filter.mp hq).2.symm
        have h5 : 5 * A5.card ≤ ∑ q ∈ A5, degSt q := by
          calc 5 * A5.card = ∑ _q ∈ A5, 5 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ q ∈ A5, degSt q := Finset.sum_le_sum fun q hq => (Finset.mem_filter.mp hq).2
        have hnat : 3 * A3.card + 4 * A4.card + 5 * A5.card ≤ w * st.s := by omega
        have hR : 3 * (A3.card : ℝ) + 4 * (A4.card : ℝ) + 5 * (A5.card : ℝ) ≤ (w : ℝ) * (st.s : ℝ) := by
          exact_mod_cast hnat
        have hε_nn : 0 ≤ ε := by positivity
        linarith
      i6 := by
        have hlR : (l : ℝ) = 2 * (A3.card : ℝ) + (A4.card : ℝ) := by exact_mod_cast hl_eq
        have : 0 ≤ (n : ℝ) / B := by positivity
        have : 0 ≤ 20 * (w : ℝ) * (n : ℝ) / (T : ℝ) := by positivity
        linarith
      i7 := hI7.trans hslack_le_ε
      i8 := hI8.trans hslack_le_ε
      i9 := hI9.trans hslack_le_ε
      i10 := hI10.trans hslack_le_ε
      i11 := hI11.trans hslack_le_ε
      i12 := hI12.trans hslack_le_ε
      i13 := hI13.trans hslack_le_ε }

/-- **Theorem 1(b) Full End-to-End Asymptotic Non-CSS Rate Ceilings (`eq:noncss-ceiling`):**
For any sequence of binary stabilizer codes `[[n_i, k_i, d_i]]` of maximum check weight `w ≥ 3`
(`ExistsBinaryStabilizerCode (n i) (k i) (d i) w`) with `n_i → ∞` and `d_i / ln n_i → ∞`:
- At `w = 3`: `limsup (k_i / n_i) ≤ 0`,
- At `w = 4`: `limsup (k_i / n_i) ≤ 5 / 42`,
- For `w ≥ 5`: `limsup (k_i / n_i) ≤ (w - 3) * (w - 2) / (w^2 + 1)`. -/
theorem thm_rate_ceilings_noncss_end_to_end
    (w : ℕ) (hw : 3 ≤ w) (n k : ℕ → ℕ) (d : ℕ → ℝ)
    (hn : Tendsto n atTop atTop)
    (hd : Tendsto (fun i => d i / Real.log (n i : ℝ)) atTop atTop)
    (hcode : ∀ i, ExistsBinaryStabilizerCode (n i) (k i) (d i) w) :
    (w = 3 → limsup (fun i => (k i : ℝ) / (n i : ℝ)) atTop ≤ 0) ∧
    (w = 4 → limsup (fun i => (k i : ℝ) / (n i : ℝ)) atTop ≤ 5 / 42) ∧
    (5 ≤ w → limsup (fun i => (k i : ℝ) / (n i : ℝ)) atTop ≤
      ((w : ℝ) - 3) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 1)) := by
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun i => (k i : ℝ) / (n i : ℝ)) :=
    isCoboundedUnder_le_of_le atTop (x := 0) fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  -- Helper: for any fixed `T ≥ 1`, eventually `noncss_superlog_rows` applies at `T`!
  have hev_T : ∀ T : ℕ, 1 ≤ T → ∀ᶠ i in atTop,
      1 ≤ n i ∧
      ∃ z : Profile, z.k = (k i : ℝ) ∧ z.n = (n i : ℝ) ∧ z.a ≤ z.s ∧
        Rows z w (17 * ((n i : ℝ) / ((w + 1 : ℕ) : ℝ) ^ T) + 20 * (w : ℝ) * (n i : ℝ) / (T : ℝ))
          ((n i : ℝ) / ((w + 1 : ℕ) : ℝ) ^ T + ((w + 1 : ℕ) : ℝ) * (n i : ℝ) / (T : ℝ)) := by
    intro T hT
    have hn2 : ∀ᶠ i in atTop, 2 ≤ n i := hn.eventually (Filter.eventually_ge_atTop 2)
    have hdg : ∀ᶠ i in atTop, 16 * ((w + 1 : ℕ) : ℝ) ^ (6 * T) ≤ d i / Real.log (n i : ℝ) :=
      hd.eventually (Filter.eventually_ge_atTop _)
    filter_upwards [hn2, hdg] with i hni hdi
    have hlog_pos : 0 < Real.log (n i : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n i))
    have hlog2 : Real.log (2 * (n i : ℝ)) ≤ 2 * Real.log (n i : ℝ) := by
      rw [Real.log_mul (by norm_num) (by positivity)]
      have h2le : Real.log 2 ≤ Real.log (n i : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hni)
      linarith
    have hd_ge : 8 * ((w + 1 : ℕ) : ℝ) ^ (6 * T) * Real.log (2 * (n i : ℝ)) ≤ d i := by
      have h1 : 16 * ((w + 1 : ℕ) : ℝ) ^ (6 * T) * Real.log (n i : ℝ) ≤ d i :=
        (le_div_iff₀ hlog_pos).mp hdi
      have hpow_nn : 0 ≤ ((w + 1 : ℕ) : ℝ) ^ (6 * T) := by positivity
      nlinarith
    exact ⟨by omega, noncss_superlog_rows (by omega) hw hT (hcode i) hd_ge⟩
  -- For any `η > 0`, pick `T` large enough so the slack divided by `n` is `< η`!
  have hpick_T : ∀ (C1 C2 η : ℝ), 0 ≤ C1 → 0 ≤ C2 → 0 < η →
      ∃ T : ℕ, 1 ≤ T ∧ C1 / ((w + 1 : ℕ) : ℝ) ^ T + C2 / (T : ℝ) < η := by
    intro C1 C2 η hC1 hC2 hη
    have hw1 : (2 : ℝ) ≤ ((w + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ w + 1)
    obtain ⟨T, hT⟩ := exists_nat_gt (max 1 ((2 * C1 + 2 * C2) / η))
    have hT1 : 1 ≤ T := by
      have : (1 : ℝ) < (T : ℝ) := lt_of_le_of_lt (le_max_left _ _) hT
      exact_mod_cast this.le
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_ge : (T : ℝ) ≤ ((w + 1 : ℕ) : ℝ) ^ T := by
      calc (T : ℝ) ≤ (2 : ℝ) ^ T := by exact_mod_cast (Nat.lt_two_pow_self (n := T)).le
        _ ≤ ((w + 1 : ℕ) : ℝ) ^ T := pow_le_pow_left₀ (by norm_num) hw1 T
    have hT_big : (2 * C1 + 2 * C2) / η < (T : ℝ) := lt_of_le_of_lt (le_max_right _ _) hT
    have h1 : 2 * C1 + 2 * C2 < η * (T : ℝ) := by
      have := (div_lt_iff₀ hη).mp hT_big; linarith
    refine ⟨T, hT1, ?_⟩
    have hdiv1 : C1 / ((w + 1 : ℕ) : ℝ) ^ T ≤ C1 / (T : ℝ) :=
      div_le_div_of_nonneg_left hC1 hT_pos hpow_ge
    have hdiv2 : (C1 + C2) / (T : ℝ) < η := by
      rw [div_lt_iff₀ hT_pos]; linarith
    linarith [add_div C1 C2 (T : ℝ)]
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    refine le_of_forall_pos_le_add fun η hη => ?_
    rw [zero_add]
    obtain ⟨T, hT, hTη⟩ := hpick_T ((7 * 17 + 15) / 25) ((7 * 20 * 3 + 15 * 4) / 25) η
      (by norm_num) (by norm_num) hη
    refine limsup_le_of_le hcob ?_
    filter_upwards [hev_T T hT] with i ⟨hni, z, hzk, hzn, hza, hrows⟩
    have h3 := dual_three hrows hza
    have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hzk] at h3
    have hdiv : (k i : ℝ) / (n i : ℝ) ≤
        ((7 * 17 + 15) / 25) / ((3 + 1 : ℕ) : ℝ) ^ T + ((7 * 20 * 3 + 15 * 4) / 25) / (T : ℝ) := by
      rw [div_le_iff₀ hni_pos]
      have hring : (((7 * 17 + 15) / 25) / ((3 + 1 : ℕ) : ℝ) ^ T + ((7 * 20 * 3 + 15 * 4) / 25) / (T : ℝ)) * (n i : ℝ) =
          (7 * (17 * ((n i : ℝ) / ((3 + 1 : ℕ) : ℝ) ^ T) + 20 * (3 : ℝ) * (n i : ℝ) / (T : ℝ)) +
           15 * ((n i : ℝ) / ((3 + 1 : ℕ) : ℝ) ^ T + ((3 + 1 : ℕ) : ℝ) * (n i : ℝ) / (T : ℝ))) / 25 := by
        push_cast; ring
      rw [hring]; linarith
    exact hdiv.trans hTη.le
  · rintro rfl
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨T, hT, hTη⟩ := hpick_T ((126 * 17 + 125) / 210) ((126 * 20 * 4 + 125 * 5) / 210) η
      (by norm_num) (by norm_num) hη
    refine limsup_le_of_le hcob ?_
    filter_upwards [hev_T T hT] with i ⟨hni, z, hzk, hzn, _, hrows⟩
    have h4 := dual_four hrows
    have hy := hrows.nonneg
    have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hzk, hzn] at h4
    have hdiv : (k i : ℝ) / (n i : ℝ) ≤ 5 / 42 +
        (((126 * 17 + 125) / 210) / ((4 + 1 : ℕ) : ℝ) ^ T + ((126 * 20 * 4 + 125 * 5) / 210) / (T : ℝ)) := by
      rw [div_le_iff₀ hni_pos]
      have hring : (5 / 42 + (((126 * 17 + 125) / 210) / ((4 + 1 : ℕ) : ℝ) ^ T +
          ((126 * 20 * 4 + 125 * 5) / 210) / (T : ℝ))) * (n i : ℝ) =
          (25 * (n i : ℝ) +
           126 * (17 * ((n i : ℝ) / ((4 + 1 : ℕ) : ℝ) ^ T) + 20 * (4 : ℝ) * (n i : ℝ) / (T : ℝ)) +
           125 * ((n i : ℝ) / ((4 + 1 : ℕ) : ℝ) ^ T + ((4 + 1 : ℕ) : ℝ) * (n i : ℝ) / (T : ℝ))) / 210 := by
        push_cast; ring
      rw [hring]; linarith
    linarith
  · intro hw5
    have hw5R : (5 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw5
    have hden_pos : (0 : ℝ) < 4 * ((w : ℝ) ^ 2 + 1) := by nlinarith
    refine le_of_forall_pos_le_add fun η hη => ?_
    set C1 : ℝ := ((14 * (w : ℝ) - 11) * 17 + (16 * (w : ℝ) - 22)) / (4 * ((w : ℝ) ^ 2 + 1))
    set C2 : ℝ := ((14 * (w : ℝ) - 11) * (20 * (w : ℝ)) + (16 * (w : ℝ) - 22) * ((w + 1 : ℕ) : ℝ)) / (4 * ((w : ℝ) ^ 2 + 1))
    obtain ⟨T, hT, hTη⟩ := hpick_T C1 C2 η
      (div_nonneg (by nlinarith) hden_pos.le)
      (div_nonneg (by push_cast; nlinarith) hden_pos.le) hη
    refine limsup_le_of_le hcob ?_
    filter_upwards [hev_T T hT] with i ⟨hni, z, hzk, hzn, _, hrows⟩
    have h5 := dual_wide hw5R hrows
    have hy := mul_nonneg (show 0 ≤ 2 * (w : ℝ) - 7 by linarith) hrows.nonneg
    have hni_pos : (0 : ℝ) < (n i : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hzk, hzn] at h5
    have hdiv : (k i : ℝ) / (n i : ℝ) ≤ ((w : ℝ) - 3) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 1) +
        (C1 / ((w + 1 : ℕ) : ℝ) ^ T + C2 / (T : ℝ)) := by
      rw [div_le_iff₀ hni_pos]
      have hring : (((w : ℝ) - 3) * ((w : ℝ) - 2) / ((w : ℝ) ^ 2 + 1) +
          (C1 / ((w + 1 : ℕ) : ℝ) ^ T + C2 / (T : ℝ))) * (n i : ℝ) =
          (4 * ((w : ℝ) - 3) * ((w : ℝ) - 2) * (n i : ℝ) +
           (14 * (w : ℝ) - 11) * (17 * ((n i : ℝ) / ((w + 1 : ℕ) : ℝ) ^ T) + 20 * (w : ℝ) * (n i : ℝ) / (T : ℝ)) +
           (16 * (w : ℝ) - 22) * ((n i : ℝ) / ((w + 1 : ℕ) : ℝ) ^ T + ((w + 1 : ℕ) : ℝ) * (n i : ℝ) / (T : ℝ))) /
          (4 * ((w : ℝ) ^ 2 + 1)) := by
        simp only [C1, C2]; field_simp [(show (w : ℝ) ^ 2 + 1 ≠ 0 by nlinarith)]; ring
      rw [hring, le_div_iff₀ hden_pos]
      linarith
    linarith

end InfoTheory.PaperProofs.QldpcOptimalWeightSingleShotThresholdsSupport.NonCssRateCeilingsEndToEnd
