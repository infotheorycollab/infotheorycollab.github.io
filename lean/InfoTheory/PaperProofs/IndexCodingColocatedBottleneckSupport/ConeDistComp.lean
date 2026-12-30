import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.RadialEquivalence
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.SkimDistance
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertGadgetColPrim
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.WeakQueries
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset Metric Filter Topology

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Problems.LinearInformationInequalityDecidability
namespace ConeDistComp

/-- Uniform computability of the $\ell_\infty$ distance $(n, h) \mapsto d_\infty(h, \overline{\Gamma^*_n})$
on rational inputs $h \in \mathbb{Q}^{2^n - 1}$. -/
def UniformConeDist : Prop :=
  ∃ f : Algorithm.Query Radial.Point → Bool, Computable f ∧
    ∀ (v : Radial.Point) (p q k : ℕ),
      (coneDist (codePoint v.1.1 v) ≤ (p : ℝ) / ((q + 1 : ℕ) : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) →
        f (v, p, q, k) = true) ∧
      ((p : ℝ) / ((q + 1 : ℕ) : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) ≤ coneDist (codePoint v.1.1 v) →
        f (v, p, q, k) = false)

lemma amem_iff_coneDist_zero (v : Radial.Point) :
    AMEM v ↔ coneDist (codePoint v.1.1 v) = 0 := by
  have h1 : AMEM v ↔ InAlmostEntropicCone v.1.arity (codePoint v.1.1 v) :=
    ⟨fun h => (Radial.cap_test v).mp h |>.1, fun h => (Radial.cap_test v).mpr ⟨h, by
      let i : Fin (2 ^ v.1.arity) := ⟨2 ^ v.1.arity - 1, Nat.sub_lt (by positivity) (by decide)⟩
      have he : maskSubset v.1.arity i.val = univ := maskSubset_top _
      rw [← he, Radial.mask _ v i]
      unfold Radial.budget
      rw [div_le_iff₀ (by positivity)]
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (by simp))
      simp [SignedCode.value, i]⟩⟩
  rw [h1]
  exact ((almost_cone v.1.arity).closed.mem_iff_infDist_zero ⟨0, (almost_cone v.1.arity).zero⟩)

theorem hcg_of_coneDist (h : UniformConeDist) : Radial.HCG := by
  obtain ⟨f, hf, hspec⟩ := h
  apply Radial.equivalent.1.mpr
  apply re_iff_stage.mpr
  let g : Radial.Point → ℕ → Bool := fun v k => !(f (v, 1, 2 * k + 1, 2 * k + 1))
  have hg : Computable₂ g := by
    have h2 : Computable (fun z : Radial.Point × ℕ => 2 * z.2 + 1) :=
      Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) Computable.snd)
    have hq : Computable (fun z : Radial.Point × ℕ => (z.1, 1, 2 * z.2 + 1, 2 * z.2 + 1)) :=
      Computable.fst.pair ((Computable.const 1).pair (h2.pair h2))
    exact Primrec.not.to_comp.comp (hf.comp hq)
  refine ⟨g, hg, fun v => ?_⟩
  rw [amem_iff_coneDist_zero]
  constructor
  · intro hne
    have hpos : 0 < coneDist (codePoint v.1.1 v) :=
      lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / coneDist (codePoint v.1.1 v))
    refine ⟨k, ?_⟩
    have hle : (1 : ℝ) / ((2 * k + 1 + 1 : ℕ) : ℝ) + 1 / ((2 * k + 1 + 1 : ℕ) : ℝ) ≤
        coneDist (codePoint v.1.1 v) := by
      have h1 : (1 : ℝ) / ((2 * k + 1 + 1 : ℕ) : ℝ) + 1 / ((2 * k + 1 + 1 : ℕ) : ℝ) =
          1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [h1, div_le_iff₀ (by positivity)]
      have hk' := (div_lt_iff₀ hpos).mp hk
      push_cast
      nlinarith
    have hfalse := (hspec v 1 (2 * k + 1) (2 * k + 1)).2 (by simpa using hle)
    simp [g, hfalse]
  · rintro ⟨k, hk⟩ hzero
    have htrue := (hspec v 1 (2 * k + 1) (2 * k + 1)).1 (by rw [hzero]; simp)
    simp [g, htrue] at hk

def maxAbs (v : Radial.Point) : ℕ :=
  ((List.range (2 ^ v.1.arity)).map (fun i => (v.1.atMask i).1 + (v.1.atMask i).2)).foldl max 0

lemma prim_maxAbs : Primrec maxAbs := by
  unfold maxAbs
  have hm : Primrec (fun v : Radial.Point =>
      (List.range (2 ^ v.1.arity)).map (fun i => (v.1.atMask i).1 + (v.1.atMask i).2)) :=
    Primrec.list_map
      (Primrec.list_range.comp (CertGadget.p2.comp (IneqCode.prim_arity.comp Primrec.fst)))
      (Primrec.nat_add.comp
        (Primrec.fst.comp (IneqCode.prim_atMask.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))
        (Primrec.snd.comp (IneqCode.prim_atMask.comp (Primrec.fst.comp Primrec.fst) Primrec.snd))).to₂
  have hfold : Primrec (fun l : List ℕ => l.foldl max 0) := by
    have hmax : Primrec₂ (max : ℕ → ℕ → ℕ) :=
      (Primrec.ite Primrec.nat_le Primrec.snd Primrec.fst).to₂.of_eq fun a b => by
        by_cases h : a ≤ b
        · simp [h]
        · simp [h]; omega
    have hr := Primrec.list_foldr Primrec.list_reverse (Primrec.const 0)
      (hmax.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
    exact hr.of_eq fun l => by
      have : ∀ (xs : List ℕ) (a : ℕ), xs.foldr (fun x acc => max acc x) a = xs.reverse.foldl max a := by
        intro xs
        induction xs with
        | nil => intro a; rfl
        | cons x xs ih =>
          intro a
          simp only [List.foldr_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
            List.foldl_nil, ih]
      simpa [List.reverse_reverse] using (this l.reverse 0).symm
  exact hfold.comp hm

lemma le_foldl_max {l : List ℕ} {a : ℕ} (init : ℕ) (h : a ∈ l) : a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons] at h ⊢
    rcases h with rfl | h
    · have hle : ∀ (ys : List ℕ) (z : ℕ), z ≤ ys.foldl max z := by
        intro ys
        induction ys with
        | nil => intro z; exact le_rfl
        | cons y ys ihy =>
          intro z
          exact (le_max_left z y).trans (ihy _)
      exact (le_max_right init a).trans (hle xs _)
    · exact ih _ h

lemma norm_le_maxAbs (v : Radial.Point) : ‖codePoint v.1.1 v‖ ≤ maxAbs v := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr
  intro A
  obtain ⟨m, rfl⟩ := (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective
    v.1.arity).2 A
  rw [Radial.mask v.1.1 v m, Real.norm_eq_abs, abs_div,
    abs_of_pos (show (0 : ℝ) < (v.2 + 1 : ℕ) by positivity)]
  have h1 : |((v.1.atMask m.val).value : ℝ)| ≤ ((v.1.atMask m.val).1 + (v.1.atMask m.val).2 : ℕ) := by
    simp only [SignedCode.value, Int.cast_sub, Int.cast_natCast, Nat.cast_add]
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (v.1.atMask m.val).1,
      Nat.cast_nonneg (α := ℝ) (v.1.atMask m.val).2]
  have h2 : (v.1.atMask m.val).1 + (v.1.atMask m.val).2 ≤ maxAbs v :=
    le_foldl_max 0 (List.mem_map.mpr ⟨m.val, List.mem_range.mpr m.isLt, rfl⟩)
  have h3 : |((v.1.atMask m.val).value : ℝ)| ≤ maxAbs v := h1.trans (Nat.cast_le.mpr h2)
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast Nat.succ_pos v.2)).trans h3

lemma coneDist_eq_truncation (v : Radial.Point) :
    coneDist (codePoint v.1.1 v) =
      infDist (codePoint v.1.1 v) (Radial.truncation v.1.arity (2 * maxAbs v + 1 : ℕ)) := by
  let h := codePoint v.1.1 v
  let B : ℝ := ((2 * maxAbs v + 1 : ℕ) : ℝ)
  have hsub : Radial.truncation v.1.arity B ⊆ {x | InAlmostEntropicCone v.1.arity x} := fun _ hx => hx.1
  have hne : (Radial.truncation v.1.arity B).Nonempty := ⟨0, (almost_cone _).zero, by positivity⟩
  unfold coneDist
  apply le_antisymm
  · exact infDist_le_infDist_of_subset hsub hne
  · apply (le_infDist ⟨0, (almost_cone _).zero⟩).mpr
    intro u hu
    by_cases hle : dist h u ≤ ‖h‖
    · have hu_norm : ‖u‖ ≤ 2 * ‖h‖ := by
        have ht : ‖u‖ ≤ ‖u - h‖ + ‖h‖ := by simpa using norm_add_le (u - h) h
        rw [dist_eq_norm, norm_sub_rev] at hle
        linarith
      have hu_univ : u univ ≤ B := by
        have h1 : u univ ≤ ‖u‖ := (le_abs_self _).trans (norm_le_pi_norm u univ)
        have h2 : ‖h‖ ≤ maxAbs v := norm_le_maxAbs v
        have hB : B = 2 * (maxAbs v : ℝ) + 1 := by simp [B]
        linarith
      exact infDist_le_dist_of_mem ⟨hu, hu_univ⟩
    · have h0 : infDist h (Radial.truncation v.1.arity B) ≤ dist h 0 :=
        infDist_le_dist_of_mem ⟨(almost_cone _).zero, by positivity⟩
      rw [dist_zero_right] at h0
      linarith

lemma close_codePoint_iff (a : ℕ) (v w : Radial.Point) {r : ℝ} (hr : 0 ≤ r) :
    dist (codePoint a v) (codePoint a w) ≤ r ↔
      ∀ i < 2 ^ (a + 1), Screening.read v i ≤ Screening.read w i + r ∧
        Screening.read w i ≤ Screening.read v i + r := by
  rw [dist_pi_le_iff hr]
  constructor
  · intro h i hi
    have hm := h (maskSubset (a + 1) i)
    rw [Radial.mask a v ⟨i, hi⟩, Radial.mask a w ⟨i, hi⟩, Real.dist_eq, abs_le] at hm
    unfold Screening.read
    constructor <;> linarith [hm.1, hm.2]
  · intro h A
    obtain ⟨m, rfl⟩ := (Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective
      (a + 1)).2 A
    rw [Radial.mask a v m, Radial.mask a w m, Real.dist_eq, abs_le]
    have hm := h m.val m.isLt
    unfold Screening.read at hm
    constructor <;> linarith [hm.1, hm.2]

theorem coneDist_of_hcg (h : Radial.HCG) : UniformConeDist := by
  obtain ⟨out, hout, hcor⟩ := h
  let test : Algorithm.Query Radial.Point × List Radial.Point → Prop := fun z =>
    ∃ w ∈ z.2, dist (codePoint z.1.1.1.1 z.1.1) (codePoint z.1.1.1.1 w) ≤
      (z.1.2.1 : ℝ) / ((z.1.2.2.1 + 1 : ℕ) : ℝ)
  have htest : PrimrecPred test := by
    apply CertGadget.exList Primrec.snd
    let Z := (Algorithm.Query Radial.Point × List Radial.Point) × Radial.Point
    have hv : Primrec (fun z : Z => z.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hw : Primrec (fun z : Z => z.2) := Primrec.snd
    have ha : Primrec (fun z : Z => z.1.1.1.1.1) := Primrec.fst.comp (Primrec.fst.comp hv)
    have hp : Primrec (fun z : Z => z.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hq : Primrec (fun z : Z => z.1.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    refine PrimrecPred.of_eq ?_ (fun z => (close_codePoint_iff z.1.1.1.1.1 z.1.1.1 z.2
      (by positivity)).symm)
    apply CertRec.allLt (CertGadget.p2.comp (Primrec.succ.comp ha))
    have h1 := Screening.at_read (hv.comp Primrec.fst) Primrec.snd
    have h2 := Screening.at_read (hw.comp Primrec.fst) Primrec.snd
    have hr : Screening.At (fun x : Z × ℕ => x.1.1.1.2.2.1 + 1)
        (fun x : Z × ℕ => (x.1.1.1.2.1 : ℝ) / ((x.1.1.1.2.2.1 + 1 : ℕ) : ℝ)) :=
      ⟨Primrec.succ.comp (hq.comp Primrec.fst), fun _ => Nat.succ_pos _, _, _,
        hp.comp Primrec.fst, Primrec.const 0, fun _ => by simp⟩
    exact (h1.le (h2.add hr)).and (h2.le (h1.add hr))
  let req : Algorithm.Query Radial.Point → Radial.Request := fun x =>
    (x.1.1.1, 2 * maxAbs x.1 + 1, 0, 2 * x.2.2.2 + 1)
  have hreq : Computable req := by
    have ha : Computable (fun x : Algorithm.Query Radial.Point => x.1.1.1) :=
      Computable.fst.comp (Computable.fst.comp Computable.fst)
    have hB : Computable (fun x : Algorithm.Query Radial.Point => 2 * maxAbs x.1 + 1) :=
      Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2) (prim_maxAbs.to_comp.comp Computable.fst))
    have hk : Computable (fun x : Algorithm.Query Radial.Point => 2 * x.2.2.2 + 1) :=
      Computable.succ.comp (Primrec.nat_mul.to_comp.comp (Computable.const 2)
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    exact ha.pair (hB.pair ((Computable.const 0).pair hk))
  have hdec : ComputablePred (fun x : Algorithm.Query Radial.Point => test (x, out (req x))) :=
    (htest.decide.to_comp.comp (Computable.id.pair (hout.comp hreq))).computablePred.of_eq
      fun x => by simp
  refine ⟨fun x => decide (test (x, out (req x))), hdec.decide, fun v p q k => ?_⟩
  let a := v.1.1
  let B := 2 * maxAbs v + 1
  let K := Radial.truncation (a + 1) (B : ℝ)
  let F := codePoint a '' {w | w ∈ out (a, B, 0, 2 * k + 1)}
  obtain ⟨hneF, hhd⟩ := hcor a B 0 (2 * k + 1)
  simp only [Nat.cast_zero, zero_add, div_one] at hhd
  have hhd' : hausdorffDist K F ≤ 1 / ((2 * k + 1 + 1 : ℕ) : ℝ) := by
    simpa [K, F, Nat.cast_add, Nat.cast_one] using hhd
  have hneK : K.Nonempty := ⟨0, (almost_cone _).zero, by positivity⟩
  have hfinF : F.Finite := (out (a, B, 0, 2 * k + 1)).finite_toSet.image _
  have hcompK : IsCompact K := Radial.compact (a + 1) (B : ℝ)
  have hneTop : hausdorffEDist K F ≠ ⊤ :=
    hausdorffEDist_ne_top_of_nonempty_of_bounded hneK hneF hcompK.isBounded hfinF.isBounded
  have hdiff : |infDist (codePoint a v) K - infDist (codePoint a v) F| ≤
      1 / ((2 * k + 1 + 1 : ℕ) : ℝ) := by
    have h1 : infDist (codePoint a v) F ≤ infDist (codePoint a v) K + hausdorffDist K F := by
      obtain ⟨u, hu, hu_eq⟩ := hcompK.exists_infDist_eq_dist hneK (codePoint a v)
      obtain ⟨y, hy, hy_eq⟩ := hfinF.isCompact.exists_infDist_eq_dist hneF u
      have h2 := infDist_le_dist_of_mem (x := codePoint a v) hy
      have h3 : dist u y ≤ hausdorffDist K F := by
        rw [← hy_eq]
        exact infDist_le_hausdorffDist_of_mem hu hneTop
      linarith [dist_triangle (codePoint a v) u y, hu_eq]
    have h2 : infDist (codePoint a v) K ≤ infDist (codePoint a v) F + hausdorffDist K F := by
      obtain ⟨y, hy, hy_eq⟩ := hfinF.isCompact.exists_infDist_eq_dist hneF (codePoint a v)
      obtain ⟨u, hu, hu_eq⟩ := hcompK.exists_infDist_eq_dist hneK y
      have h3 := infDist_le_dist_of_mem (x := codePoint a v) hu
      have h4 : dist y u ≤ hausdorffDist K F := by
        rw [← hu_eq, hausdorffDist_comm]
        exact infDist_le_hausdorffDist_of_mem hy (by rwa [hausdorffEDist_comm])
      linarith [dist_triangle (codePoint a v) y u, hy_eq]
    rw [abs_le]
    constructor <;> linarith [hhd']
  have hcone : coneDist (codePoint a v) = infDist (codePoint a v) K :=
    coneDist_eq_truncation v
  have hhalf : (1 : ℝ) / ((2 * k + 1 + 1 : ℕ) : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    exact_mod_cast (show k + 1 < 2 * k + 1 + 1 by omega)
  constructor
  · intro hle
    rw [decide_eq_true_eq]
    obtain ⟨y, ⟨w, hw, rfl⟩, hy_eq⟩ := hfinF.isCompact.exists_infDist_eq_dist hneF (codePoint a v)
    refine ⟨w, hw, ?_⟩
    rw [← hy_eq]
    rw [abs_le] at hdiff
    linarith
  · intro hge
    rw [decide_eq_false_iff_not]
    rintro ⟨w, hw, hdw⟩
    have hinf : infDist (codePoint a v) F ≤ dist (codePoint a v) (codePoint a w) :=
      infDist_le_dist_of_mem ⟨w, hw, rfl⟩
    rw [abs_le] at hdiff
    linarith

theorem hcg_iff_coneDist : Radial.HCG ↔ UniformConeDist :=
  ⟨coneDist_of_hcg, hcg_of_coneDist⟩

end ConeDistComp

open Lean in
run_cmd do
  for n in #[``ConeDistComp.UniformConeDist, ``ConeDistComp.hcg_of_coneDist,
      ``ConeDistComp.coneDist_of_hcg, ``ConeDistComp.hcg_iff_coneDist] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
