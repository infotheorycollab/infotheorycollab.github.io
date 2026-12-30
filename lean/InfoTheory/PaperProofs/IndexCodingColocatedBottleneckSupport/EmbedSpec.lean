import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.EmbedPrim
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.LiftedBounds
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Identity
import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.AllRanks
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
open InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open InfoTheory.Known.Certificates.IndexCodingSingleLetter
open Gadget CertGadget CertGadget.Enum
namespace Embed

lemma idxOf_eq_of_beq {α : Type} (b1 b2 : BEq α) (h : ∀ a b, b1.beq a b = b2.beq a b)
    (xs : List α) (x : α) :
    @List.idxOf α b1 x xs = @List.idxOf α b2 x xs := by
  cases b1; cases b2
  have heq : _ = _ := funext fun a => funext fun b => h a b
  subst heq
  rfl

lemma broadcastRate_of_iso {m n : ℕ} {G : IndexCodingInstance m} {H : IndexCodingInstance n}
    (e : Fin m ≃ Fin n) (he : ∀ i j, G.sideInfo i j ↔ H.sideInfo (e i) (e j)) :
    indexCodingBroadcastRate G = indexCodingBroadcastRate H := by
  have hcard : m = n := by simpa using Fintype.card_congr e
  have halpha (t : ℕ) : independence G (Word t) = independence H (Word t) := by
    let φ : (Fin m → Word t) ≃ (Fin n → Word t) :=
      Equiv.piCongrLeft' (fun _ => Word t) e
    have hstab : ∀ S : Finset (Fin m → Word t),
        Stable G S ↔ Stable H (S.image φ) := by
      intro S
      constructor
      · intro hS i x' hx' y' hy' hside
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hx'
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hy'
        have hside' : Side G (e.symm i) x y := fun j hj => by
          have hj' : H.sideInfo i (e j) := by simpa using (he (e.symm i) j).mp hj
          have := hside (e j) hj'
          simpa [φ] using this
        have := hS (e.symm i) x hx y hy hside'
        simpa [φ] using this
      · intro hS i x hx y hy hside
        have hside' : Side H (e i) (φ x) (φ y) := fun j hj => by
          have hj' : G.sideInfo i (e.symm j) := (he i (e.symm j)).mpr (by simpa using hj)
          simpa [φ] using hside (e.symm j) hj'
        have := hS (e i) (φ x) (mem_image_of_mem φ hx) (φ y) (mem_image_of_mem φ hy) hside'
        simpa [φ] using this
    apply le_antisymm
    · have hS := (hstab (maximumSet G (Word t))).mp (maximum_stable G (Word t))
      have hb := hS.bound
      rwa [card_image_of_injective _ φ.injective] at hb
    · have hS : Stable G ((maximumSet H (Word t)).image φ.symm) := (hstab _).mpr (by
        have : ((maximumSet H (Word t)).image φ.symm).image φ = maximumSet H (Word t) := by
          ext z; simp [Equiv.apply_symm_apply]
        rw [this]
        exact maximum_stable H (Word t))
      have hb := hS.bound
      rwa [card_image_of_injective _ φ.symm.injective] at hb
  rw [(confusion_rate G).1, (confusion_rate H).1]
  have hsav : savings G = savings H := by
    funext t
    simp [savings, alpha, halpha]
  rw [hsav, hcard]

variable {n : ℕ} [NeZero n]

def wTag : Lifted.Wire n → WTag
  | .inl l => .inl (label l)
  | .inr (.inl ⟨A, i⟩) => .inr (.inl (partKey A, i.val))
  | .inr (.inr ⟨A, i⟩) => .inr (.inr (partKey A, i.val))

lemma stepCount_eq (A : Part n) : stepCount n (partKey A) = Lifted.steps A := by
  rw [stepCount, Lifted.demandTags_length, Lifted.steps]

lemma enum_stageTags (n : ℕ) [NeZero n] :
    Enum (fun s : Lifted.Stage n => (partKey s.1, s.2.val)) (stageTags n) := by
  constructor
  · rintro ⟨A, i⟩ ⟨B, j⟩ h
    simp only [Prod.mk.injEq] at h
    have hAB : A = B := part_inj h.1
    subst hAB
    exact congrArg (Sigma.mk A) (Fin.ext h.2)
  · intro p
    simp only [stageTags, cross, List.mem_flatMap, List.mem_map, List.mem_dedup, List.mem_range]
    constructor
    · rintro ⟨a, ha, i, hi, rfl⟩
      obtain ⟨A, rfl⟩ := ((enum_parts n).mem a).mp ha
      rw [stepCount_eq] at hi
      exact ⟨⟨A, ⟨i, hi⟩⟩, rfl⟩
    · rintro ⟨⟨A, i⟩, rfl⟩
      exact ⟨partKey A, (enum_parts n).at_mem A, i.val, by rw [stepCount_eq]; exact i.isLt, rfl⟩

lemma stageTags_nodup (n : ℕ) : (stageTags n).Nodup := by
  unfold stageTags cross
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => (List.nodup_range).map (fun i j h => (Prod.mk.inj h).2), ?_⟩
  exact (List.nodup_dedup _).imp fun {a b} hab => by
    intro x hxa hxb
    simp only [List.mem_map] at hxa hxb
    obtain ⟨_, _, rfl⟩ := hxa
    obtain ⟨_, _, h⟩ := hxb
    exact hab (Prod.mk.inj h).1.symm

lemma wireList_nodup (n : ℕ) : (wireList n).Nodup := by
  unfold wireList plus
  refine List.nodup_append.mpr ⟨(List.nodup_dedup _).map Sum.inl_injective, ?_, ?_⟩
  · refine (List.nodup_append.mpr
      ⟨(stageTags_nodup n).map Sum.inl_injective,
       (stageTags_nodup n).map Sum.inr_injective, ?_⟩).map Sum.inr_injective
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    simp
  · intro x hx y hy
    simp only [List.mem_map, List.mem_append] at hx hy
    obtain ⟨_, _, rfl⟩ := hx
    obtain ⟨_, _, rfl⟩ := hy
    simp

lemma enum_wireList (n : ℕ) [NeZero n] : Enum (@wTag n _) (wireList n) := by
  constructor
  · rintro ((l1 | ⟨A1, i1⟩ | ⟨A1, i1⟩)) ((l2 | ⟨A2, i2⟩ | ⟨A2, i2⟩)) h <;>
      simp only [wTag, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · exact congrArg Sum.inl ((enum_labels n).inj h)
    · have h' := (enum_stageTags n).inj (a₁ := ⟨A1, i1⟩) (a₂ := ⟨A2, i2⟩) h
      exact congrArg (fun s => Sum.inr (Sum.inl s)) h'
    · have h' := (enum_stageTags n).inj (a₁ := ⟨A1, i1⟩) (a₂ := ⟨A2, i2⟩) h
      exact congrArg (fun s => Sum.inr (Sum.inr s)) h'
  · intro t
    simp only [wireList, plus, List.mem_append, List.mem_map, List.mem_dedup]
    constructor
    · rintro (⟨l, hl, rfl⟩ | ⟨q, (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩), rfl⟩)
      · obtain ⟨x, rfl⟩ := ((enum_labels n).mem l).mp hl
        exact ⟨.inl x, rfl⟩
      · obtain ⟨s, rfl⟩ := ((enum_stageTags n).mem p).mp hp
        exact ⟨.inr (.inl s), rfl⟩
      · obtain ⟨s, rfl⟩ := ((enum_stageTags n).mem p).mp hp
        exact ⟨.inr (.inr s), rfl⟩
    · rintro ⟨x | s | s, rfl⟩
      · exact .inl ⟨label x, (enum_labels n).at_mem x, rfl⟩
      · exact .inr ⟨.inl _, .inl ⟨_, (enum_stageTags n).at_mem s, rfl⟩, rfl⟩
      · exact .inr ⟨.inr _, .inr ⟨_, (enum_stageTags n).at_mem s, rfl⟩, rfl⟩

lemma mem_carryTags (A : Part n) (j : Fin (Lifted.steps A + 1)) (y : Lifted.Wire n) :
    wTag y ∈ carryTags n (partKey A) j.val ↔ y ∈ Lifted.carry A j := by
  cases j using Fin.cases with
  | zero =>
    simp only [carryTags, Fin.val_zero, ↓reduceIte, Lifted.carry, Fin.cases_zero, Lifted.observed,
      List.mem_map, mem_image]
    have h0 : 0 < (Lifted.demandTags n (partKey A)).length := by
      rw [Lifted.demandTags_length, ← Lifted.count]; omega
    have hget : (Lifted.demandTags n (partKey A)).getD 0 (0, 0, 0) = sink (Lifted.visit A 0) := by
      rw [Lifted.sink_visit A 0]
      simp [List.getD, List.getElem?_eq_getElem h0]
    rw [hget]
    constructor
    · rintro ⟨t, ht, hy⟩
      rcases y with l | s | s <;> simp only [wTag, Sum.inl.injEq, reduceCtorEq] at hy
      rw [hy] at ht
      exact ⟨l, (needs_side _ _).mp ht, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨label l, (needs_side _ _).mpr hl, rfl⟩
  | succ k =>
    simp only [carryTags, Fin.val_succ, Nat.add_eq_zero, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, Lifted.carry, Fin.cases_succ, List.mem_cons, List.not_mem_nil, or_false,
      mem_insert, mem_singleton]
    constructor
    · rintro (h | h)
      · exact .inl ((enum_wireList n).inj h)
      · exact .inr ((enum_wireList n).inj h)
    · rintro (rfl | rfl)
      · exact .inl rfl
      · exact .inr rfl

lemma mem_seeTags (x y : Lifted.Wire n) :
    wTag y ∈ seeTags n (wTag x) ↔ y ∈ Lifted.see x := by
  rcases x with (A | s) | ⟨A, j⟩ | ⟨A, j⟩
  · -- x = .inl (.inl A)
    have h1 : seeTags n (wTag (Lifted.old (src A))) = carryTags n (partKey A) (stepCount n (partKey A)) := rfl
    change wTag y ∈ seeTags n (wTag (Lifted.old (src A))) ↔ y ∈ Lifted.carry A (Fin.last _)
    rw [h1, stepCount_eq A]
    simpa [Fin.val_last] using mem_carryTags A (Fin.last _) y
  · -- x = .inl (.inr s)
    have hne : (signal s).1 ≠ 0 := by cases s <;> simp [signal, letter, partTag, mark]
    have h1 : seeTags n (wTag (Lifted.old (sig s))) = (needs n (signal s)).map Sum.inl := by
      change (if (signal s).1 = 0 then _ else (needs n (signal s)).map Sum.inl) = _
      rw [if_neg hne]
    change wTag y ∈ seeTags n (wTag (Lifted.old (sig s))) ↔ y ∈ (inputs s).image Lifted.old
    rw [h1, List.mem_map, mem_image]
    constructor
    · rintro ⟨t, ht, hy⟩
      rcases y with l | r | r <;> simp only [wTag, Sum.inl.injEq, reduceCtorEq] at hy
      rw [hy] at ht
      exact ⟨l, (needs_input s l).mp ht, rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨label l, (needs_input s l).mpr hl, rfl⟩
  · -- x = .inr (.inl ⟨A, j⟩)
    have h1 : seeTags n (wTag (Lifted.fresh A j)) =
        wTag (Lifted.bottleneck A j) ::
          (needs n ((Lifted.demandTags n (partKey A)).getD (j.val + 1) (0, 0, 0))).map Sum.inl := rfl
    change wTag y ∈ seeTags n (wTag (Lifted.fresh A j)) ↔
      y ∈ insert (Lifted.bottleneck A j) (Lifted.observed (Lifted.visit A j.succ))
    rw [h1, List.mem_cons, List.mem_map, mem_insert, Lifted.observed, mem_image]
    have hj : j.val + 1 < (Lifted.demandTags n (partKey A)).length := by
      rw [Lifted.demandTags_length, ← Lifted.count]; exact Nat.succ_lt_succ j.isLt
    have hget : (Lifted.demandTags n (partKey A)).getD (j.val + 1) (0, 0, 0) =
        sink (Lifted.visit A j.succ) := by
      rw [Lifted.sink_visit A j.succ]
      simp [List.getD, List.getElem?_eq_getElem hj]
    rw [hget]
    constructor
    · rintro (h | ⟨t, ht, hy⟩)
      · exact .inl ((enum_wireList n).inj h)
      · rcases y with l | r | r <;> simp only [wTag, Sum.inl.injEq, reduceCtorEq] at hy
        rw [hy] at ht
        exact .inr ⟨l, (needs_side _ _).mp ht, rfl⟩
    · rintro (rfl | ⟨l, hl, rfl⟩)
      · exact .inl rfl
      · exact .inr ⟨label l, (needs_side _ _).mpr hl, rfl⟩
  · -- x = .inr (.inr ⟨A, j⟩)
    have h1 : seeTags n (wTag (Lifted.bottleneck A j)) =
        wTag (Lifted.fresh A j) :: carryTags n (partKey A) j.val := rfl
    change wTag y ∈ seeTags n (wTag (Lifted.bottleneck A j)) ↔
      y ∈ insert (Lifted.fresh A j) (Lifted.carry A j.castSucc)
    rw [h1, List.mem_cons, mem_insert, show j.val = j.castSucc.val from rfl,
      mem_carryTags A j.castSucc y]
    constructor
    · rintro (h | h)
      · exact .inl ((enum_wireList n).inj h)
      · exact .inr h
    · rintro (rfl | h)
      · exact .inl rfl
      · exact .inr h

def wOf (v : RationalEntropyCode) : Label v.1.arity → ℕ :=
  fun l => CertGadget.width v (label l)

lemma wireWidth_wTag (v : RationalEntropyCode) [NeZero v.1.arity] (x : Lifted.Wire v.1.arity) :
    wireWidth v (wTag x) = Lifted.width (wOf v) x := by
  rcases x with l | ⟨A, j⟩ | ⟨A, j⟩ <;> rfl

lemma atoms_nodup (v : RationalEntropyCode) : (atoms v).Nodup := by
  unfold atoms cross
  rw [List.nodup_flatMap]
  refine ⟨fun t _ => (List.nodup_range).map (fun i j h => (Prod.mk.inj h).2), ?_⟩
  exact (wireList_nodup v.1.arity).imp fun {a b} hab => by
    intro x hxa hxb
    simp only [List.mem_map] at hxa hxb
    obtain ⟨_, _, rfl⟩ := hxa
    obtain ⟨_, _, h⟩ := hxb
    exact hab (Prod.mk.inj h).1.symm

lemma enum_atoms (v : RationalEntropyCode) [NeZero v.1.arity] :
    Enum (fun a : Fragment.Atom (Lifted.width (wOf v)) => (wTag a.1, a.2.val)) (atoms v) := by
  constructor
  · rintro ⟨x1, k1⟩ ⟨x2, k2⟩ h
    simp only [Prod.mk.injEq] at h
    have hx : x1 = x2 := (enum_wireList v.1.arity).inj h.1
    subst hx
    exact congrArg (Sigma.mk x1) (Fin.ext h.2)
  · intro p
    simp only [atoms, cross, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨t, ht, k, hk, rfl⟩
      obtain ⟨x, rfl⟩ := ((enum_wireList v.1.arity).mem t).mp ht
      rw [wireWidth_wTag] at hk
      exact ⟨⟨x, ⟨k, hk⟩⟩, rfl⟩
    · rintro ⟨⟨x, k⟩, rfl⟩
      exact ⟨wTag x, (enum_wireList v.1.arity).at_mem x, k.val,
        by rw [wireWidth_wTag]; exact k.isLt, rfl⟩

lemma isSourceTag_wTag (v : RationalEntropyCode) [NeZero v.1.arity] (x : Lifted.Wire v.1.arity) :
    isSourceTag (wTag x) = true ↔
      (∃ A : Part v.1.arity, x = Lifted.old (src A)) ∨
      (∃ (A : Part v.1.arity) (j : Fin (Lifted.steps A)), x = Lifted.fresh A j) := by
  rcases x with (A | s) | ⟨A, j⟩ | ⟨A, j⟩
  · simp only [wTag, isSourceTag, Sum.elim_inl, decide_eq_true_eq, Lifted.old, Lifted.fresh, src,
      Sum.inl.injEq, reduceCtorEq]
    exact ⟨fun _ => .inl ⟨A, rfl⟩, fun _ => rfl⟩
  · have hne : (signal s).1 ≠ 0 := by cases s <;> simp [signal, letter, partTag, mark]
    simp only [wTag, isSourceTag, Sum.elim_inl, decide_eq_true_eq, Lifted.old, Lifted.fresh, src,
      Sum.inl.injEq, reduceCtorEq, exists_false, or_self, iff_false]
    exact hne
  · simp [wTag, isSourceTag, Lifted.old, Lifted.fresh]
  · simp [wTag, isSourceTag, Lifted.old, Lifted.fresh]

lemma mem_sources_iff (v : RationalEntropyCode) [NeZero v.1.arity] (x : Fin (Lifted.nodes (wOf v))) :
    x ∈ Lifted.sources (wOf v) ↔
      isSourceTag (wTag (Fragment.owner (Lifted.width (wOf v)) x)) = true := by
  rw [isSourceTag_wTag]
  simp only [Lifted.sources, Lifted.originals, Lifted.auxiliary, mem_union, mem_biUnion, mem_univ,
    true_and, Lifted.S, Lifted.R, Lifted.block, Fragment.mem_one]

lemma wOf_real {v : RationalEntropyCode} (hv : promise v) (l : Label v.1.arity) :
    (wOf v l : ℝ) = (1 : ℕ) * weight (v.1.vector + modular v.1.arity) l := by
  have h := cost_real hv l
  rw [real_q] at h
  simpa [wOf] using h

lemma wOf_pos {v : RationalEntropyCode} (hv : promise v) (l : Label v.1.arity) :
    0 < wOf v l := by
  haveI : NeZero v.1.arity := ⟨by have := hv.1; omega⟩
  have h : (0 : ℝ) < wOf v l := by
    rw [wOf_real hv l, Nat.cast_one, one_mul]
    exact zero_lt_one.trans_le (shift_weights hv.2 l)
  exact_mod_cast h

set_option maxHeartbeats 800000 in
theorem embed_spec {v : RationalEntropyCode} (hv : promise v)
    (hT : TightPreservation v.1.arity)
    (hden : InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.Density v.1.arity) :
    let n := v.1.arity
    letI : NeZero n := ⟨by have := hv.1; omega⟩
    let p := embed v
    1 ≤ p.2 ∧
    (p.2 : ℝ) ≤ UpperCut.rate p.1 ∧
    (UpperCut.equal p ↔ AMEM v) ∧
    (1 : ℝ) / (5 * ((n : ℝ) - 1) * (2 * n - 1)) * coneDist v.1.vector ≤ UpperCut.rate p.1 - p.2 ∧
    UpperCut.rate p.1 - p.2 ≤ 3 * (Lifted.sources (wOf v)).card * coneDist v.1.vector := by
  let n := v.1.arity
  haveI : NeZero n := ⟨by have := hv.1; omega⟩
  have hlen : (atoms v).length = Lifted.nodes (wOf v) := by
    have h1 : (atoms v).toFinset =
        univ.image (fun a : Fragment.Atom (Lifted.width (wOf v)) => (wTag a.1, a.2.val)) := by
      ext p; simp [List.mem_toFinset, (enum_atoms v).mem]
    rw [← List.toFinset_card_of_nodup (atoms_nodup v), h1,
      card_image_of_injective _ (enum_atoms v).inj, card_univ]
  have hpos_sig : 0 < wOf v (sig (.v ⟨0, by have := hv.1; omega⟩)) := wOf_pos hv _
  have hsrc : sourceCount v = (Lifted.sources (wOf v)).card := by
    unfold sourceCount
    have h1 : ((atoms v).filter (fun p => isSourceTag p.1)).toFinset =
        (Lifted.sources (wOf v)).image
          (fun x => (wTag (Fragment.owner (Lifted.width (wOf v)) x),
            ((Fragment.idx (Lifted.width (wOf v))).symm x).2.val)) := by
      ext p
      simp only [List.mem_toFinset, List.mem_filter, (enum_atoms v).mem, mem_image,
        mem_sources_iff]
      constructor
      · rintro ⟨⟨a, rfl⟩, hs⟩
        refine ⟨Fragment.idx (Lifted.width (wOf v)) a, ?_, ?_⟩
        · simpa [Fragment.owner, Equiv.symm_apply_apply] using hs
        · simp only [Prod.mk.injEq, Fragment.owner, Equiv.symm_apply_apply, true_and]
          exact congrArg (fun z : Fragment.Atom (Lifted.width (wOf v)) => z.2.val)
            ((Fragment.idx (Lifted.width (wOf v))).symm_apply_apply a)
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨(Fragment.idx (Lifted.width (wOf v))).symm x, rfl⟩, hx⟩
    rw [← List.toFinset_card_of_nodup ((atoms_nodup v).filter _), h1,
      card_image_of_injective _ (fun x y hxy => by
        have := (enum_atoms v).inj hxy
        exact (Fragment.idx (Lifted.width (wOf v))).symm.injective this)]
  have hsrc_lt : sourceCount v < (atoms v).length := by
    rw [hsrc, hlen]
    have hnot : Fragment.idx (Lifted.width (wOf v))
        ⟨.inl (sig (.v ⟨0, by have := hv.1; omega⟩)), ⟨0, hpos_sig⟩⟩ ∉ Lifted.sources (wOf v) := by
      rw [mem_sources_iff, isSourceTag_wTag]
      simp [Fragment.owner, Equiv.symm_apply_apply, Lifted.old, Lifted.fresh, sig, src]
    have hss : Lifted.sources (wOf v) ⊂ univ := ssubset_univ_iff.mpr (fun h => hnot (h ▸ mem_univ _))
    simpa [Lifted.nodes] using card_lt_card hss
  have hnodes_pos : 0 < (atoms v).length := lt_of_le_of_lt (Nat.zero_le _) hsrc_lt
  have hcount : Render.count (embed v).1 = (atoms v).length := by
    change (atoms v).length - 1 + 1 = (atoms v).length
    exact Nat.sub_add_cancel hnodes_pos
  -- Build isomorphism between Render.inst (embed v).1 and Lifted.graph (wOf v)
  let eFin : Fin (Render.count (embed v).1) ≃ Fin (atoms v).length := finCongr hcount
  let fAtom : Fin (atoms v).length → Fragment.Atom (Lifted.width (wOf v)) := fun i =>
    ((enum_atoms v).mem _).mp (List.getElem_mem i.isLt) |>.choose
  have hfAtom : ∀ i, (wTag (fAtom i).1, (fAtom i).2.val) = (atoms v)[i.val] := fun i =>
    ((enum_atoms v).mem _).mp (List.getElem_mem i.isLt) |>.choose_spec
  have hfInj : Function.Injective fAtom := by
    intro i j hij
    have h := (hfAtom i).symm.trans ((congrArg (fun a => (wTag a.1, a.2.val)) hij).trans (hfAtom j))
    exact Fin.ext ((List.Nodup.getElem_inj_iff (atoms_nodup v)).mp h)
  let eAtom : Fin (atoms v).length ≃ Fragment.Atom (Lifted.width (wOf v)) :=
    Equiv.ofBijective fAtom ((Fintype.bijective_iff_injective_and_card fAtom).mpr
      ⟨hfInj, by rw [Fintype.card_fin, hlen]⟩)
  let eIso : Fin (Render.count (embed v).1) ≃ Fin (Lifted.nodes (wOf v)) :=
    (eFin.trans eAtom).trans (Fragment.idx (Lifted.width (wOf v)))
  have hiso : ∀ i j, (Render.inst (embed v).1).sideInfo i j ↔
      (Lifted.graph (wOf v)).sideInfo (eIso i) (eIso j) := by
    intro i j
    have howner : ∀ k, Fragment.owner (Lifted.width (wOf v)) (eIso k) = (fAtom (eFin k)).1 := fun k => by
      simp [eIso, Fragment.owner, Equiv.symm_apply_apply, eAtom]
    have htag : ∀ k, (atoms v)[(eFin k).val].1 = wTag (fAtom (eFin k)).1 := fun k => by
      rw [← hfAtom (eFin k)]
    change (i ≠ j ∧ (i.val, j.val) ∈ relation (atoms v) (atoms v)
      (fun x y => y.1 ∈ seeTags n x.1)) ↔
      Fragment.owner (Lifted.width (wOf v)) (eIso j) ∈
        (Lifted.rules n).see (Fragment.owner (Lifted.width (wOf v)) (eIso i))
    rw [howner i, howner j]
    have hidx (k : Fin (Render.count (embed v).1)) :
        (atoms v).idxOf ((atoms v)[(eFin k).val]) = k.val := by
      have hmem : (atoms v)[(eFin k).val] ∈ atoms v := List.getElem_mem (eFin k).isLt
      have hlt : (atoms v).idxOf ((atoms v)[(eFin k).val]) < (atoms v).length :=
        List.idxOf_lt_length_iff.mpr hmem
      have heq : (atoms v)[(atoms v).idxOf ((atoms v)[(eFin k).val])] = (atoms v)[(eFin k).val] :=
        List.getElem_idxOf hlt
      exact ((List.Nodup.getElem_inj_iff (atoms_nodup v)).mp heq).trans rfl
    have hrel : (i.val, j.val) ∈ relation (atoms v) (atoms v) (fun x y => y.1 ∈ seeTags n x.1) ↔
        wTag (fAtom (eFin j)).1 ∈ seeTags n (wTag (fAtom (eFin i)).1) := by
      have hidx_eq : ∀ (xs : List (WTag × ℕ)) (x : WTag × ℕ),
          @List.idxOf _ instBEqOfDecidableEq x xs = xs.idxOf x := fun xs x =>
        idxOf_eq_of_beq instBEqOfDecidableEq instBEqProd
          (fun a b => by
            change decide (a = b) = (a == b)
            rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]) xs x
      simp only [relation, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq,
        Prod.mk.injEq]
      constructor
      · rintro ⟨x, hx, y, ⟨hy, hxy⟩, hix, hjy⟩
        rw [hidx_eq (atoms v) x, ← hidx i] at hix
        rw [hidx_eq (atoms v) y, ← hidx j] at hjy
        have hx' : x = (atoms v)[(eFin i).val] := (List.idxOf_inj hx).mp hix
        have hy' : y = (atoms v)[(eFin j).val] := (List.idxOf_inj hy).mp hjy
        rwa [hx', hy', htag i, htag j] at hxy
      · intro hxy
        refine ⟨(atoms v)[(eFin i).val], List.getElem_mem (eFin i).isLt,
          (atoms v)[(eFin j).val], ⟨List.getElem_mem (eFin j).isLt, by rwa [htag i, htag j]⟩,
          ?_, ?_⟩
        · rw [hidx_eq (atoms v) _, hidx i]
        · rw [hidx_eq (atoms v) _, hidx j]
    rw [hrel, mem_seeTags]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨fun hij => ?_, h⟩
      subst hij
      exact (Lifted.rules n).loop _ h
  have hrate : UpperCut.rate (embed v).1 = indexCodingBroadcastRate (Lifted.graph (wOf v)) :=
    broadcastRate_of_iso eIso hiso
  have hov : ((embed v).2 : ℝ) = Lifted.overhead (wOf v) := by
    change (((atoms v).length - sourceCount v : ℕ) : ℝ) = (Lifted.nodes (wOf v) : ℝ) - (Lifted.sources (wOf v)).card
    rw [Nat.cast_sub hsrc_lt.le, hlen, hsrc]
  have hv_poly : IsPolymatroid v.1.arity v.1.vector := by
    have := hv.2; rwa [real_q] at this
  obtain ⟨hl, hu, hb, he⟩ := Lifted.bounds (wOf v) hv.1 Nat.one_pos hv_poly hT hden (wOf_real hv)
  have hK1 : 1 ≤ (embed v).2 := by
    change 1 ≤ (atoms v).length - sourceCount v
    omega
  refine ⟨hK1, ?_, ?_, ?_, ?_⟩
  · rw [hrate, hov]; exact hb
  · rw [UpperCut.equal, hrate, hov, he, AMEM_iff_numerator]
  · rw [hrate, hov]; simpa using hl
  · rw [hrate, hov]; exact hu

end Embed

open Lean in
run_cmd do
  for n in #[``Embed.broadcastRate_of_iso, ``Embed.wTag, ``Embed.enum_wireList,
      ``Embed.mem_seeTags, ``Embed.wOf, ``Embed.embed_spec] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
