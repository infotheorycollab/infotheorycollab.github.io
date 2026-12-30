import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.RawFamily

/-! An effective finite search over integer inequalities of bounded height.
When the search catches every nonmember, weak invalidity semidecides membership. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace RawRank
open Finset InfoTheory.Problems.LinearInformationInequalityDecidability

private abbrev Index := ℕ × ℕ

theorem computable_map {X Y Z : Type*} [Primcodable X] [Primcodable Y]
    [Primcodable Z] (fallback : Y) {L : X → List Y} {g : X → Y → Z}
    (hL : Computable L) (hg : Computable₂ g) :
    Computable fun x => (L x).map (g x) := by
  have hs : Computable₂ (fun x (p : ℕ × List Z) => p.2 ++ [g x ((L x).getD p.1 fallback)]) :=
    ((Primrec.list_append).to_comp.comp (Computable.snd.comp Computable.snd)
      (Primrec.list_cons.to_comp.comp (hg.comp Computable.fst
        ((Primrec.list_getD fallback).to_comp.comp (hL.comp Computable.fst)
          (Computable.fst.comp Computable.snd))) (Computable.const []))).to₂
  refine (Computable.nat_rec (Primrec.list_length.to_comp.comp hL)
    (Computable.const []) hs).of_eq fun x => ?_
  generalize (L x) = xs at *
  have hr (j : ℕ) (hj : j ≤ xs.length) :
      Nat.rec [] (fun i acc => acc ++ [g x (xs.getD i fallback)]) j =
        (xs.take j).map (g x) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j < xs.length := by omega
      change Nat.rec [] (fun i acc => acc ++ [g x (xs.getD i fallback)]) j ++
        [g x (xs.getD j fallback)] = _
      rw [ih (by omega)]
      simp only [List.take_succ_eq_append_getElem hj', List.map_append,
        List.map_cons, List.map_nil, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
        Option.getD_some]
  simpa using hr xs.length le_rfl

private def dualDigits (a k : ℕ) : List (List ℕ) :=
  digitRows (2 * k) (2 ^ (a + 1))

private theorem prim_dualDigits : Primrec₂ dualDigits :=
  (prim_digitRows.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
    (prim_pow2.comp (Primrec.succ.comp Primrec.fst))).to₂

private abbrev direction (a k : ℕ) (xs : List ℕ) : IneqCode :=
  IneqCode.table a fun m => (xs.getD m 0, k)

private theorem prim_direction :
    Primrec₂ (fun (p : Index) (xs : List ℕ) => direction p.1 p.2 xs) := by
  let A := Index × List ℕ
  have hs : Primrec (fun x : A => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hrow : Primrec₂ (fun (x : A) (m : ℕ) => (x.2.getD m 0, x.1.2)) :=
    (((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).pair
      (hs.comp Primrec.fst)).to₂
  exact (IneqCode.prim_table (α := A) (Primrec.fst.comp Primrec.fst) hrow).to₂

private theorem direction_atMask (a k : ℕ) (xs : List ℕ) (i : Fin (2 ^ (a + 1))) :
    (direction a k xs).vector (maskSubset (a + 1) i.1) =
      (xs.getD i.1 0 : ℝ) - k := by
  let e := Equiv.ofBijective _ (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective (a + 1))
  change ((direction a k xs).coefficients (e.symm (e i)) : ℝ) = _
  rw [e.symm_apply_apply]
  simp [direction, IneqCode.coefficients, IneqCode.atMask_table _ i.2, SignedCode.value]

private theorem direction_complete (a k : ℕ) (c : Finset (Fin (a+1)) → ℤ)
    (hc : ∀ S, |c S| ≤ (k : ℤ)) :
    ∃ xs ∈ dualDigits a k, (direction a k xs).vector = fun S => (c S : ℝ) := by
  let f (i : Fin (2 ^ (a+1))) := (c (maskSubset (a+1) i.val) + k).toNat
  let xs := List.ofFn f
  have hz (S : Finset (Fin (a+1))) : 0 ≤ c S + (k : ℤ) := by
    have h := (abs_le.mp (hc S)).1
    omega
  refine ⟨xs, ?_, ?_⟩
  · apply (digitRows_spec _ _ _).2
    refine ⟨by simp [xs], ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    have h := (abs_le.mp (hc (maskSubset (a+1) i.val))).2
    dsimp [f]
    omega
  · ext S
    obtain ⟨i, rfl⟩ :=
      (InfoTheory.Known.Certificates.LinearInformationInequalityDecidability.maskSubset_bijective (a+1)).2 S
    have hi : i.val < xs.length := by simpa [xs] using i.2
    rw [direction_atMask, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    simp only [xs, f, List.getElem_ofFn]
    have he := Int.toNat_of_nonneg (hz (maskSubset (a+1) i.val))
    rw [← Int.cast_natCast, he, Int.cast_add, Int.cast_natCast, add_sub_cancel_right]


private def negative (v c : IneqCode) : Bool := decide ((dotSigned c v).1 < (dotSigned c v).2)

private theorem prim_negative : Primrec₂ negative := by
  have h : Primrec (fun p : IneqCode × IneqCode => dotSigned p.2 p.1) :=
    prim_dotSigned.comp Primrec.snd Primrec.fst
  exact (Primrec.nat_lt.decide.comp (Primrec.fst.comp h) (Primrec.snd.comp h)).to₂

def tests (v : IneqCode) (k : ℕ) : List IneqCode :=
  ((dualDigits v.1 k).map (direction v.1 k)).filter (negative v)

theorem prim_tests : Primrec₂ tests := by
  have h : Primrec (fun p : IneqCode × ℕ => (p.1.1,p.2)) :=
    (Primrec.fst.comp Primrec.fst).pair Primrec.snd
  unfold tests
  simp only [← List.filterMap_eq_filter]
  refine Primrec.listFilterMap (Primrec.list_map (prim_dualDigits.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (prim_direction.comp (h.comp Primrec.fst) Primrec.snd).to₂) ?_
  exact (Primrec.ite (Primrec.eq.comp (prim_negative.comp
    (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const true))
    (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂

private theorem negative_iff (v : IneqCode) (k : ℕ) (xs : List ℕ) :
    negative v (direction v.1 k xs) = true ↔ pairing (direction v.1 k xs).vector v.vector < 0 := by
  let c := direction v.1 k xs
  have he : ((dotSigned c v).value : ℝ) = pairing c.vector v.vector := by
    rw [IneqCode.pairing_vector, evaluate_dotSigned c v rfl]
    congr 1
    funext S
    have h : S.map (finCongr (rfl : c.arity = v.arity)).toEmbedding = S := by
      change S.map (Function.Embedding.refl _) = S
      simp
    rw [h]
  change negative v c = true ↔ pairing c.vector v.vector < 0
  rw [← he]
  simp [negative,SignedCode.value]

def Passes (k : ℕ → ℕ) (v : IneqCode) : Prop := ∀ c ∈ tests v (k v.arity), ¬ IIP c

theorem passes_re (hw : CoREPred IIP) {k : ℕ → ℕ} (hk : Computable k) : REPred (Passes k) :=
  re_preimage (re_forall_mem_list hw)
    (prim_tests.to_comp.comp Computable.id (hk.comp IneqCode.prim_arity.to_comp))

theorem passes_of_member (k : ℕ → ℕ) (v : IneqCode) (hv : InAlmostEntropicCone v.arity v.vector) :
    Passes k v := by
  intro c hc hw
  obtain ⟨hx,hn⟩ := List.mem_filter.mp hc
  obtain ⟨xs,_,rfl⟩ := List.mem_map.mp hx
  exact ((negative_iff _ _ _).mp hn).not_ge ((weak_iff_dual _).mp hw _ hv)

theorem fails_of_separator (k : ℕ → ℕ) (v : IneqCode) (C : Finset (Fin v.arity) → ℤ)
    (hc : ∀ S, |C S| ≤ (k v.arity : ℤ))
    (hv : (fun S => (C S : ℝ)) ∈ dual v.arity)
    (hn : pairing (fun S => (C S : ℝ)) v.vector < 0) : ¬ Passes k v := by
  obtain ⟨xs,hxs,he⟩ := direction_complete _ _ C hc
  intro hp
  apply hp (direction v.1 (k v.arity) xs)
  · exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨xs,hxs,rfl⟩,
      (negative_iff _ _ _).mpr (by rwa [he])⟩
  · exact (weak_iff_dual _).mpr (by rwa [he])

end RawRank

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.computable_map,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.prim_tests,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.passes_re,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.passes_of_member,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.RawRank.fails_of_separator] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
