import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.CodedContraction
import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.HausdorffGrid

/-! Exact interior-valued rational approximants for Theorem 3(b)(5). -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability

/-- Uniform rational finite sets in the slice itself, with strict Hausdorff error.
The arity is a+1 and the requested error is (p+1)/(q+1). -/
def UniformInnerHausdorff : Prop :=
  ∃ output : ℕ × ℕ × ℕ → List RationalEntropyCode, Computable output ∧ ∀ a p q,
    let F := codePoint a '' {v | v ∈ output (a, p, q)}
    (∀ v ∈ output (a, p, q), v.1.arity = a + 1) ∧ F.Nonempty ∧ F ⊆ slice (a + 1) ∧
      Metric.hausdorffDist (slice (a + 1)) F < ((p+1 : ℕ) : ℝ) / ((q+1 : ℕ) : ℝ)

private def pull (a q : ℕ) (xs : List RationalEntropyCode) : List RationalEntropyCode :=
  xs.map (contractCode a (q+1+1))

private theorem prim_pull :
    Primrec (fun x : (ℕ × ℕ) × List RationalEntropyCode => pull x.1.1 x.1.2 x.2) := by
  have h : Primrec (fun x : (ℕ × ℕ) × List RationalEntropyCode => (x.1.1, x.1.2+1+1)) :=
    (Primrec.fst.comp Primrec.fst).pair
      (Primrec.succ.comp (Primrec.succ.comp (Primrec.snd.comp Primrec.fst)))
  exact Primrec.list_map Primrec.snd (prim_contractCode.comp (h.comp Primrec.fst) Primrec.snd).to₂

theorem innerHausdorff_of_ambient (h : UniformHausdorffApproximation) :
    UniformInnerHausdorff := by
  obtain ⟨output, ho, hs⟩ := h
  let index (a q : ℕ) := gridDenominator (a+1) (q+1)
  let out (x : ℕ × ℕ × ℕ) := pull x.1 x.2.2 (output (x.1, index x.1 x.2.2))
  have hq : Computable (fun x : ℕ × ℕ × ℕ => x.2.2) := Computable.snd.comp Computable.snd
  have hi : Computable (fun x : ℕ × ℕ × ℕ => index x.1 x.2.2) :=
    prim_gridDenominator.to_comp.comp (Computable.succ.comp Computable.fst)
      (Computable.succ.comp hq)
  have hout : Computable out :=
    prim_pull.to_comp.comp ((Computable.fst.pair hq).pair (ho.comp (Computable.fst.pair hi)))
  refine ⟨out, hout, fun a p q => ?_⟩
  let D := index a q
  let xs := output (a,D)
  let F := codePoint a '' {v | v ∈ xs}
  let G := codePoint a '' {v | v ∈ out (a,p,q)}
  have hK := isCompact_slice (a+1)
  have hn := slice_nonempty (Nat.succ_pos a)
  have hD : 0 < D := denom_pos (a, []) (q+1)
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨_, hF, hdist⟩ := hs a D
  have hc : IsCompact F := (xs.finite_toSet.image (codePoint a)).isCompact
  have he : Metric.hausdorffDist (slice (a+1)) F < 1 / (D : ℝ) :=
    hdist.trans_lt (one_div_lt_one_div_of_lt hD' (by simp))
  have hf := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    hn hF hK.isBounded hc.isBounded
  have hG : G ⊆ slice (a+1) := by
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    have hmem : codePoint a w ∈ F := ⟨w, hw, rfl⟩
    obtain ⟨y, hy, hyd⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hmem he hf
    rw [contractCode_spec]
    rw [dist_comm] at hyd
    exact (contractPoint_spec (Nat.succ_pos a) (q+1) (x := codePoint a w) hy hyd.le).1
  have hnear (x : Vector (a+1)) (hx : x ∈ slice (a+1)) :
      ∃ y ∈ G, dist x y ≤ 1 / ((q+1+1 : ℕ) : ℝ) := by
    obtain ⟨_, ⟨v, hv, rfl⟩, hxy⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx he hf
    refine ⟨_, ⟨contractCode a (q+1+1) v, List.mem_map.mpr ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
    rw [contractCode_spec, dist_comm]
    rw [dist_comm] at hxy
    exact (contractPoint_spec (Nat.succ_pos a) (q+1) (x := codePoint a v) hx hxy.le).2.le
  refine ⟨?_, ?_, hG, ?_⟩
  · intro v hv
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hv
    rfl
  · obtain ⟨x, hx⟩ := hn
    obtain ⟨y, hy, _⟩ := hnear x hx
    exact ⟨y, hy⟩
  · have hh := Metric.hausdorffDist_le_of_mem_dist (r := 1 / ((q+1+1 : ℕ) : ℝ)) (by positivity) hnear
      fun y hy => ⟨y, hG hy, by rw [dist_self]; positivity⟩
    refine hh.trans_lt (lt_of_lt_of_le ?_ (div_le_div_of_nonneg_right
      (show (1 : ℝ) ≤ (p+1 : ℕ) by simp) (by positivity)))
    exact one_div_lt_one_div_of_lt (by positivity) (by simp)

theorem ambient_of_innerHausdorff (h : UniformInnerHausdorff) :
    UniformHausdorffApproximation := by
  obtain ⟨out, ho, hs⟩ := h
  refine ⟨fun p => out (p.1, 0, p.2), ho.comp (Computable.fst.pair
    ((Computable.const 0).pair Computable.snd)), fun a k => ?_⟩
  obtain ⟨hv, hn, _, hd⟩ := hs a 0 k
  exact ⟨hv, hn, by simpa using hd.le⟩

theorem strict_iff_innerHausdorff (hw : CoREPred IIP) :
    REPred SIIP ↔ UniformInnerHausdorff :=
  (strict_hierarchy_six_way hw).2.2.2.1.trans
    ⟨innerHausdorff_of_ambient, ambient_of_innerHausdorff⟩

end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.innerHausdorff_of_ambient,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.ambient_of_innerHausdorff,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.strict_iff_innerHausdorff] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
