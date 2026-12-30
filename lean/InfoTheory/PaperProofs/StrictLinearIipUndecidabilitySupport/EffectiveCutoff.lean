import InfoTheory.PaperProofs.StrictLinearIipUndecidabilitySupport.NetDistance

/-! Effective cutoff search for a dense increasing family of finite levels. -/

namespace InfoTheory.PaperProofs.StrictLinearIipUndecidability
namespace Cutoff

abbrev Levels := (a : ℕ) → ℕ → Set (Vector (a+1))
abbrev Query := ℕ × ℕ × ℕ

noncomputable def radius (k : ℕ) : ℝ := 1 / ((k+1 : ℕ) : ℝ)
def finer (k : ℕ) := 2*k+1

theorem prim_finer : Primrec finer :=
  Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)

theorem radius_pos (k : ℕ) : 0 < radius k := by unfold radius; positivity

theorem radius_finer (k : ℕ) : radius (finer k) = radius k / 2 := by
  unfold radius finer
  push_cast
  field_simp
  ring

/-- The level N is a class with a size bound, independent of requested accuracy.
Both approximation directions are required to rule out spurious rational points. -/
structure Presentation (L : Levels) where
  subset : ∀ a N, L a N ⊆ slice (a+1)
  finite : ∀ a N, (L a N).Finite
  mono : ∀ a, Monotone (L a)
  samples : Query → List Point
  effective : Computable samples
  arity : ∀ a N k, ∀ v ∈ samples (a,N,k), v.1.arity = a+1
  forward : ∀ a N k, ∀ x ∈ L a N, ∃ v ∈ samples (a,N,k), dist x (codePoint a v) ≤ radius k
  backward : ∀ a N k, ∀ v ∈ samples (a,N,k), ∃ x ∈ L a N, dist (codePoint a v) x ≤ radius k

def DenseLevels (L : Levels) : Prop :=
  ∀ a, ∀ x ∈ slice (a+1), ∀ ε : ℝ, 0 < ε → ∃ N, ∃ y ∈ L a N, dist x y < ε

def HasCutoff (L : Levels) : Prop :=
  ∃ bound : ℕ × ℕ → ℕ, Computable bound ∧ ∀ a k, ∀ x ∈ slice (a+1),
    ∃ y ∈ L a (bound (a,k)), dist x y < radius k

variable {L : Levels}

theorem inner_of_cutoff (P : Presentation L) (h : HasCutoff L) : UniformInnerHausdorff := by
  obtain ⟨bound, hb, hh⟩ := h
  apply innerHausdorff_of_ambient
  refine ⟨fun p => P.samples (p.1, bound (p.1, finer p.2), finer p.2), ?_, fun a k => ?_⟩
  · have hf : Computable (fun p : ℕ × ℕ => finer p.2) := prim_finer.to_comp.comp Computable.snd
    exact P.effective.comp (Computable.fst.pair ((hb.comp (Computable.fst.pair hf)).pair hf))
  let N := bound (a, finer k)
  let F := codePoint a '' {v | v ∈ P.samples (a,N,finer k)}
  have hn (x : Vector (a+1)) (hx : x ∈ slice (a+1)) :
      ∃ y ∈ F, dist x y ≤ radius k := by
    obtain ⟨z, hz, hd⟩ := hh a (finer k) x hx
    obtain ⟨v,hv,he⟩ := P.forward a N (finer k) z hz
    refine ⟨codePoint a v, ⟨v,hv,rfl⟩, (dist_triangle _ z _).trans ?_⟩
    rw [radius_finer] at hd he
    linarith
  have hr (y : Vector (a+1)) (hy : y ∈ F) :
      ∃ x ∈ slice (a+1), dist y x ≤ radius k := by
    obtain ⟨v,hv,rfl⟩ := hy
    obtain ⟨x,hx,he⟩ := P.backward a N (finer k) v hv
    rw [radius_finer] at he
    exact ⟨x, P.subset _ _ hx, by linarith [radius_pos k]⟩
  obtain ⟨x,hx⟩ := slice_nonempty (Nat.succ_pos a)
  obtain ⟨y,hy,_⟩ := hn x hx
  exact ⟨P.arity _ _ _, ⟨y,hy⟩, Metric.hausdorffDist_le_of_mem_dist (radius_pos k).le hn hr⟩

private theorem common_level (P : Presentation L) (hd : DenseLevels L) (a k : ℕ)
    (xs : List Point) (hx : ∀ v ∈ xs, codePoint a v ∈ slice (a+1)) :
    ∃ N, ∀ v ∈ xs, ∃ z ∈ L a N, dist (codePoint a v) z < radius k := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨N,hn⟩ := ih (fun v hv => hx v (by simp [hv]))
    obtain ⟨M,z,hz,he⟩ := hd a _ (hx x (by simp)) _ (radius_pos k)
    refine ⟨max M N, fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨z, P.mono a (le_max_left _ _) hz, he⟩
    · obtain ⟨y,hy,hr⟩ := hn _ hv
      exact ⟨y, P.mono a (le_max_right _ _) hy, hr⟩

private def test (P : Presentation L) (out : Query → List Point) (p : ℕ × ℕ) (N : ℕ) : Bool :=
  let a := p.1
  let k := finer p.2
  covers a (finer k) (out (a,0,k)) (P.samples (a,N,finer (finer k)))

private theorem computable_test (P : Presentation L) {out : Query → List Point}
    (ho : Computable out) : Computable₂ (test P out) := by
  let B := (ℕ × ℕ) × ℕ
  have ha : Computable (fun x : B => x.1.1) := Computable.fst.comp Computable.fst
  have hk : Computable (fun x : B => finer x.1.2) :=
    prim_finer.to_comp.comp (Computable.snd.comp Computable.fst)
  have hl := prim_finer.to_comp.comp hk
  have hx := ho.comp (ha.pair ((Computable.const 0).pair hk))
  have hy := P.effective.comp (ha.pair (Computable.snd.pair (prim_finer.to_comp.comp hl)))
  let A := ℕ × ℕ × List Point × List Point
  have hp : Primrec (fun x : A => covers x.1 x.2.1 x.2.2.1 x.2.2.2) :=
    prim_covers Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact (hp.to_comp.comp (ha.pair (hl.pair (hx.pair hy)))).to₂

theorem cutoff_of_inner (P : Presentation L) (hd : DenseLevels L) (h : UniformInnerHausdorff) :
    HasCutoff L := by
  obtain ⟨out, ho, hs⟩ := h
  have hex (p : ℕ × ℕ) : ∃ N, test P out p N = true := by
    let k := finer p.2
    let xs := out (p.1, 0, k)
    have hi := (hs p.1 0 k).2.2.1
    obtain ⟨N,hN⟩ := common_level P hd p.1 (finer (finer k)) xs
      (fun v hv => hi ⟨v,hv,rfl⟩)
    refine ⟨N, (covers_iff _ _ _ _).mpr ?_⟩
    intro v hv
    obtain ⟨z,hz,hzv⟩ := hN v hv
    obtain ⟨y,hy,hyz⟩ := P.forward p.1 N (finer (finer k)) z hz
    refine ⟨y,hy,(dist_triangle _ z _).trans_lt ?_⟩
    change _ < radius (finer k)
    rw [radius_finer] at hzv hyz
    linarith only [hzv,hyz]
  have hb : Computable (fun p => Nat.find (hex p)) := by
    apply Computable.find _ hex
    exact (Primrec.beq.to_comp.comp (computable_test P ho) (Computable.const true)).computablePred
  refine ⟨_,hb,fun a k x hx => ?_⟩
  let N := Nat.find (hex (a,k))
  let xs := out (a,0,finer k)
  let F := codePoint a '' {v | v ∈ xs}
  obtain ⟨_,hF,_,he⟩ := hs a 0 (finer k)
  have he' : Metric.hausdorffDist (slice (a+1)) F < radius (finer k) := by
    simpa [radius, F, xs] using he
  have hf := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    (slice_nonempty (Nat.succ_pos a)) hF (isCompact_slice _).isBounded
    (xs.finite_toSet.image (codePoint a)).isCompact.isBounded
  obtain ⟨_,⟨v,hv,rfl⟩,hvx⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hx he' hf
  have ht : covers a (finer (finer k)) xs (P.samples (a,N,finer (finer (finer k)))) = true :=
    Nat.find_spec (hex (a,k))
  obtain ⟨w,hw,hvw⟩ := (covers_iff _ _ _ _).mp ht v hv
  obtain ⟨y,hy,hwy⟩ := P.backward a N (finer (finer (finer k))) w hw
  refine ⟨y,hy,?_⟩
  change _ < radius (finer (finer k)) at hvw
  simp only [radius_finer] at hvx hvw hwy
  linarith only [hvx,hvw,hwy, radius_pos k, dist_triangle x (codePoint a v) y,
    dist_triangle (codePoint a v) (codePoint a w) y]

theorem cutoff_iff_inner (P : Presentation L) (hd : DenseLevels L) :
    HasCutoff L ↔ UniformInnerHausdorff :=
  ⟨inner_of_cutoff P, cutoff_of_inner P hd⟩

end Cutoff
end InfoTheory.PaperProofs.StrictLinearIipUndecidability

run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for theoremName in [
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.inner_of_cutoff,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.cutoff_of_inner,
      ``InfoTheory.PaperProofs.StrictLinearIipUndecidability.Cutoff.cutoff_iff_inner] do
    for axiomName in ← Lean.collectAxioms theoremName do
      unless allowed.contains axiomName do
        throwError "Non-standard axiom {axiomName} in {theoremName}"
