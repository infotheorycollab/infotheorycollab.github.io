import InfoTheory.PaperProofs.VamosDepth2InformationRatioSupport.VamosSymmetries

/-! Conditional copying commutes with bijective recodings of the spine and the page. -/

open InfoTheory
open InfoTheory.Bridge
open scoped BigOperators

namespace InfoTheory.PaperProofs.VamosDepth2InformationRatio

noncomputable section

private theorem probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ x, P.pmf x = Q.pmf x) : P = Q := by
  cases P
  cases Q
  congr
  exact funext h

/-- The law of a bijective recoding. -/
theorem map_equiv_pmf {α β : Type*} [Fintype α] [Fintype β] (P : ProbDist α) (e : α ≃ β) (y : β) :
    (P.map e).pmf y = P.pmf (e.symm y) := by
  classical
  have h : (P.map e).pmf y = ∑ x, if e x = y then P.pmf x else 0 := by
    unfold ProbDist.map
    exact Finset.sum_congr rfl fun x _ => by congr
  rw [h, Finset.sum_eq_single (e.symm y)]
  · simp
  · intro x _ hx
    exact ite_eq_right fun h => hx (by rw [← h, e.symm_apply_apply])
  · simp

variable {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']

private theorem map_prod_pmf (P : ProbDist (α × β)) (f : α ≃ α') (g : β ≃ β') (a : α') (b : β') :
    (P.map (Equiv.prodCongr f g)).pmf (a, b) = P.pmf (f.symm a, g.symm b) :=
  map_equiv_pmf P (Equiv.prodCongr f g) (a, b)

private theorem map_prod_fst (P : ProbDist (α × β)) (f : α ≃ α') (g : β ≃ β') (a : α') :
    (P.map (Equiv.prodCongr f g)).fst.pmf a = P.fst.pmf (f.symm a) := by
  change (∑ b, (P.map (Equiv.prodCongr f g)).pmf (a, b)) = ∑ b, P.pmf (f.symm a, b)
  simp_rw [map_prod_pmf]
  exact Equiv.sum_comp g.symm fun b => P.pmf (f.symm a, b)

private theorem map_prod_snd (P : ProbDist (α × β)) (f : α ≃ α') (g : β ≃ β') (b : β') :
    (P.map (Equiv.prodCongr f g)).snd.pmf b = P.snd.pmf (g.symm b) := by
  change (∑ a, (P.map (Equiv.prodCongr f g)).pmf (a, b)) = ∑ a, P.pmf (a, g.symm b)
  simp_rw [map_prod_pmf]
  exact Equiv.sum_comp f.symm fun a => P.pmf (a, g.symm b)

private theorem conditionalPage_map (P : ProbDist (α × β)) (f : α ≃ α') (g : β ≃ β')
    (a : α') (b : β') :
    (conditionalPage (P.map (Equiv.prodCongr f g)) a).pmf b =
      (conditionalPage P (f.symm a)).pmf (g.symm b) := by
  unfold conditionalPage
  by_cases h : P.fst.pmf (f.symm a) = 0
  · have h' : (P.map (Equiv.prodCongr f g)).fst.pmf a = 0 := by rw [map_prod_fst, h]
    rw [dite_eq_left h, dite_eq_left h']
    exact map_prod_snd P f g b
  · have h' : (P.map (Equiv.prodCongr f g)).fst.pmf a ≠ 0 := by rw [map_prod_fst]; exact h
    rw [dite_eq_right h, dite_eq_right h']
    change (P.map (Equiv.prodCongr f g)).pmf (a, b) / (P.map (Equiv.prodCongr f g)).fst.pmf a = _
    rw [map_prod_pmf, map_prod_fst]

/-- Recoding the spine and the page before copying is the same as recoding the
spine and every page after copying. -/
theorem multiPageCopy_map_equiv (P : ProbDist (α × β)) (f : α ≃ α') (g : β ≃ β') (n : ℕ) :
    multiPageCopy (P.map (Equiv.prodCongr f g)) n =
      (multiPageCopy P n).map (Equiv.prodCongr f (Equiv.piCongrRight fun _ : Fin n => g)) := by
  apply probDist_ext
  rintro ⟨a, y⟩
  rw [multiPageCopy_pmf, map_equiv_pmf, map_prod_fst]
  simp_rw [conditionalPage_map]
  exact (multiPageCopy_pmf P (f.symm a) fun i => g.symm (y i)).symm

/-- If a map of the parent tuple acts on the spine and the page by bijections, it can
be pulled through one copying stage. -/
theorem flatCopyDistPerm_map (l : CopyLayout) {N N' : ℕ} {A A' : Type*} [Fintype A] [Fintype A']
    (ps : Fin l.copies → Equiv.Perm (Fin l.page.length)) (P : ProbDist (Fin N → A))
    (T : (Fin N → A) → (Fin N' → A'))
    (f : (Fin l.spine.length → Fin N → Option A) ≃ (Fin l.spine.length → Fin N' → Option A'))
    (g : (Fin l.page.length → Fin N → Option A) ≃ (Fin l.page.length → Fin N' → Option A'))
    (h : ∀ x, splitTuple l (T x) = (f (splitTuple l x).1, g (splitTuple l x).2)) :
    flatCopyDistPerm l ps (P.map T) =
      (multiPageCopy (splitDist l P) l.copies).map fun z =>
        flattenCopy l (f z.1, fun j r => g (z.2 j) (ps j r)) := by
  have hs : splitDist l (P.map T) = (splitDist l P).map (Equiv.prodCongr f g) := by
    unfold splitDist
    rw [map_comp_eq, map_comp_eq]
    congr 1
    exact funext h
  unfold flatCopyDistPerm
  rw [hs, multiPageCopy_map_equiv, map_comp_eq]
  rfl

/-- Recoding each parent atom by a fixed bijection leaves all entropies of the copy unchanged. -/
theorem maskEnt_flatCopyDist_recode (l : CopyLayout) {N : ℕ} {A A' : Type*} [Fintype A] [Fintype A']
    (e : A ≃ A') (P : ProbDist (Fin N → A)) (m : ℕ) :
    maskEnt (flatCopyDist l (P.map fun x i => e (x i))) m = maskEnt (flatCopyDist l P) m := by
  let φ : (Fin N → Option A) ≃ (Fin N → Option A') := Equiv.piCongrRight fun _ => Equiv.optionCongr e
  have hφ (mask : ℕ) (x : Fin N → A) : subTuple mask (fun i => e (x i)) = φ (subTuple mask x) := by
    funext i
    change (if mask.testBit i.val then some (e (x i)) else none) =
      Option.map e (if mask.testBit i.val then some (x i) else none)
    split <;> rfl
  have hmap : flatCopyDist l (P.map fun x i => e (x i)) =
      (multiPageCopy (splitDist l P) l.copies).map fun z =>
        flattenCopy l (fun i => φ (z.1 i), fun j r => φ (z.2 j r)) :=
    flatCopyDistPerm_map l (fun _ => 1) P (fun x i => e (x i))
      (Equiv.piCongrRight fun _ => φ) (Equiv.piCongrRight fun _ => φ) (fun x => by
        apply Prod.ext
        · funext i; exact hφ _ x
        · funext r; exact hφ _ x)
  have hflat (z : (Fin l.spine.length → Fin N → Option A) ×
      (Fin l.copies → Fin l.page.length → Fin N → Option A)) (idx : Fin l.width) :
      flattenCopy l (fun i => φ (z.1 i), fun j r => φ (z.2 j r)) idx = φ (flattenCopy l z idx) := by
    unfold flattenCopy
    split <;> rfl
  rw [hmap, maskEnt_eq_subTuple, maskEnt_eq_subTuple]
  unfold flatCopyDist flatCopyDistPerm
  rw [map_comp_eq, map_comp_eq]
  apply shannonEntropy_map_eq_of_fiber
  intro x y
  simp only [funext_iff (α := Fin l.width)]
  apply forall_congr'
  intro idx
  change (if m.testBit idx.val then some (flattenCopy l (fun i => φ (x.1 i), fun j r => φ (x.2 j r)) idx)
      else none) = (if m.testBit idx.val then
        some (flattenCopy l (fun i => φ (y.1 i), fun j r => φ (y.2 j r)) idx) else none) ↔
    (if m.testBit idx.val then some (flattenCopy l x idx) else none) =
      (if m.testBit idx.val then some (flattenCopy l y idx) else none)
  rw [hflat, hflat]
  split
  · simp only [Option.some.injEq, φ.injective.eq_iff]
  · simp

/-- Global equivariance of an unpermuted copying stage. -/
theorem maskEnt_flatCopyDist_equiv (l : CopyLayout) {N : ℕ} {A : Type*} [Fintype A]
    {p s t : List ℕ} (hp : isPermList N p = true)
    (hs : isPermList l.spine.length s = true) (ht : isPermList l.page.length t = true)
    (hsp : ∀ i : Fin l.spine.length,
      l.spine[(listToPerm s hs i).val]'(listToPerm s hs i).isLt = permute p l.spine[i.val])
    (hpg : ∀ r : Fin l.page.length,
      l.page[(listToPerm t ht r).val]'(listToPerm t ht r).isLt = permute p l.page[r.val])
    (P : ProbDist (Fin N → A)) (m₁ m₂ : ℕ)
    (hsp_m : l.spineMask m₂ = permute s (l.spineMask m₁))
    (hpg_m : ∀ j : Fin l.copies,
      (l.pageMasks m₂)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]) =
      permute t ((l.pageMasks m₁)[j.val]'(by simp [CopyLayout.pageMasks, j.isLt]))) :
    maskEnt (flatCopyDist l (relabelDist (listToPerm p hp) P)) m₁ = maskEnt (flatCopyDist l P) m₂ := by
  have h := flatCopyDistPerm_global_equiv l hp hs ht hsp hpg (fun _ => 1) P m₁ m₂ hsp_m hpg_m
  have h1 : (fun _ : Fin l.copies => ((listToPerm t ht).symm.trans
      (1 : Equiv.Perm (Fin l.page.length))).trans (listToPerm t ht)) = fun _ => 1 := by
    funext _
    ext r
    simp
  rw [h1] at h
  exact h

end

end InfoTheory.PaperProofs.VamosDepth2InformationRatio
