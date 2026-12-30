import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.PhaseInformation

/-! Projecting outputs and identifying the reveal-mask and Option
representations of the memoryless binary erasure channel. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known.Operational Finset
noncomputable section

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

lemma projected_joint (W : DMC A B) (V : DMC A C) (f : B → C)
    (hf : ∀ a, (dmcRow W a).map f = dmcRow V a) (P : ProbDist A) :
    (W.joint P).map (Prod.map id f) = V.joint P := by
  classical
  apply probDist_eq_of_pmf
  rintro ⟨a,c⟩
  have h : (∑ b, if f b = c then W.trans a b else 0) = V.trans a c := by
    have h := congrArg (fun Q => Q.pmf c) (hf a)
    simpa [ProbDist.map, dmcRow] using h
  simp only [ProbDist.map, Fintype.sum_prod_type, DMC.joint, Prod.map_apply,
    id_eq, Prod.mk.injEq]
  rw [sum_eq_single a]
  · simpa [mul_sum] using congrArg (P.pmf a * ·) h
  · intro a' _ ha
    simp [ha]
  · simp

lemma projected_info (W : DMC A B) (V : DMC A C) (f : B → C)
    (hf : ∀ a, (dmcRow W a).map f = dmcRow V a) (P : ProbDist A) :
    V.mutualInfo P ≤ W.mutualInfo P := by
  unfold DMC.mutualInfo
  rw [← projected_joint W V f hf]
  exact mutualInfo_map_right_le _ _

lemma projected_info_eq (W : DMC A B) (V : DMC A C) (f : B → C)
    (hf : ∀ a, (dmcRow W a).map f = dmcRow V a) (hi : Function.Injective f)
    (P : ProbDist A) : V.mutualInfo P = W.mutualInfo P := by
  have hs : (V.joint P).snd = (W.joint P).snd.map f := by
    rw [← projected_joint W V f hf, ← map_snd_eq_snd, ← map_snd_eq_snd (W.joint P),
      map_comp_eq, map_comp_eq]
    rfl
  have he (x : A) : shannonEntropy (dmcRow V x) = shannonEntropy (dmcRow W x) := by
    rw [← hf x, shannonEntropy_map_of_injective f hi]
  rw [channel_info_difference, channel_info_difference, hs, shannonEntropy_map_of_injective f hi]
  simp only [he]

/-- Independent but coordinate-dependent relabelling, including collisions. -/
lemma iid_coordinate_map (P : ProbDist A) (n : ℕ) (g : Fin n → A → B) :
    (iidDist P n).map (fun z i => g i (z i)) =
      piProdDist (fun i => P.map (g i)) := by
  classical
  apply probDist_eq_of_pmf
  intro u
  unfold ProbDist.map iidDist piProdDist
  dsimp only
  trans ∑ z : Fin n → A, ∏ i, if g i (z i) = u i then P.pmf (z i) else 0
  · refine sum_congr rfl fun z _ => ?_
    by_cases h : (fun i => g i (z i)) = u
    · subst u; simp
    · simp only [h, ↓reduceIte]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp h
      exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm
  · refine (Fintype.prod_sum (fun i b => if g i b = u i then P.pmf b else 0)).symm.trans ?_
    exact prod_congr rfl fun i _ => sum_congr rfl fun b _ => by
      by_cases h : g i b = u i <;> simp [h]

lemma maskOf_mem (n : ℕ) (m : Words n) (i : Fin n) :
    i.val ∈ maskOf n m ↔ m i = true := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hsub (r : ℕ) (v : Words r) (k : ℕ) (hk : r ≤ k) : k ∉ maskOf r v := by
        induction r with
        | zero => simp [maskOf]
        | succ r hr =>
          cases hh : v (Fin.last r) <;> simp [maskOf, hh, hr _ (by omega), show k ≠ r by omega]
      cases hm : m (Fin.last n) <;> simp [maskOf, hm, hsub n _ n le_rfl]
    · have h := ih (fun j => m j.castSucc) j
      cases hm : m (Fin.last n) <;> simp [maskOf, hm, j.isLt.ne, h]

def maskedWord (n : ℕ) (y : Fin n → Option Bool) : Words n × Words n :=
  (fun i => (y i).isSome, fun i => (y i).getD false)

theorem bec_power_info (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (n : ℕ) (P : ProbDist (Words n)) :
    (bec t ht hu n).mutualInfo P =
      ((InfoTheory.bec (1-t) (by linarith) (by linarith)).power n).mutualInfo P := by
  let W := InfoTheory.bec (1-t) (by linarith) (by linarith)
  let Q := ProbDist.bernoulli t ht hu
  apply projected_info_eq (W.power n) _ (maskedWord n)
  · intro x
    let g := fun (i : Fin n) (b : Bool) => if b then some (x i) else none
    have h (i : Fin n) : Q.map (g i) = dmcRow W (x i) := by
      apply probDist_eq_of_pmf
      intro y
      cases y with
      | none => simp [Q, W, InfoTheory.bec, dmcRow, ProbDist.map, g, ProbDist.bernoulli]
      | some b =>
        by_cases e : x i = b <;>
          simp [Q, W, InfoTheory.bec, dmcRow, ProbDist.map, g, ProbDist.bernoulli, e]
    have he : (iidDist Q n).map (fun z i => g i (z i)) = dmcRow (W.power n) x := by
      rw [iid_coordinate_map]
      simp only [h]
      rfl
    rw [← he, map_comp_eq]
    change _ = (iidDist Q n).map (fun m => (m, observed bitAt n (maskOf n m) x))
    congr 1
    funext m
    apply Prod.ext <;> funext i <;>
      cases hm : m i <;>
      simp [maskedWord, g, observed, maskOf_mem, hm, bitAt, i.isLt]
  · intro x y h
    funext i
    have h1 := congrFun (congrArg Prod.fst h) i
    have h2 := congrFun (congrArg Prod.snd h) i
    cases hx : x i <;> cases hy : y i <;> simp [maskedWord,hx,hy] at h1 h2 ⊢ <;> assumption

end
run_cmd do
  for result in #[``projected_joint, ``projected_info, ``projected_info_eq, ``iid_coordinate_map,
      ``maskOf_mem, ``bec_power_info] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
