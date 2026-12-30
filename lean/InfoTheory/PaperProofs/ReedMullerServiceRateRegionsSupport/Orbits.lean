module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Peaks

/-!
# Two-object symmetry

A shear from a present coordinate can switch on any missing coordinate
allowed by the two invariant subspaces. Filling in these coordinates
takes every vector of each orbit to the same canonical representative.
-/

@[expose] public section
open Finset
open scoped symmDiff
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m r : ℕ}

def orbitIndex (I J x : Cube m) : Fin 6 :=
  if x = ∅ then 0 else if x ⊆ I ∩ J then 1 else if x ⊆ I then 2
  else if x ⊆ J then 3 else if x ⊆ I ∪ J then 4 else 5

def allowed (I J : Cube m) (a j : Fin m) : Prop :=
  (a ∈ I → j ∈ I) ∧ (a ∈ J → j ∈ J)

def representative (I J : Cube m) (n : Fin 6) : Cube m :=
  if n = 0 then ∅ else if n = 1 then I ∩ J else if n = 2 then I
  else if n = 3 then J else if n = 4 then I ∪ J else univ

theorem to_representative (I J x : Cube m) :
    x ⊆ representative I J (orbitIndex I J x) ∧
    ∀ j ∈ representative I J (orbitIndex I J x), ∃ a ∈ x, allowed I J a j := by
  by_cases he : x = ∅
  · simp [he,orbitIndex,representative]
  obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr he
  by_cases hc : x ⊆ I ∩ J
  · simp only [orbitIndex,ite_eq_right he,ite_eq_left hc]
    change x ⊆ I ∩ J ∧ ∀ j ∈ I ∩ J, _
    exact ⟨hc,fun j hj => ⟨a,ha,fun _ => (mem_inter.mp hj).1,fun _ => (mem_inter.mp hj).2⟩⟩
  simp only [orbitIndex,ite_eq_right he,ite_eq_right hc]
  by_cases hi : x ⊆ I
  · rw [ite_eq_left hi]
    have h : ¬x ⊆ J := fun h => hc (subset_inter hi h)
    obtain ⟨b,hb,hb'⟩ := not_subset.mp h
    change x ⊆ I ∧ ∀ j ∈ I, _
    exact ⟨hi,fun j hj => ⟨b,hb,fun _ => hj,fun h => (hb' h).elim⟩⟩
  rw [ite_eq_right hi]
  obtain ⟨b,hb,hb'⟩ := not_subset.mp hi
  by_cases hj : x ⊆ J
  · rw [ite_eq_left hj]
    change x ⊆ J ∧ ∀ j ∈ J, _
    exact ⟨hj,fun j h => ⟨b,hb,fun hh => (hb' hh).elim,fun _ => h⟩⟩
  rw [ite_eq_right hj]
  obtain ⟨c,hc,hc'⟩ := not_subset.mp hj
  by_cases hu : x ⊆ I ∪ J
  · rw [ite_eq_left hu]
    change x ⊆ I ∪ J ∧ ∀ j ∈ I ∪ J, _
    refine ⟨hu,?_⟩
    intro j h
    rcases mem_union.mp h with h|h
    · exact ⟨c,hc,fun _ => h,fun h => (hc' h).elim⟩
    · exact ⟨b,hb,fun h => (hb' h).elim,fun _ => h⟩
  · rw [ite_eq_right hu]
    obtain ⟨d,hd,hd'⟩ := not_subset.mp hu
    change x ⊆ univ ∧ ∀ j ∈ univ, _
    exact ⟨subset_univ _,fun j _ => ⟨d,hd,fun h => (hd' (mem_union_left _ h)).elim,
      fun h => (hd' (mem_union_right _ h)).elim⟩⟩

theorem fill {I J x T : Cube m} {Y : Type} {f : Cube m → Y}
    (hf : ∀ a j, j ≠ a → allowed I J a j → ∀ z, f (flip {a} j z) = f z)
    (h : ∀ j ∈ T, ∃ a ∈ x, allowed I J a j) : f (T ∪ x) = f x := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    obtain ⟨a,ha,hA⟩ := h j (mem_insert_self _ _)
    have he := ih fun i hi => h i (mem_insert_of_mem hi)
    by_cases hx : j ∈ x
    · rwa [insert_union,insert_eq_of_mem (mem_union_right T hx)]
    · have hne : j ≠ a := by rintro rfl; contradiction
      have eq : insert j T ∪ x = flip {a} j (T ∪ x) := by
        ext i
        simp only [mem_flip,singleton_subset_iff,mem_union,mem_insert]
        grind
      rw [eq,hf _ _ hne hA,he]

theorem orbit_const {I J x y : Cube m} {Y : Type} {f : Cube m → Y}
    (hf : ∀ a j, j ≠ a → allowed I J a j → ∀ z, f (flip {a} j z) = f z)
    (h : orbitIndex I J x = orbitIndex I J y) : f x = f y := by
  have aux (z : Cube m) : f (representative I J (orbitIndex I J z)) = f z := by
    obtain ⟨hs,ha⟩ := to_representative I J z
    simpa only [union_eq_left.mpr hs] using fill hf ha
  rw [← aux x,h,aux]

/-- An invertible additive map of a binary vector space is exactly an
invertible linear map. Addition on supports is symmetric difference. -/
def Stabilizes (I J : Cube m) (g : Equiv.Perm (Cube m)) :=
  (∀ x y, g (x ∆ y) = g x ∆ g y) ∧
  (∀ x, g x ⊆ I ↔ x ⊆ I) ∧ (∀ x, g x ⊆ J ↔ x ⊆ J)

theorem shear_stabilizes {I J : Cube m} {a j : Fin m} (h : j ≠ a) (ha : allowed I J a j) :
    Stabilizes I J (change {a} j (by simpa)) := by
  have aux (K : Cube m) (hk : a ∈ K → j ∈ K) (x : Cube m) (hx : x ⊆ K) :
      flip {a} j x ⊆ K := by
    intro b hb
    rw [mem_flip] at hb
    split at hb
    · rename_i hh
      exact hh.1.symm ▸ hk (hx (singleton_subset_iff.mp hh.2))
    · exact hx hb
  have aux' (K : Cube m) (hk : a ∈ K → j ∈ K) (x : Cube m) :
      flip {a} j x ⊆ K ↔ x ⊆ K := by
    refine ⟨fun he => ?_,aux K hk x⟩
    simpa only [flip_flip _ _ (show j ∉ ({a} : Cube m) by simpa)] using aux K hk _ he
  refine ⟨?_,aux' I ha.1,aux' J ha.2⟩
  intro x y
  change flip {a} j (x ∆ y) = flip {a} j x ∆ flip {a} j y
  ext b
  simp only [mem_flip,singleton_subset_iff,mem_symmDiff]
  grind

theorem Stabilizes.symm {I J : Cube m} {g : Equiv.Perm (Cube m)} (h : Stabilizes I J g) :
    Stabilizes I J g.symm := by
  refine ⟨fun x y => g.injective ?_, fun x => ?_,fun x => ?_⟩
  · rw [h.1,g.apply_symm_apply,g.apply_symm_apply,g.apply_symm_apply]
  · simpa using (h.2.1 (g.symm x)).symm
  · simpa using (h.2.2 (g.symm x)).symm

theorem Stabilizes.sumSpace {I J : Cube m} {g : Equiv.Perm (Cube m)} (h : Stabilizes I J g)
    {x : Cube m} (hx : x ⊆ I ∪ J) : g x ⊆ I ∪ J := by
  have he : x = (x ∩ I) ∆ (x \ I) := by
    ext; simp only [mem_symmDiff,mem_inter,mem_sdiff]; grind
  have h1 := (h.2.1 _).mpr (show x ∩ I ⊆ I from inter_subset_right)
  have h2 := (h.2.2 _).mpr (show x \ I ⊆ J by
    intro a ha
    exact (mem_union.mp (hx (mem_sdiff.mp ha).1)).resolve_left (mem_sdiff.mp ha).2)
  rw [he,h.1]
  exact symmDiff_subset_union.trans (union_subset_union h1 h2)

theorem Stabilizes.orbit {I J : Cube m} {g : Equiv.Perm (Cube m)} (h : Stabilizes I J g)
    (x : Cube m) : orbitIndex I J (g x) = orbitIndex I J x := by
  have hz : g ∅ = ∅ := by simpa using h.1 ∅ ∅
  have he : g x = ∅ ↔ x = ∅ := by rw [← hz, g.injective.eq_iff,hz]
  have hu : g x ⊆ I ∪ J ↔ x ⊆ I ∪ J := by
    refine ⟨fun h' => ?_,h.sumSpace⟩
    simpa using h.symm.sumSpace h'
  simp only [orbitIndex,he,subset_inter_iff,h.2.1,h.2.2,hu]

theorem orbit_iff (I J x y : Cube m) :
    orbitIndex I J x = orbitIndex I J y ↔ ∃ g, Stabilizes I J g ∧ g x = y := by
  refine ⟨fun he => ?_,?_⟩
  · let p (z : Cube m) : Prop := ∃ g, Stabilizes I J g ∧ g x = z
    have hext (a j : Fin m) (hj : j ≠ a) (ha : allowed I J a j) (z : Cube m) :
        p z → p (flip {a} j z) := by
      rintro ⟨g,hg,rfl⟩
      let t := change {a} j (show j ∉ ({a} : Cube m) by simpa)
      have ht : Stabilizes I J t := shear_stabilizes hj ha
      refine ⟨g.trans t,⟨?_,fun z => (ht.2.1 _).trans (hg.2.1 _),
        fun z => (ht.2.2 _).trans (hg.2.2 _)⟩,rfl⟩
      intro u v
      simp only [Equiv.trans_apply,hg.1,ht.1]
    have hinv : ∀ a j, j ≠ a → allowed I J a j → ∀ z, p (flip {a} j z) = p z := by
      intro a j hj ha z
      refine propext ⟨fun hz => ?_,hext a j hj ha z⟩
      simpa only [flip_flip _ _ (show j ∉ ({a} : Cube m) by simpa)] using hext a j hj ha _ hz
    have hst : p x := ⟨Equiv.refl _,⟨fun _ _ => rfl,fun _ => Iff.rfl,fun _ => Iff.rfl⟩,rfl⟩
    exact (orbit_const hinv he).mp hst
  · rintro ⟨g,hg,rfl⟩
    exact (hg.orbit _).symm

theorem restrict_demand {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    {G : I → X → ZMod 2} {μ : X → ℝ} {a : I → ℝ} (ha : Serves G μ a) (T : Finset I) :
    Serves G μ (fun i => if i ∈ T then a i else 0) := by
  obtain ⟨f,hf,hz,hr,hc⟩ := ha
  refine ⟨fun i R => if i ∈ T then f i R else 0,?_,?_,?_,?_⟩
  · intro i R
    dsimp only
    split <;> first | exact hf _ _ | exact le_rfl
  · intro i R h
    simp [hz i R h]
  · intro i
    by_cases h : i ∈ T <;> simp [hr,h]
  · intro x
    refine le_trans (sum_le_sum fun i _ => sum_le_sum fun R _ => ?_) (hc x)
    by_cases h : i ∈ T <;> by_cases hx : x ∈ R <;> simp [h,hx,hf]

def PairProjection (I J : Object r m) (u v : ℝ) : Prop :=
  ∃ a, Serves (monomial r m) (fun _ => 1) a ∧ a I = u ∧ a J = v

noncomputable def pairDemand (I J : Object r m) (u v : ℝ) (K : Object r m) :=
  if K = I then u else if K = J then v else 0

theorem pair_iff (I J : Object r m) (u v : ℝ) :
    PairProjection I J u v ↔ (I = J → u = v) ∧
      Serves (monomial r m) (fun _ => 1) (pairDemand I J u v) := by
  constructor
  · rintro ⟨a,ha,rfl,rfl⟩
    refine ⟨fun h => congrArg a h,?_⟩
    have he : pairDemand I J (a I) (a J) = fun K => if K ∈ ({I,J} : Finset _) then a K else 0 := by
      funext K
      by_cases hi : K = I <;> by_cases hj : K = J <;> simp [pairDemand,hi,hj]
      grind
    rw [he]
    exact restrict_demand ha _
  · rintro ⟨he,ha⟩
    refine ⟨_,ha,by simp [pairDemand],?_⟩
    by_cases h : I = J
    · simp [pairDemand,← h,he h]
    · simp [pairDemand,Ne.symm h]

theorem six_orbits (hr : r < m) (I J : Object r m) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    PairProjection I J u v ↔ (I = J → u = v) ∧
      ∀ w p, (∀ x, 0 ≤ w x) →
      (∀ x y, orbitIndex I.val J.val x = orbitIndex I.val J.val y → w x = w y) →
      Dual (monomial r m) w p →
      ∑ K, p K * pairDemand I J u v K ≤ ∑ x, w x := by
  rw [pair_iff]
  apply and_congr_right
  intro _
  constructor
  · intro h w p hw _ hp
    simpa using hp.bound hw h
  intro h
  have hn (K) : 0 ≤ pairDemand I J u v K := by unfold pairDemand; split_ifs <;> first | assumption | exact le_rfl
  apply (symmetric_duality (fun i => ⟨_,standard_recovery i⟩) hn).mpr
  intro w p hw hinv hp
  apply h w p hw _ hp
  intro x y eq
  refine orbit_const (f := w) ?_ eq
  intro a j hj ha
  apply hinv (1,change {a} j (by simpa))
  refine ⟨fun _ => rfl,?_⟩
  intro K hk R hR
  by_cases hi : K = I
  · subst K
    exact recover_shear hr I a j hj ha.1 hR
  by_cases hj' : K = J
  · subst K
    exact recover_shear hr J a j hj ha.2 hR
  simp [pairDemand,hi,hj'] at hk

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
