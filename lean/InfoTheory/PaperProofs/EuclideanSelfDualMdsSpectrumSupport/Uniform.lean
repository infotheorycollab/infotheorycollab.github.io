module
public import Mathlib.Algebra.BigOperators.Field
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Sampling
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.CardEmbedding

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Cuts

open Finset
open scoped Classical

def avg {α : Type*} (S : Finset α) (f : α → ℝ) : ℝ := (∑ x ∈ S, f x) / S.card

/-- A transitive action on the fibers yields the uniform distribution. -/
theorem uniform {α β : Type*} [Fintype α] [Nonempty α] [DecidableEq β]
    {S : Finset β} (f : α → β) (hf : ∀ i, f i ∈ S)
    (ht : ∀ x ∈ S, ∀ y ∈ S, ∃ e : Equiv.Perm α, ∀ i, f i = x → f (e i) = y)
    (g : β → ℝ) : avg univ (fun i => g (f i)) = avg S g := by
  let H (x) := univ.filter fun i => f i = x
  have hle (x) (hx : x ∈ S) (y) (hy : y ∈ S) : (H x).card ≤ (H y).card := by
    obtain ⟨e,he⟩ := ht x hx y hy
    exact card_le_card_of_injOn e (fun i hi => mem_filter.mpr
      ⟨mem_univ _,he i (mem_filter.mp hi).2⟩) e.injective.injOn
  obtain ⟨a⟩ := ‹Nonempty α›
  have hs : 0 < S.card := card_pos.mpr ⟨f a,hf a⟩
  let m := (H (f a)).card
  have hm : 0 < m := card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have he (x) (hx : x ∈ S) : (H x).card = m :=
    le_antisymm (hle x hx _ (hf a)) (hle _ (hf a) x hx)
  have hc : (univ : Finset α).card = S.card*m := by
    rw [card_eq_sum_card_fiberwise (fun i _ => hf i),sum_congr rfl he,sum_const,smul_eq_mul]
  have hh : ∑ i : α, g (f i) = m * ∑ x ∈ S, g x := by
    rw [← sum_fiberwise_of_maps_to' (fun i _ => hf i),mul_sum]
    exact sum_congr rfl fun x hx => by rw [sum_const,nsmul_eq_mul,show (H x).card = m from he x hx]
  unfold avg
  rw [hc,hh,Nat.cast_mul]
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hsr : 0 < (S.card:ℝ) := by exact_mod_cast hs
  field_simp

variable {K : Type*} [DecidableEq K] [Fintype K]

omit [DecidableEq K] in
omit [Fintype K] in
theorem move_pair {A B C D : Finset K} (hab : Disjoint A B) (hcd : Disjoint C D)
    (ha : A.card = C.card) (hb : B.card = D.card) :
    ∃ e : Equiv.Perm K, A.map e.toEmbedding = C ∧ B.map e.toEmbedding = D := by
  let p := Finset.equivOfCardEq ha
  let q := Finset.equivOfCardEq hb
  let f : A ⊕ B → K := Sum.elim Subtype.val Subtype.val
  let g : A ⊕ B → K := Sum.elim (fun x => (p x).val) (fun y => (q y).val)
  have hf : Function.Injective f := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (Subtype.ext he)
    · exact (disjoint_left.mp hab x.2 (show x.val ∈ B by rw [show x.val = y.val from he]; exact y.2)).elim
    · exact (disjoint_left.mp hab y.2 (show y.val ∈ B by rw [show y.val = x.val from he.symm]; exact x.2)).elim
    · exact congrArg Sum.inr (Subtype.ext he)
  have hg : Function.Injective g := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (p.injective (Subtype.ext he))
    · exact (disjoint_left.mp hcd (p x).2 (show (p x).val ∈ D by
        rw [show (p x).val = (q y).val from he]; exact (q y).2)).elim
    · exact (disjoint_left.mp hcd (p y).2 (show (p y).val ∈ D by
        rw [show (p y).val = (q x).val from he.symm]; exact (q x).2)).elim
    · exact congrArg Sum.inr (q.injective (Subtype.ext he))
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨e,eq_of_subset_of_card_le ?_ (by rw [card_map,ha]),
    eq_of_subset_of_card_le ?_ (by rw [card_map,hb])⟩
  · intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    change e a ∈ C
    rw [show e a = (p ⟨a,ha⟩).val from he (.inl ⟨a,ha⟩)]
    exact (p ⟨a,ha⟩).2
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hx
    change e b ∈ D
    rw [show e b = (q ⟨b,hb⟩).val from he (.inr ⟨b,hb⟩)]
    exact (q ⟨b,hb⟩).2

variable {n : ℕ}

def pairs (K : Type*) [Fintype K] [DecidableEq K] (r m : ℕ) :=
  (univ.powersetCard r : Finset (Finset K)).sigma fun X => (univ \ X).powersetCard m

omit [DecidableEq K] in
theorem tuple_exists (hn : n ≤ Fintype.card K) : Nonempty (Fin n ↪ K) :=
  ⟨(Fin.castLEEmb hn).trans (Fintype.equivFin K).symm.toEmbedding⟩

theorem uniform_pair (hn : n ≤ Fintype.card K) (A : Finset (Fin n)) (g : Finset K → Finset K → ℝ) :
    avg univ (fun a : Fin n ↪ K => g (A.map a) ((univ \ A).map a)) =
      avg (pairs K A.card (n-A.card)) (fun p => g p.1 p.2) := by
  have := tuple_exists hn
  let f (a : Fin n ↪ K) : Σ _ : Finset K, Finset K := ⟨A.map a,(univ \ A).map a⟩
  refine uniform f ?_ ?_ (fun p => g p.1 p.2)
  · intro a
    refine mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,card_map a⟩,
      mem_powersetCard.mpr ⟨?_,by rw [card_map,card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin]⟩⟩
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hy
    exact mem_sdiff.mpr ⟨mem_univ _,by simpa [f] using (mem_sdiff.mp hi).2⟩
  · rintro ⟨X,Y⟩ h ⟨X',Y'⟩ h'
    obtain ⟨hx,hy⟩ := mem_sigma.mp h
    obtain ⟨hx',hy'⟩ := mem_sigma.mp h'
    have hd : Disjoint X Y := disjoint_left.mpr fun _ h1 h2 =>
      (mem_sdiff.mp ((mem_powersetCard.mp hy).1 h2)).2 h1
    have hd' : Disjoint X' Y' := disjoint_left.mpr fun _ h1 h2 =>
      (mem_sdiff.mp ((mem_powersetCard.mp hy').1 h2)).2 h1
    obtain ⟨e,he,he'⟩ := move_pair hd hd' ((mem_powersetCard.mp hx).2.trans
      (mem_powersetCard.mp hx').2.symm) ((mem_powersetCard.mp hy).2.trans (mem_powersetCard.mp hy').2.symm)
    refine ⟨(Equiv.refl _).embeddingCongr e,?_⟩
    intro a ha
    have h1 : A.map a = X := congrArg Sigma.fst ha
    have h2 : (univ \ A).map a = Y := congrArg (fun v : Σ _ : Finset K, Finset K => v.2) ha
    change (⟨A.map (a.trans e.toEmbedding),(univ \ A).map (a.trans e.toEmbedding)⟩ :
      Σ _ : Finset K, Finset K) = _
    rw [← Finset.map_map,← Finset.map_map,h1,h2,he,he']

theorem pairs_avg {r m : ℕ} (_hn : r+m ≤ Fintype.card K) (g : Finset K → Finset K → ℝ) :
    avg (pairs K r m) (fun p => g p.1 p.2) =
      avg (univ.powersetCard r : Finset (Finset K)) (fun X => avg ((univ \ X).powersetCard m) (g X)) := by
  let M := (Fintype.card K-r).choose m
  have hc (X : Finset K) (hx : X ∈ univ.powersetCard r) : ((univ \ X).powersetCard m).card = M := by
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ X),card_univ,(mem_powersetCard.mp hx).2]
  unfold avg pairs
  rw [sum_sigma,card_sigma,sum_congr rfl hc,sum_const,smul_eq_mul,Nat.cast_mul]
  rw [sum_congr (s₁ := univ.powersetCard r) rfl (show ∀ X ∈ (univ.powersetCard r : Finset (Finset K)),
    (∑ Y ∈ (univ \ X).powersetCard m, g X Y) / (((univ \ X).powersetCard m).card:ℝ) =
    (∑ Y ∈ (univ \ X).powersetCard m, g X Y) / M from fun X hx => by rw [hc X hx])]
  rw [← sum_div,div_div,mul_comm (M:ℝ)]


theorem tuple_avg (hn : n ≤ Fintype.card K) (g : Finset K → ℝ) :
    avg univ (fun a : Fin n ↪ K => g (univ.map a)) = avg (univ.powersetCard n) g := by
  have h := uniform_pair hn univ (fun X _ => g X)
  rw [card_univ,Fintype.card_fin,Nat.sub_self,pairs_avg (by omega : n+0 ≤ Fintype.card K) (fun X _ => g X)] at h
  simpa [avg] using h

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum.Cuts
