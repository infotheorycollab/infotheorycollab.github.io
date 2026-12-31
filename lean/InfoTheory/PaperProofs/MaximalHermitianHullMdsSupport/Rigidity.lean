module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Second
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.ZeroLemma
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Universal

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t m : ℕ}
namespace Data
variable (D : Data F q t)

theorem full_support (hn : D.length = q*q+1) : D.a ≠ 0 ∧ ∀ x, D.w x ≠ 0 := by
  have hs := card_le_univ D.S
  rw [D.card] at hs
  unfold length at hn
  split at hn
  · omega
  · have he : D.S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ,D.card]; omega)
    exact ⟨‹_›,fun x => (D.support x).mpr (by rw [he]; exact mem_univ _)⟩

theorem rigid (hq : 1 < q) (hn : D.length = q*q+1) {f : F[X]} (hf : D.Minimal f)
    (hz : f.natDegree = 0 ∨ (D.phi f).natDegree = 0)
    (hs : f.natDegree + (D.phi f).natDegree < 2*q) :
    ∃ c : F, c ≠ 0 ∧ ∀ x, D.w x = c := by
  classical
  have hne := D.phi_ne hf.1.1 hf.2.1
  have hd := small_digit hq hs (D.digit_degree hf.1 hf.1 hf.2.1 hf.2.1)
  let P := f * D.phi f
  have h : ∀ x, P.eval x ^ q = P.eval x := by
    intro x
    rw [← twisted_eval D.card D.frob D.power (D.product_lt hf.1 hf.1),D.conjugate hf.1 hf.1]
  have hnr : (fiber P 0).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro x hx
    have he : f.eval x * (D.phi f).eval x = 0 := by
      rw [← eval_mul]
      exact (mem_filter.mp hx).2
    have hw := (D.full_support hn).2 x
    have h0 : f.eval x = 0 := by
      by_contra hh
      rw [D.phi_eval] at he
      exact mul_ne_zero hh (mul_ne_zero hw (pow_ne_zero _ hh)) he
    have h0' : (D.phi f).eval x = 0 := by rw [D.phi_eval,h0,zero_pow D.pos.ne',mul_zero]
    rcases hz with hf'|hg'
    · apply hf.2.1
      rw [eq_C_of_natDegree_eq_zero hf'] at h0 ⊢
      simpa using h0
    · apply hne
      rw [eq_C_of_natDegree_eq_zero hg'] at h0' ⊢
      simpa using h0'
  have heq : P.natDegree = f.natDegree + (D.phi f).natDegree :=
    natDegree_mul hf.2.1 hne
  rcases hd with hd|hd|hd
  · refine ⟨D.w 0,(D.full_support hn).2 _,fun x => ?_⟩
    have he : (D.phi f).eval x = (D.phi f).eval 0 := by
      rw [eq_C_of_natDegree_eq_zero (by omega : (D.phi f).natDegree = 0),eval_C,eval_C]
    rw [D.phi_eval,D.phi_eval] at he
    have hc := eq_C_of_natDegree_eq_zero (by omega : f.natDegree = 0)
    have hfn : f.coeff 0 ≠ 0 := fun he' => hf.2.1 (hc.trans (by rw [he',map_zero]))
    rw [hc,eval_C,eval_C] at he
    exact mul_right_cancel₀ (pow_ne_zero _ hfn) he
  · have := degree_q_roots hq D.card h (heq.trans hd)
    omega
  · have := degree_succ_roots hq D.card D.frob D.power h (heq.trans hd)
    omega

theorem actual (L U : ℕ) (full : Bool)
    (hb : ∀ f, D.Minimal f →
      ((D.pair f).1 < L ∧ t+1 ≤ (D.pair f).2 ∧ (D.pair f).2 < U) ∨
        (full = true ∧ D.pair f = (t,t))) :
    ∃ B : Finset (ℕ × ℕ), B.card = finrank F D.hull ∧ Clique q (t+1) L U full B ∧
      ∀ p ∈ B, ∃ f, D.Minimal f ∧ D.pair f = p := by
  classical
  obtain ⟨A,hA,hm,hd,he⟩ := D.representatives
  have hinj : Set.InjOn D.pair ↑A := by
    intro f hf g hg e
    exact hd hf hg (congrArg Prod.fst e)
  refine ⟨A.image D.pair, (card_image_of_injOn hinj).trans hA, ⟨?_,?_,?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    exact hb _ (hm _ hf)
  · intro p hp r hr e
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
    exact congrArg D.pair (hd hf hg e)
  · intro p hp r hr e
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
    apply congrArg D.pair
    apply he hf hg
    have h1 := D.phi_lt f
    have h2 := D.phi_lt g
    simp only [pair] at e
    change (D.phi f).natDegree = (D.phi g).natDegree
    omega
  · intro p hp r hr
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hr
    exact D.cross (hm _ hf) (hm _ hg)
  · intro p hp
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hp
    exact ⟨f,hm _ hf,rfl⟩

theorem core (hn : D.length = q*q+1) :
    ∃ B, Clique q (t+1) t (q*q) false B ∧ finrank F D.hull - 1 ≤ B.card ∧
      ∀ p ∈ B, ∃ f, D.Minimal f ∧ D.pair f = p := by
  obtain ⟨B,hB,hc,hf⟩ := D.actual t (q*q) true
    (fun _ h => (D.full_box h (D.full_support hn).1).imp_right fun e => ⟨rfl,e⟩)
  let p := (t,t)
  refine ⟨B.erase p, ⟨?_,hc.fst.mono (erase_subset _ _),hc.snd.mono (erase_subset _ _),
    fun _ hi _ hj => hc.cross _ (mem_erase.mp hi).2 _ (mem_erase.mp hj).2⟩, ?_,
    fun _ hp => hf _ (mem_erase.mp hp).2⟩
  · intro x hx
    obtain ⟨hne,hx⟩ := mem_erase.mp hx
    exact Or.inl ((hc.box x hx).resolve_right fun he => hne he.2)
  · by_cases hp : p ∈ B
    · rw [card_erase_of_mem hp,hB]
    · rw [erase_eq_of_notMem hp,hB]; omega

theorem forced (hq : 4 ≤ q) (hm : 1 ≤ m) (hm' : 2*m < q)
    (ht : t+m+2 = m*q+q) (hn : D.length = q*q+1)
    (hd : t+1 ≤ finrank F D.hull + m*m) :
    ∃ c : F, c ≠ 0 ∧ ∀ x, D.w x = c := by
  obtain ⟨B,h,hc,hf⟩ := D.core hn
  obtain ⟨p,hp,hp'⟩ := h.first hq hm hm' ht (by omega)
  obtain ⟨f,hf',rfl⟩ := hf p hp
  change f.natDegree = 0 at hp'
  have he := h.range_of hp
  have he' := D.phi_lt f
  simp only [pair] at he
  have hb : ∀ r ∈ B, swap q ((D.phi f).natDegree+r.1) ≤ q*q-2-t := by
    intro r hr
    obtain ⟨g,hg,rfl⟩ := hf r hr
    have hg' := h.range_of hr
    have hg'' := D.phi_lt g
    have hi := D.digit_degree hg.1 hf'.1 hg.2.1 hf'.2.1
    rw [hp',zero_add, Nat.add_comm g.natDegree] at hi
    simp only [pair] at hg' ⊢
    omega
  have heq := D.digit_degree hf'.1 hf'.1 hf'.2.1 hf'.2.1
  rw [hp',zero_add] at heq
  have hh := h.second hq hm hm' ht (by omega) hb heq (by omega)
  exact D.rigid (by omega) hn hf' (.inl hp') (by omega)

end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds
