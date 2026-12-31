module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Mask
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Linearized

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {q t m b c s n : ℕ}

theorem supported (hq : 1 < q) (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q) (U : Finset F) (W : F → F)
    (hW : ∀ x, W x ^ q = W x) (hU : ∀ x, W x ≠ 0 ↔ x ∈ U)
    (hs : U.card = n+s) (ht : t < n) :
    ∃ (D : Data F q t) (P : F[X]), D.Realized ∧ D.length = n ∧ D.S ⊆ U ∧ D.a = 0 ∧
      P.natDegree = s ∧ ∀ x, D.w x = W x * P.eval x ^ (q+1) := by
  obtain ⟨A,hA,hcard⟩ := exists_subset_card_eq (show s ≤ U.card by omega)
  let P := Lagrange.nodal A id
  have hd : P.natDegree = s := Lagrange.natDegree_nodal.trans hcard
  have hS : (U \ A).card = n := by rw [card_sdiff_of_subset hA,hs,hcard,Nat.add_sub_cancel]
  let w := fun x => W x * P.eval x ^ (q+1)
  have hw : ∀ x, w x ^ q = w x :=
    fun x => by unfold w; rw [mul_pow,hW,norm_fixed hc]
  have hv : ∀ x, w x ≠ 0 ↔ x ∈ U \ A := by
    intro x
    have he : P.eval x ≠ 0 ↔ x ∉ A := by
      constructor
      · exact fun hx h => hx (Lagrange.eval_nodal_at_node (v := id) h)
      · exact fun hx => Lagrange.eval_nodal_not_at_node fun y hy e => hx (by change x = y at e; rwa [e])
    rw [mem_sdiff,← hU,← he]
    simp only [w,ne_eq,mul_eq_zero,pow_eq_zero_iff (Nat.succ_ne_zero _),not_or]
  let D : Data F q t := ⟨hc,σ,hp,U\A,w,0,hv,hw,zero_pow (by omega),by omega⟩
  choose v hv' using fun x => norm_preimage hq hc σ hp _ (hw x)
  refine ⟨D,P,⟨v,0,fun x => (hv' x).symm,(zero_pow (Nat.succ_ne_zero _)).symm⟩,
    ?_,sdiff_subset,rfl,hd,fun _ => rfl⟩
  simp [D,Data.length,hS]

theorem space_lower (hq : 1 < q) (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q)
    {V : Finset F} (hv : Space q b V) (he : c*b = q) (hc' : 2 ≤ c)
    (hb : b ≤ q) (hm : m < b)
    (hn : n+s = b*q) (hk : t+1+s+m ≤ m*q+b) :
    ∃ D : Data F q t, D.Realized ∧ D.length = n ∧ D.S ⊆ trSet q V ∧
      t+1 ≤ finrank F D.hull + c*(m*m) := by
  let U := trSet q V
  let W := fun x : F => if x ∈ U then (1:F) else 0
  have hW : ∀ x, W x ^ q = W x := by
    intro x
    unfold W
    split
    · exact one_pow _
    · exact zero_pow (by omega)
  have hU : ∀ x, W x ≠ 0 ↔ x ∈ U := by intro x; simp [W]
  have hs : U.card = n+s := (tr_count hq hc σ hp V hv.fixed).trans (by rw [hv.size,hn])
  have ht : t < n := by
    have h := Nat.mul_le_mul_right q hm
    rw [Nat.succ_mul] at h
    omega
  obtain ⟨D,P,hD,hl,hsub,ha,hd,hw⟩ := supported hq hc σ hp U W hW hU hs ht
  obtain ⟨L,Q,hL,hQ,hind⟩ := hv.indicator_poly hq hc σ hp he
  refine ⟨D,hD,hl,hsub,D.masked_lower (by omega : m < q) P L Q hQ hc' ?_ ?_ ?_ ha⟩
  · intro i hi
    have h := Nat.mul_le_mul_right b hi
    rw [Nat.succ_mul,he] at h
    have hdeg := natDegree_mul_le (p := P) (q := L^i)
    rw [hd,natDegree_pow,hL] at hdeg
    unfold peak
    omega
  · intro i hi
    have h := Nat.mul_le_mul_right b hi
    rw [Nat.succ_mul,Nat.succ_mul,he] at h
    have hdeg := natDegree_mul_le (p := P) (q := L^i)
    rw [hd,natDegree_pow,hL] at hdeg
    unfold peak
    omega
  · intro x
    rw [hw,hind]

theorem trace_complement (hq : 4 ≤ q) (hc : Fintype.card F = q*q)
    (σ : F →+* F) (hp : ∀ x, σ x = x^q)
    (hk : q ≤ t) (hk' : t+1 ≤ 2*q-2)
    (hn : (q*q-3*q+2+(t+1) ≤ n ∧ n ≤ q*q-q) ∨ n = q*q-2*q+1+(t+1)) :
    Exact F q t n (t+1-2) := by
  have hq' := Nat.mul_le_mul_right q hq
  have hq2 : 1 < q := by omega
  have ht : t < n := by omega
  have hpeak : peak q 1 = 2*q-2 := by unfold peak;omega
  refine ⟨?_,fun D _ hd => ?_⟩
  · rcases hn with hn|hn
    · let U := univ \ trSet q ({0} : Finset F)
      let W := fun x : F => x+x^q
      have hU : ∀ x, W x ≠ 0 ↔ x ∈ U := by simp [U,W,trSet]
      have hV := tr_count hq2 hc σ hp ({0} : Finset F) (by simp [zero_pow (by omega : q ≠ 0)])
      rw [card_singleton,one_mul] at hV
      have hs : U.card = n+(q*q-q-n) := by
        unfold U
        rw [card_sdiff_of_subset (subset_univ _),card_univ,hc,hV]
        omega
      obtain ⟨D,P,hD,hl,_,ha,hd,hw⟩ := supported hq2 hc σ hp U W (tr_fixed hc σ hp) hU hs ht
      have := D.trace_lower hq P (by omega) hw ha
      exact ⟨D,hD,hl,by omega⟩
    · have hs : (univ : Finset F).card = n+(q*q-n) := by rw [card_univ,hc];omega
      obtain ⟨D,P,hD,hl,_,ha,hd,hw⟩ := supported hq2 hc σ hp univ (fun _ => 1)
        (fun _ => one_pow _) (by simp) hs ht
      have := D.boundary_lower hq P (by omega) (fun x => by rw [hw,one_mul]) ha
      exact ⟨D,hD,hl,by omega⟩
  · by_contra! h
    have := D.rank_necessary (by omega) hk
    omega

end InfoTheory.PaperProofs.MaximalHermitianHullMds
