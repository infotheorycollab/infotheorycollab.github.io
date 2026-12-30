import InfoTheory.PaperProofs.NetworkCodingYyzConeDecidabilitySupport.CertRecBridge
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
open Cert InfoTheory.Problems.NetworkCodingCapacityDecidability
open InfoTheory.PaperProofs.StrictLinearIipUndecidability
open scoped Classical
variable {α β : Type} [Primcodable α] [Primcodable β]

abbrev Network := Σ v k, MultiSourceDAG v k

variable {V K : ℕ}

lemma recovered (g : Graph) (D : MultiSourceDAG V K)
    (hv : vertices g = V) (hk : sources g = K)
    (hs : ∀ i : Fin K, source g i = (D.src i).val)
    (ha : ∀ u v : Fin V, edge g u v ↔ D.adj u v = true)
    (hd : ∀ v : Fin V, ∀ i : Fin K, demand g v i ↔ D.dem v i = true) :
    (⟨vertices g,sources g,net g⟩ : Network) = ⟨V,K,D⟩ := by
  subst V K
  have ha' : (net g).adj = D.adj :=
    funext fun u => funext fun v => by simp [net,ha]
  have hd' : (net g).dem = D.dem :=
    funext fun v => funext fun i => by simp [net,hd]
  have hs' : (net g).src = D.src := funext fun i => Fin.ext (hs i)
  have he : net g = D := by
    cases D
    change MultiSourceDAG.mk (net g).adj (net g).src (net g).dem = _
    rw [ha',hs',hd']
  rw [he]

def pairs (f : Fin V → Fin K → Bool) : List (ℕ × ℕ) :=
  ((Finset.univ.filter (fun p : Fin V × Fin K => f p.1 p.2 = true)).image
    (fun p => (p.1.val,p.2.val))).toList

lemma pairs_iff (f : Fin V → Fin K → Bool) (u : Fin V) (v : Fin K) :
    (u.val,v.val) ∈ pairs f ↔ f u v = true := by
  simp only [pairs,Finset.mem_toList,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,
    true_and,Prod.mk.injEq,Fin.val_inj]
  constructor
  · rintro ⟨⟨i,j⟩,h,rfl,rfl⟩
    exact h
  exact fun h => ⟨(u,v),h,rfl,rfl⟩

def encode (D : MultiSourceDAG V K) : Graph :=
  (V-1,List.ofFn (fun i => (D.src i).val),pairs D.adj,pairs D.dem)

theorem encode_eq (D : MultiSourceDAG V K) (h : 0 < V) :
    (⟨vertices (encode D),sources (encode D),net (encode D)⟩ : Network) = ⟨V,K,D⟩ := by
  have hv : vertices (encode D) = V := Nat.sub_add_cancel h
  apply recovered _ _ hv (List.length_ofFn) _ (pairs_iff D.adj) (pairs_iff D.dem)
  intro i
  rw [source,hv]
  change (List.ofFn (fun k => (D.src k).val)).getD i.val 0 % V = _
  rw [get_ofFn,Nat.mod_eq_of_lt (D.src i).isLt]

theorem coverage (D : MultiSourceDAG V K) (h : 0 < V) :
    ∃ g, (⟨vertices g,sources g,net g⟩ : Network) = ⟨V,K,D⟩ :=
  ⟨encode D,encode_eq D h⟩

open Lean in
run_cmd do
  for n in #[``Network, ``recovered, ``pairs, ``pairs_iff, ``encode, ``encode_eq, ``coverage] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.NetworkCodingYyzConeDecidability.CertRec
end
