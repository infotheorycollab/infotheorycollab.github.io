import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Discrete
import InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometrySupport.Posterior

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Discrete
open InfoTheory.Bridge Filter
open scoped BigOperators Matrix Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {M N K L : ℕ}

abbrev Words (F : Type) (n L : ℕ) := Matrix (Fin n) (Fin L) F

/-- X and Z index the supported transcripts and joint keys. Inputs range
over all words for each supported key. Only rowwise uniformity given
the key is needed for the communication converse. Security is stated as
a posterior equality after multiplication by the probability of FW.
The reference joint law on the right is for independent uniform inputs. -/
structure Scheme (I : VLSAInstance F M N K) (L : ℕ) where
  pos : 0 < L
  Z : Type
  X : Type
  [cz : Countable Z]
  [cx : Countable X]
  Key : Fin K → Type
  Msg : Fin K → Type
  z : ∀ k,Z → Key k
  m : ∀ k,X → Msg k
  enc : ∀ k,(Fin L → F) → Key k → Msg k
  x : Words F K L × Z → X
  localEnc : ∀ w k,m k (x w) = enc k (w.1 k) (z k w.2)
  inj : Function.Injective (fun i k => m k i)
  anchor : X → Words F K L
  decode : ∀ w,I.F*w.1 = I.F*anchor (x w)
  μ : Law (Words F K L × Z)
  zx : ∀ a,0 < μ.p {w | w.2=a}
  px : ∀ i,0 < μ.p {w | x w=i}
  indep : ∀ a k,μ.cond (zx a) (fun w => w.1 k) = ProbDist.uniform
  secure : ∀ i u,
    (μ.cond (px i) (fun w => I.G*w.1)).pmf u *
      (ProbDist.uniform (α := Words F M L)).pmf (I.F*anchor i) =
    ((ProbDist.uniform (α := Words F K L)).map (fun w => (I.F*w,I.G*w))).pmf (I.F*anchor i,u)

attribute [instance] Scheme.cz Scheme.cx

variable {I : VLSAInstance F M N K} (S : Scheme I L)

lemma injective (k) (a : S.Z) : Function.Injective (fun w => S.enc k w (S.z k a)) := by
  classical
  intro w1 w2 he
  let W (w : Fin L → F) : Words F K L := Matrix.of fun j => if j=k then w else 0
  have hx : S.x (W w1,a) = S.x (W w2,a) := by
    apply S.inj;funext j
    simp only [S.localEnc]
    change S.enc j (if j=k then w1 else 0) (S.z j a) = S.enc j (if j=k then w2 else 0) (S.z j a)
    by_cases h : j=k
    · subst j;simpa using he
    simp [h]
  have hd := S.decode (W w1,a)
  rw [hx,← S.decode] at hd
  obtain ⟨i,hi⟩ := I.col_ne_zero k
  funext j
  apply mul_left_cancel₀ hi
  simpa [W,Matrix.mul_apply,ite_apply] using congrFun (congrFun hd i) j

def inv (k) (b : S.Msg k) (a : S.Key k) : Fin L → F :=
  Function.invFun (fun w => S.enc k w a) b

lemma recover (w : Words F K L × S.Z) (k) :
    inv S k (S.m k (S.x w)) (S.z k w.2) = w.1 k := by
  rw [S.localEnc]
  exact Function.leftInverse_invFun (injective S k w.2) _

def delta (i : S.X) (w : Words F K L × S.Z) := w.1 - S.anchor i

lemma uniform_G (i : S.X) :
    S.μ.cond (S.px i) (fun w => I.G*w.1) = ProbDist.uniform := by
  apply probDist_ext;intro u
  have ht := S.secure i u
  rw [uniform_FG_mul] at ht
  simp only [ProbDist.prod,ProbDist.uniform] at ht ⊢
  rw [mul_comm] at ht
  exact mul_left_cancel₀ (by positivity) ht

lemma sections (i : S.X) :
    ∃ h ∈ closure I.H_set, ∀ k,h k * (L:ℝ) * log2 (Fintype.card F) ≤
      shannonEntropy (S.μ.cond (S.px i) (fun w => delta S i w k)) := by
  let P := S.μ.cond (S.px i) (delta S i)
  have hf (d) (hd : 0 < P.pmf d) : I.F*d=0 := by
    by_contra hn
    have he : {w | delta S i w=d ∧ S.x w=i} = ∅ := by
      ext w; simp only [Set.mem_setOf_eq,Set.notMem_empty,iff_false]
      rintro ⟨rfl,hx⟩
      exact hn (by rw [delta,Matrix.mul_sub,S.decode,hx,sub_self])
    simp [P,Law.cond,he,S.μ.zero] at hd
  have hg : P.map (fun d => I.G*d) = ProbDist.uniform := by
    let e := Equiv.subRight (I.G*S.anchor i)
    have he : P.map (fun d => I.G*d) =
        (S.μ.cond (S.px i) (fun w => I.G*w.1)).map e := by
      unfold P;rw [Law.cond_map,Law.cond_map]
      congr 1;funext w;exact Matrix.mul_sub _ _ _
    rw [he,uniform_G]
    apply probDist_ext; intro u
    simp [ProbDist.map,ProbDist.uniform,Equiv.apply_eq_iff_eq_symm_apply]
  obtain ⟨h,hh,hl⟩ := posterior I S.pos P hf hg
  refine ⟨h,hh,fun k => ?_⟩
  have ht := hl k
  unfold H2 P at ht;rw [Law.cond_map] at ht
  exact ht

end
end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry.Discrete
