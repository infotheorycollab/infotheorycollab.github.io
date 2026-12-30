import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GaussianSynthesis

/-!
# Channels with a prescribed output law

Postprocess a finite channel using maximal coupling. The channel input
keeps its original law, the output marginal becomes exact, and every
bounded nonnegative loss increases by at most its range times TV.
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology InformationTheory
namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
open Classical TestChannel

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

lemma exp_const (P : ProbDist A) (x : ℝ) : expectDist P (fun _ => x) = x := by
  rw [expectDist,← Finset.sum_mul,P.sum_one,one_mul]

lemma exp_mono (P : ProbDist A) {f : A → ℝ} {x : ℝ} (h : ∀ a,f a ≤ x) :
    expectDist P f ≤ x := by
  exact (exp_le P h).trans_eq (exp_const P x)

lemma exp_nn (P : ProbDist A) {f : A → ℝ} (h : ∀ a,0 ≤ f a) :
    0 ≤ expectDist P f := by
  exact Finset.sum_nonneg fun a _ => mul_nonneg (P.nonneg _) (h a)

lemma exp_comm (P : ProbDist A) (Q : ProbDist B) (f : A → B → ℝ) :
    expectDist P (fun a => expectDist Q (f a)) =
    expectDist Q (fun b => expectDist P (fun a => f a b)) := by
  unfold expectDist
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma exp_prod (P : ProbDist A) (Q : ProbDist B) (f : A × B → ℝ) :
    expectDist (P.prod Q) f = expectDist P (fun a => expectDist Q (fun b => f (a,b))) := by
  unfold expectDist
  rw [Fintype.sum_prod_type]
  simp only [ProbDist.prod,Finset.mul_sum,mul_assoc]

lemma exp_out (P : ProbDist A) (W : Channel A B) (f : B → ℝ) :
    expectDist (outputMarginal P W) f = expectDist P (fun a => expectDist (W a) f) := by
  unfold expectDist
  simp_rw [outputMarginal_pmf,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

lemma exp_condFst (P : ProbDist (A × B)) (f : A × B → ℝ) :
    expectDist P f = expectDist P.snd (fun b => expectDist (condFst P b) (fun a => f (a,b))) := by
  unfold expectDist
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [joint_pmf_eq_snd_mul_condFst P,mul_assoc]

lemma out_condFst (P : ProbDist (A × B)) : outputMarginal P.snd (condFst P) = P.fst := by
  apply finite_ext
  intro a
  exact Finset.sum_congr rfl fun b _ => (joint_pmf_eq_snd_mul_condFst P a b).symm

lemma joint_condFst (P : ProbDist (A × B)) : jointOfChannel P.snd (condFst P) = P.map Prod.swap := by
  apply finite_ext
  rintro ⟨b,a⟩
  unfold ProbDist.map
  dsimp only
  rw [Finset.sum_eq_single (a,b)]
  · simp only [Prod.swap_prod_mk,↓reduceIte,jointOfChannel]
    exact (joint_pmf_eq_snd_mul_condFst P a b).symm
  · rintro ⟨a',b'⟩ _ h
    exact ite_eq_right (fun hh => h (congrArg Prod.swap hh))
  · simp

lemma exp_ext {P Q : ProbDist A} (h : ∀ f : A → ℝ,expectDist P f = expectDist Q f) : P = Q := by
  apply finite_ext;intro a
  simpa [expectDist] using h (fun b => if b = a then 1 else 0)

lemma tv_channel (P Q : ProbDist A) (W : Channel A B) :
    tvDistance (outputMarginal P W) (outputMarginal Q W) ≤ tvDistance P Q := by
  exact (tvDistance_snd_le _ _).trans_eq (tvDistance_shared_channel P Q W)

theorem repair (P : ProbDist A) (W : Channel A B) (Q : ProbDist B) :
    ∃ W' : Channel A B,outputMarginal P W' = Q ∧
      ∀ (f : A → B → ℝ) (L : ℝ), (∀ a b,0 ≤ f a b) → (∀ a b,f a b ≤ L) →
        expectDist P (fun a => expectDist (W' a) (f a)) ≤
        expectDist P (fun a => expectDist (W a) (f a)) + L*tvDistance (outputMarginal P W) Q := by
  let R := outputMarginal P W
  let J := InfoTheory.Bridge.maxCoupling Q R
  let T := condFst J
  let e := fun b c : B => if b ≠ c then (1:ℝ) else 0
  have hout : outputMarginal R T = Q := by
    have H := out_condFst J
    rw [show J.snd = R from maxCoupling_snd _ _,show J.fst = Q from maxCoupling_fst _ _] at H
    exact H
  have herr : expectDist R (fun b => expectDist (T b) (e b)) = tvDistance R Q := by
    have H := exp_condFst J (fun p => e p.2 p.1)
    rw [show J.snd = R from maxCoupling_snd _ _] at H
    erw [← H,tvDistance_comm,← maxCoupling_estErrorProb]
    simp [expectDist,estErrorProb,e,J]
  refine ⟨fun a => outputMarginal (W a) T,?_,?_⟩
  · apply exp_ext;intro f
    rw [exp_out,← hout,exp_out,exp_out]
    simp_rw [exp_out]
  intro f L h0 hL
  change _ ≤ _ + L*tvDistance R Q
  rw [← herr,exp_out,← exp_mul,← exp_add]
  refine exp_le P fun a => ?_
  dsimp only
  rw [exp_out,← exp_mul,← exp_add]
  refine exp_le (W a) fun b => ?_
  rw [← exp_mul]
  conv_rhs => lhs;rw [← exp_const (T b) (f a b)]
  rw [← exp_add]
  refine exp_le (T b) fun c => ?_
  by_cases h : b = c
  · simp [e,h]
  · simp only [e,ite_eq_left h,mul_one]
    linarith [h0 a b,hL a c]

variable {n m k j : ℕ}

noncomputable def flat (hm : 0 < m) : ProbDist (Fin m) where
  pmf _ := 1/m
  nonneg _ := by positivity
  sum_one := by
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp

lemma avg (hm : 0 < m) (f : Fin m → ℝ) :
    expectDist (flat hm) f = 1/(m:ℝ)*∑ i,f i := by
  rw [expectDist,Finset.mul_sum];rfl

lemma avg_prod (hm : 0 < m) (hk : 0 < k) (f : Fin (m*k) → ℝ) :
    expectDist (flat (Nat.mul_pos hm hk)) f =
      expectDist (flat hk) (fun u => expectDist (flat hm) (fun i => f (finProdFinEquiv (i,u)))) := by
  rw [avg,avg,← Equiv.sum_comp finProdFinEquiv f,Fintype.sum_prod_type,Finset.sum_comm]
  simp_rw [avg,← Finset.mul_sum]
  rw [Nat.cast_mul]
  ring

lemma out_flat (hm : 0 < m) (W : Channel A B) (c : Fin m → A) :
    outputMarginal (flat hm) (fun i => W (c i)) = codebookMixture hm W c := by
  apply finite_ext;intro b
  rw [outputMarginal_pmf]
  simp only [flat,codebookMixture,Finset.mul_sum]

lemma exp_iid (W : Channel A B) (x : Fin n → A) (f : Fin n → B → ℝ) :
    expectDist (iidChannel W n x) (fun b => ∑ i,f i (b i)) =
      ∑ i,expectDist (W (x i)) (f i) := by
  rw [exp_sum (iidChannel W n x) (fun i b => f i (b i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  let F := fun j b => if j=i then (W (x j)).pmf b*f i b else (W (x j)).pmf b
  have h : ∀ y : Fin n → B, (iidChannel W n x).pmf y*f i (y i) = ∏ j,F j (y j) := by
    intro y
    unfold iidChannel;dsimp only
    conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    conv_lhs => lhs; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have he : ∏ j ∈ Finset.univ.erase i,F j (y j) =
        ∏ j ∈ Finset.univ.erase i,(W (x j)).pmf (y j) :=
      Finset.prod_congr rfl fun j hj => by simp [F,(Finset.mem_erase.mp hj).1]
    rw [he]
    simp only [F,↓reduceIte]
    ring
  unfold expectDist
  simp_rw [h]
  rw [← Fintype.prod_sum F,← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : ∏ j ∈ Finset.univ.erase i,(∑ b,F j b) = 1 :=
    Finset.prod_eq_one fun j hj => by simp [F,(Finset.mem_erase.mp hj).1,ProbDist.sum_one]
  rw [hrest,mul_one]
  simp [F]

lemma avg_iid (hn : 0 < n) (W : Channel A B) (x : Fin n → A) (f : Fin n → B → ℝ) :
    expectDist (iidChannel W n x) (fun b => expectDist (flat hn) (fun i => f i (b i))) =
      expectDist (flat hn) (fun i => expectDist (W (x i)) (f i)) := by
  simp_rw [avg]
  rw [exp_mul,exp_iid W x f]


/-- The coarse description U carries source and target channels. An
independently coded variable V supplies refinement through the channel W.
The target is obtained from U and the output of W. -/
structure Layers (A B C D : Type) [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (P : ProbDist A) where
  u : ProbDist B
  v : ProbDist C
  X : Channel B A
  W : Channel C D
  T : B → Channel D A
  input : outputMarginal u X = P
  target : outputMarginal u (fun b => outputMarginal (outputMarginal v W) (T b)) = P

variable {P : ProbDist A} (L : Layers A B C D P)

noncomputable def Layers.Y : Channel B A :=
  fun b => outputMarginal (outputMarginal L.v L.W) (L.T b)

noncomputable def Layers.Z : Channel (B × C) A :=
  fun t => outputMarginal (L.W t.2) (L.T t.1)

abbrev zip (x : Fin n → B) (y : Fin n → C) : Fin n → B × C := fun i => (x i,y i)

lemma tv_tri (P Q R : ProbDist A) :
    tvDistance P R ≤ tvDistance P Q+tvDistance Q R := by
  unfold tvDistance
  rw [← mul_add,← Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _

lemma compose (W : Channel C D) (T : B → Channel D A)
    (x : Fin n → B) (y : Fin n → C) :
    iidChannel (fun p : B × C => outputMarginal (W p.2) (T p.1)) n (zip x y) =
    outputMarginal (iidChannel W n y) (fun d => iidChannel
      (fun p : B × D => T p.1 p.2) n (zip x d)) := by
  apply finite_ext; intro a
  rw [outputMarginal_pmf]
  change (∏ i,∑ d,(W (y i)).pmf d * (T (x i) d).pmf (a i)) =
    ∑ d : Fin n → D,(∏ i,(W (y i)).pmf (d i)) * (∏ i,(T (x i) (d i)).pmf (a i))
  rw [Fintype.prod_sum (fun i d => (W (y i)).pmf d * (T (x i) d).pmf (a i))]
  exact Finset.sum_congr rfl fun d _ => Finset.prod_mul_distrib

lemma channels_comm (P : ProbDist A) (Q : ProbDist B) (W : A → Channel B C) :
    outputMarginal P (fun a => outputMarginal Q (W a)) =
    outputMarginal Q (fun b => outputMarginal P (fun a => W a b)) := by
  apply exp_ext; intro f
  simp_rw [exp_out]
  exact exp_comm P Q (fun a b => expectDist (W a b) f)

lemma channels_assoc (P : ProbDist A) (W : Channel A B) (T : Channel B C) :
    outputMarginal P (fun a => outputMarginal (W a) T) =
      outputMarginal (outputMarginal P W) T := by
  apply exp_ext;intro f
  simp_rw [exp_out]

lemma channel_prod (P : ProbDist A) (Q : ProbDist B) (W : Channel (A × B) C) :
    outputMarginal (P.prod Q) W = outputMarginal P (fun a => outputMarginal Q (fun b => W (a,b))) := by
  apply exp_ext;intro f
  simp_rw [exp_out,exp_prod]

lemma Layers.joint_target (hm : 0 < m) (hj : 0 < j)
    (x : Fin m → Fin n → B) (y : Fin j → Fin n → C) :
    tvDistance
      (outputMarginal ((flat hm).prod (flat hj)) (fun p => iidChannel L.Z n (zip (x p.1) (y p.2))))
      (iidDist P n) ≤
      tvDistance (codebookMixture hj (iidChannel L.W n) y) (iidDist (outputMarginal L.v L.W) n)+
      tvDistance (codebookMixture hm (iidChannel L.Y n) x) (iidDist P n) := by
  let S := fun i (d : Fin n → D) => iidChannel
    (fun p : B × D => L.T p.1 p.2) n (zip (x i) d)
  have hZ : ∀ i b,iidChannel L.Z n (zip (x i) b) =
      outputMarginal (iidChannel L.W n b) (S i) := fun i b => compose L.W L.T (x i) b
  have hY : ∀ i,iidChannel L.Y n (x i) =
      outputMarginal (iidDist (outputMarginal L.v L.W) n) (S i) := by
    intro i
    exact compose (fun _ : Unit => outputMarginal L.v L.W) L.T (x i) (fun _ => ())
  refine le_trans (tv_tri _ (codebookMixture hm (iidChannel L.Y n) x) _) (add_le_add ?_ le_rfl)
  rw [channel_prod,← out_flat hm]
  simp_rw [hZ,channels_assoc,out_flat hj,hY]
  rw [channels_comm (flat hm) _ S,channels_comm (flat hm) _ S]
  exact tv_channel _ _ _


variable (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) (hj : 0 < j)

/-- A finite transport code. Source laws conditioned on the message
average to the exact source for each common seed. The second set of
laws averages to the exact source over all three indices together. -/
structure Supply (P : ProbDist A) (B C : Type) [Fintype B] [Fintype C] (n : ℕ)
    {m k j : ℕ} (hm : 0 < m) (hk : 0 < k) (hj : 0 < j) where
  x : Fin (m*k) → Fin n → B
  y : Fin j → Fin n → C
  src : Channel (Fin (m*k)) (Fin n → A)
  tgt : Channel (Fin (m*k) × Fin j) (Fin n → A)
  hsrc : ∀ w,outputMarginal (flat hm) (fun i => src (finProdFinEquiv (i,w))) = iidDist P n
  htgt : outputMarginal ((flat (Nat.mul_pos hm hk)).prod (flat hj)) tgt = iidDist P n

noncomputable def cost (d : A → B × C → ℝ) (u : Fin n → B × C) (a : Fin n → A) :=
  expectDist (flat hn) (fun i => d (a i) (u i))

noncomputable def loss (d : A → B × C → ℝ)
    (x : Fin m → Fin n → B) (y : Fin j → Fin n → C)
    (T : Channel (Fin m × Fin j) (Fin n → A)) :=
  expectDist ((flat hm).prod (flat hj))
    (fun p => expectDist (T p) (cost hn d (zip (x p.1) (y p.2))))

noncomputable def Supply.dist (S : Supply P B C n hm hk hj) (d : A → B × C → ℝ) :=
  loss hn (Nat.mul_pos hm hk) hj d S.x S.y (fun p => S.src p.1)

noncomputable def Supply.per (S : Supply P B C n hm hk hj) (d : A → B × C → ℝ) :=
  loss hn (Nat.mul_pos hm hk) hj d S.x S.y S.tgt

noncomputable def score (g : B × C → ℝ)
    (x : Fin m → Fin n → B) (y : Fin j → Fin n → C) :=
  expectDist ((flat hm).prod (flat hj)) (fun p =>
    expectDist (flat hn) (fun i => g (x p.1 i,y p.2 i)))

noncomputable def charge (W : Channel (B × C) A) (d : A → B × C → ℝ) (p : B × C) :=
  expectDist (W p) (fun a => d a p)

noncomputable def gap (W : Channel B A) (P : ProbDist A)
    (x : Fin (m*k) → Fin n → B) :=
  expectDist (flat hk) (fun w => tvDistance (iidDist P n)
    (codebookMixture hm (iidChannel W n) (subCodebook x w)))

lemma ideal (W : Channel (B × C) A) (d : A → B × C → ℝ)
    (x : Fin m → Fin n → B) (y : Fin j → Fin n → C) :
    loss hn hm hj d x y (fun p => iidChannel W n (zip (x p.1) (y p.2))) =
      score hn hm hj (charge W d) x y := by
  unfold loss score
  congr 1
  funext p
  exact avg_iid hn W (zip (x p.1) (y p.2)) (fun i a => d a (x p.1 i,y p.2 i))

lemma src_repair (W : Channel (Fin (m*k)) A) (Q : ProbDist A)
    (f : Fin (m*k) × Fin j → A → ℝ) {H : ℝ} (hf : ∀ p a,0 ≤ f p a)
    (hH : ∀ p a,f p a ≤ H) :
    ∃ W' : Channel (Fin (m*k)) A,
      (∀ w, outputMarginal (flat hm) (fun i => W' (finProdFinEquiv (i,w))) = Q) ∧
      expectDist ((flat (Nat.mul_pos hm hk)).prod (flat hj))
        (fun p => expectDist (W' p.1) (f p)) ≤
      expectDist ((flat (Nat.mul_pos hm hk)).prod (flat hj))
        (fun p => expectDist (W p.1) (f p)) +
      H*expectDist (flat hk) (fun w => tvDistance Q
        (outputMarginal (flat hm) (fun i => W (finProdFinEquiv (i,w))))) := by
  let V := fun w : Fin k => fun i : Fin m => W (finProdFinEquiv (i,w))
  choose T ht he using fun w => repair (flat hm) (V w) Q
  let T' := fun i : Fin (m*k) => T (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1
  have heq : ∀ i w,T' (finProdFinEquiv (i,w)) = T w i := by
    intro i w; simp only [T',Equiv.symm_apply_apply]
  refine ⟨T',fun w => by simp_rw [heq];exact ht w,?_⟩
  rw [exp_prod,exp_prod,avg_prod hm hk,avg_prod hm hk,← exp_mul,← exp_add]
  refine exp_le (flat hk) fun w => ?_
  dsimp only
  simp_rw [heq]
  rw [tvDistance_comm Q]
  have hh := he w (fun i a => expectDist (flat hj)
    (fun z => f (finProdFinEquiv (i,w),z) a)) H
    (fun i a => exp_nn _ fun z => hf _ _) (fun i a => exp_mono _ fun z => hH _ _)
  have hswap : ∀ (R : Channel (Fin m) A) i,expectDist (R i)
      (fun a => expectDist (flat hj) (fun z => f (finProdFinEquiv (i,w),z) a)) =
      expectDist (flat hj) (fun z => expectDist (R i) (f (finProdFinEquiv (i,w),z))) :=
    fun R i => exp_comm _ _ (fun a z => f (finProdFinEquiv (i,w),z) a)
  simp_rw [hswap (T w),hswap (V w)] at hh
  exact hh

lemma Layers.fixed (d : A → B × C → ℝ)
    (x : Fin (m*k) → Fin n → B) (y : Fin j → Fin n → C)
    {H : ℝ} (hH : 0 ≤ H) (hd : ∀ a p,0 ≤ d a p) (hb : ∀ a p,d a p ≤ H) :
    ∃ S : Supply P B C n hm hk hj,
      Supply.dist hn hm hk hj S d ≤
        score hn (Nat.mul_pos hm hk) hj (charge (fun p => L.X p.1) d) x y +
          H*gap hm hk L.X P x ∧
      Supply.per hn hm hk hj S d ≤
        score hn (Nat.mul_pos hm hk) hj (charge L.Z d) x y +
          H*(tvDistance (codebookMixture hj (iidChannel L.W n) y) (iidDist (outputMarginal L.v L.W) n)+
            tvDistance (codebookMixture (Nat.mul_pos hm hk) (iidChannel L.Y n) x) (iidDist P n)) := by
  let f := fun p : Fin (m*k) × Fin j => cost hn d (zip (x p.1) (y p.2))
  have h0 : ∀ p a,0 ≤ f p a := fun _ _ => exp_nn _ fun _ => hd _ _
  have h1 : ∀ p a,f p a ≤ H := fun _ _ => exp_mono _ fun _ => hb _ _
  obtain ⟨src,hsrc,hdist⟩ := src_repair hm hk hj (fun i => iidChannel L.X n (x i))
    (iidDist P n) f h0 h1
  obtain ⟨tgt,htgt,hper⟩ := repair ((flat (Nat.mul_pos hm hk)).prod (flat hj))
    (fun p => iidChannel L.Z n (zip (x p.1) (y p.2))) (iidDist P n)
  refine ⟨⟨x,y,src,tgt,hsrc,htgt⟩,?_,?_⟩
  · rw [← ideal]
    refine hdist.trans (add_le_add le_rfl (le_of_eq ?_))
    congr 1
    unfold gap
    congr 1
    funext w
    rw [← out_flat]
    rfl
  · rw [← ideal]
    exact (hper f H h0 h1).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (L.joint_target (Nat.mul_pos hm hk) hj x y) hH))

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness.BalancedChannel
