import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeAssemble

/-! Restrict the source and add zero padding. Candidate lists may include
irrelevant messages, so no exact comparison against a real error rate is used. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
open Decode Finset Pass
open scoped Classical

variable {p r : ℝ} {n k m N a L d : ℕ} {G : Inner a m}

def slots (h : m*N ≤ n) : Fin N × Fin m ↪ Fin n :=
  finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (by rwa [Nat.mul_comm]))

def padded (h : m*N ≤ n) (z : Received m N) : Bits n :=
  Function.extend (slots h) (fun x => z x.1 x.2) (fun _ => 0)

def splitBlocks (h : m*N ≤ n) (y : Bits n) : Received m N :=
  fun i j => y (slots h (i,j))

lemma unpack_pad (h : m*N ≤ n) (z : Received m N) :
    splitBlocks h (padded h z) = z := by
  funext i j
  unfold splitBlocks padded
  rw [(slots h).injective.extend_apply]

lemma mismatch (x y : Bits n) :
    hammingDistVec x y = ∑ i, if x i ≠ y i then 1 else 0 := by
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one,hammingDistVec]

lemma pad_cost (h : m*N ≤ n) (y : Bits n) (z : Received m N) :
    ∑ i, hammingDistVec (splitBlocks h y i) (z i) ≤ hammingDistVec y (padded h z) := by
  let f (i : Fin n) : ℕ := if y i ≠ padded h z i then 1 else 0
  have hh := sum_le_sum_of_subset_of_nonneg (f:=f)
    (subset_univ (univ.map (slots h))) (fun _ _ _ => Nat.zero_le _)
  rw [sum_map,Fintype.sum_prod_type] at hh
  rw [mismatch]
  refine le_trans (sum_le_sum fun i _ => ?_) hh
  rw [mismatch]
  exact sum_le_sum fun j _ => le_of_eq (by
    unfold f splitBlocks padded
    rw [(slots h).injective.extend_apply])

structure Binary (p : ℝ) (k n L : ℕ) where
  encode : Bits k → Bits n
  inj : Function.Injective encode
  run : Bits n → Finset (Bits k)
  bound : ∀ y, (run y).card ≤ L
  hit : ∀ x y, (hammingDistVec y (encode x):ℝ) ≤ p*n → x ∈ run y

theorem restrict {C : Type} (T : Tree G r d N L C) (hG : Function.Injective G)
    (e : Bits k ↪ C) (h : m*N ≤ n) (hr : p*n ≤ r*m*N) :
    Nonempty (Binary p k n L) := by
  let Z (x : Bits k) (i : Fin N) := Nested.showBits (G (T.encode (e x) i))
  refine ⟨fun x => padded h (Z x),?_,
    fun y => (T.decode (splitBlocks h y)).image (Function.invFun e),
    fun y => card_image_le.trans (T.bound _),?_⟩
  · intro x x' he
    have hh : Z x = Z x' := by
      simpa only [unpack_pad] using congrArg (splitBlocks h) he
    refine e.injective (T.inj (funext fun i => hG ?_))
    simpa only [Z,Nested.output_id] using congrArg Nested.readBits (congrFun hh i)
  · intro x y hy
    refine mem_image.mpr ⟨e x,T.true_mem _ _ ?_,Function.leftInverse_invFun e.injective x⟩
    have hh := Nat.cast_le.mpr (pad_cost h y (Z x)) |>.trans (hy.trans hr)
    simpa only [Close,Z,Nat.cast_sum] using hh

theorem exact_code {K : ℕ} (hT : Built G r d N (2^K) L) (hG : Function.Injective G)
    (hk : k ≤ K) (h : m*N ≤ n) (hr : p*n ≤ r*m*N) :
    Nonempty (Binary p k n L) := by
  obtain ⟨C,fc,hc,⟨T⟩⟩ := hT
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Bits k) ≤ Fintype.card C by
      simp only [Bits,Fintype.card_fun,Fintype.card_fin,hc]
      exact Nat.pow_le_pow_right (by decide) hk)
  exact restrict T hG e h hr

open Lean in
run_cmd do
  for n in #[``slots, ``padded, ``splitBlocks, ``unpack_pad, ``mismatch,
      ``pad_cost, ``Binary, ``restrict, ``exact_code] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Build
end
