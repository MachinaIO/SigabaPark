import Definitions.Def_Foundations_GaloisConcreteEncoding

/-! Tie the byte-serial tape program to the field digest on typed inputs,
including empty data, a short final block, and the two byte counts. -/
namespace Foundations.GaloisSerializedDigest
open Cslib SigabaNeo GaloisLengths GaloisBlockQueries GaloisConcreteEncoding GaloisPolynomial
open GaloisConcreteField GaloisBlockEvaluation GaloisByteTape

def byteWord (b : GaloisLengths.Byte) := List.ofFn (bigEndian 8 b)
def bytes (xs : List GaloisLengths.Byte) := xs.flatMap byteWord
def groups (xs : List GaloisLengths.Byte) := List.ofFn (fun i : Fin (count xs.length) =>
  fun j : Fin 16 => xs[i.val*16+j.val]?.getD 0)
def words (xs : List GaloisLengths.Byte) := (groups xs).map (fun b => PRF.funWord (blockBits b))

theorem bytes_len (xs : List GaloisLengths.Byte) : (bytes xs).length=8*xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp [bytes,byteWord] at *; omega

theorem flat_groups (xs : List GaloisLengths.Byte) :
    ((groups xs).map List.ofFn).flatten = xs ++ List.replicate (count xs.length*16-xs.length) 0 := by
  have he := List.ofFn_mul (m:=count xs.length) (n:=16) (fun i => xs[i.val]?.getD 0)
  simp only [groups,List.map_ofFn,Function.comp_def,← he]
  apply List.ext_getElem
  · simp [count]; omega
  · intro i hi hj
    simp only [List.getElem_ofFn]
    by_cases h : i<xs.length
    · simp [h]
    · simp [h,List.getElem_append_right, Nat.le_of_not_gt h]

theorem pad_bits (n : ℕ) : bytes (List.replicate n 0) = List.replicate (8*n) false := by
  have bz : byteWord 0 = List.replicate 8 false := by decide
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,bytes,List.flatMap_cons,bz,← bytes,ih,← List.replicate_add]
    congr 1; omega

theorem block_bytes (x : Block) : PRF.funWord (blockBits x) = bytes (List.ofFn x) := by
  rw [block_word]
  simp [bytes,List.flatMap_def,byteWord,Function.comp_def]

theorem serialized (xs : List GaloisLengths.Byte) : (words xs).flatten = bytes xs ++ padding xs.length := by
  have hx : ∀ ys : List Block,
      ((ys.map (fun b => PRF.funWord (blockBits b))).flatten) = bytes ((ys.map List.ofFn).flatten) := by
    intro ys
    induction ys with
    | nil => rfl
    | cons b bs ih => simp only [List.map_cons,List.flatten_cons,bytes,List.flatMap_append]; rw [block_bytes]; exact congrArg _ ih
  rw [words,hx,flat_groups,bytes,List.flatMap_append,← bytes,← bytes,pad_bits,padding]
  congr 2
  unfold count
  omega

def allWords (x : Input) :=
  words x.ad ++ words x.ct ++ [PRF.funWord (lengthBits (lengths x))]
theorem all_len (x : Input) : (allWords x).length=total x.ad.length x.ct.length := by
  simp [allWords,words,groups,total,Nat.add_assoc]
theorem widths (x : Input) : ∀ u ∈ allWords x, u.length=128 := by
  intro u hu
  simp only [allWords,List.mem_append,List.mem_singleton,words,List.mem_map] at hu
  rcases hu with (⟨_,_,rfl⟩|⟨_,_,rfl⟩)|rfl <;> exact PRF.funWord_length _
theorem flat (x : Input) : (allWords x).flatten=raw x.ad.length x.ct.length (bytes x.ad) (bytes x.ct) := by
  simp [allWords,serialized,length_word,lengths,raw,List.append_assoc]
theorem unchunk (ws : List (List Bool)) (hw : ∀ u ∈ ws, u.length=128) :
    chunks ws.length ws.flatten=ws := by
  induction ws with
  | nil => rfl
  | cons u us ih =>
    have hu := hw u (by simp)
    simp only [List.length_cons,List.flatten_cons,chunks]
    rw [← hu,List.take_left,List.drop_left,ih (fun x hx => hw x (by simp [hx]))]

theorem decoded (x : Input) : (allWords x).map decode =
    body block.toEmbedding x ++ [lengthBlock (lengths x)] := by
  have h (ys : List GaloisLengths.Byte) : (words ys).map decode=padded block.toEmbedding ys := by
    simp only [words,groups,padded,List.map_map,List.map_ofFn,Function.comp_def,PRF.funWord,decode_word]
    rfl
  simp only [allWords,List.map_append,h,body,List.map_cons,List.map_nil,PRF.funWord,decode_word]
  rfl

theorem append_series (k : R) (xs : List (List Bool)) (b : List Bool) :
    series k (xs++[b]) = series k xs*k + decode b*k := by
  induction xs with
  | nil => simp [series]
  | cons a as ih => simp [series,ih,pow_succ]; ring

theorem sum_fold (k : R) (xs : List (List Bool)) :
    series k xs = k * ((xs.map decode).foldl (fun y a => y*k+a) 0) := by
  induction xs using List.reverseRecOn with
  | nil => simp [series]
  | append_singleton xs b ih => rw [append_series,ih]; simp [List.foldl_append]; ring

theorem machine_digest (key : BitString 128) (x : Input) :
    ((GaloisByteTape.machine 128 x.ad.length x.ct.length).run
      (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct])).map decode =
        PMF.pure (digest block.toEmbedding lengthBlock.toEmbedding (bits.symm key) x) := by
  have law := GaloisByteTape.law _ _ _ _ _ (PRF.funWord_length key) (bytes_len x.ad) (bytes_len x.ct)
  rw [PRF.funWord_length key] at law
  rw [law]
  simp only [PMF.pure_map]
  rw [← flat,← all_len,unchunk _ (widths x),decoded_fold _ _ _ (List.length_replicate ..) (widths x)]
  rw [show decode (List.replicate 128 false)=0 from GaloisBinary.eval_zeros theta 128,zero_mul,zero_add,
    sum_fold,decoded,digest,GaloisDigest.horner]
  simp only [PRF.funWord,decode_word,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl

end Foundations.GaloisSerializedDigest
