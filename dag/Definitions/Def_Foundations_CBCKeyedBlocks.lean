import Definitions.Def_Foundations_PolyKeyedRelay
import Definitions.Def_Foundations_ECBCSharp

/-! # An injective raw-word interface for zero-IV CBC, including empty input -/
namespace Foundations.CBCKeyedBlocks
open SigabaNeo Cslib Crypto PrefixCBCExpansion CBCFreshSchedule CBCFreshCollision HashComposeMachineView
open WordHashEncoder (Domain)

def lengths (n L : ℕ) := (Finset.range (L+1)).image (fun j => n*j)

theorem info {n L : ℕ} (hn : 0<n) (q : Domain (lengths n L)) :
    let xs := ANSIRawMachine.chunk n hn q.val
    xs.flatten=q.val ∧ (∀ x ∈ xs,x.length=n) ∧ xs.length ≤ L := by
  obtain ⟨j,mem,eq⟩ := Finset.mem_image.mp q.property
  have hj : j ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp mem)
  obtain ⟨flat,width,count⟩ := ANSIRawMachine.chunks n hn q.val ⟨j,eq.symm⟩
  exact ⟨flat,width,by rw [count,←eq,Nat.mul_div_cancel_left _ hn];exact hj⟩

def input {n L : ℕ} (hn : 0<n) (q : Domain (lengths n L)) : Input n L :=
  let xs := ANSIRawMachine.chunk n hn q.val
  ⟨⟨xs.length,Nat.lt_succ_of_le (info hn q).2.2⟩, fun i => PRF.wordFun n (xs.get i)⟩

theorem block_list {n L : ℕ} (hn : 0<n) (q : Domain (lengths n L)) :
    blocks (input hn q) = (ANSIRawMachine.chunk n hn q.val).map (PRF.wordFun n) := by
  simp [blocks,input,List.ofFn_getElem_eq_map]

theorem flatten {n L : ℕ} (hn : 0<n) (q : Domain (lengths n L)) :
    (blocks (input hn q)).flatMap PRF.funWord=q.val := by
  rw [block_list,List.flatMap_def,List.map_map]
  apply Eq.trans _ (info hn q).1
  congr 1
  conv_rhs => rw [←List.map_id (ANSIRawMachine.chunk n hn q.val)]
  apply List.map_congr_left
  intro x hx
  change PRF.funWord (PRF.wordFun n x)=x
  have hi := (info hn q).2.1 x hx
  rw [←hi,PRF.funWord_wordFun]

def embed {n L : ℕ} (hn : 0<n) : Domain (lengths n L) ↪ Input n L :=
  ⟨input hn,fun {a b} eq => Subtype.ext (by
    have z := congrArg (fun v : Input n L => (blocks v).flatMap PRF.funWord) eq
    simpa only [flatten] using z)⟩

theorem digest (n : ℕ) (g : Block n → Block n) (s : Block n) (xs : List (Block n)) :
    CBCTagTape.digest (fun z => PRF.funWord (g (PRF.wordFun n z))) (PRF.funWord s)
        (xs.map PRF.funWord) = PRF.funWord (cbcMacBlocks g s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,CBCTagTape.digest,List.foldl_cons,IndexedParityTape.xor,PRF.wordFun_funWord,
      cbcMacBlocks_cons]
    rw [add_comm x s]
    exact ih _

def family {K : Type} {n L : ℕ} (hn : 0<n) (block : K → Block n → Block n)
    (k : K) (q : Domain (lengths n L)) : Relay.WordLe n :=
  ⟨PRF.funWord (tag (block k) (input hn q)),(PRF.funWord_length _).le⟩

end Foundations.CBCKeyedBlocks
