import Definitions.Def_Foundations_HORSTPlantedLaw
import Definitions.Def_Foundations_HORSTForgeryDriver
/-! # Private HORST layout for challenge insertion
The index of the planted image is public to the reduction. Its sampler keeps
the dummy preimage private, computes the root from the modified image table,
and carries both tapes forward for subsequent adaptive signing. -/
namespace Foundations.HORSTPlantedLayout
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MerkleTree
open GeneralLamport.Native RSAHashWires RSAHashStages
open HORST (Index)
open HORSTPathMachine (leaves node)
abbrev W := List Bool

def grid : (d : ℕ) → List W → Index d → W
  | 0,xs,_ => xs.headD []
  | d+1,xs,i => grid d (if i 0 then xs.drop (2^d) else xs.take (2^d)) (Fin.tail i)

theorem flatten : ∀ d (xs : List W), xs.length=2^d → leaves d (grid d xs)=xs
  | 0,[],h => by simp at h
  | 0,x::xs,h => by
    have nil : xs=[] := by simpa using h
    simp [nil,leaves,grid]
  | d+1,xs,h => by
    simp only [leaves,grid,Fin.cons_zero,Fin.tail_cons,if_true,Bool.false_eq_true,if_false]
    have len : xs.length=2^d+2^d := by simpa [pow_succ,Nat.mul_two] using h
    rw [flatten d _ (by simp [len]),flatten d _ (by simp [len]),List.take_append_drop]

theorem member (d : ℕ) (xs : List W) (h : xs.length=2^d) (i : Index d) : grid d xs i∈xs := by
  induction d generalizing xs with
  | zero => cases xs with
            | nil => simp at h
            | cons x xs => simp [grid]
  | succ d ih =>
    have len : xs.length=2^d+2^d := by simpa [pow_succ,Nat.mul_two] using h
    cases e : i 0
    · simp only [grid,e,Bool.false_eq_true,if_false]
      exact List.mem_of_mem_take (ih _ (by simp [len]) _)
    · simp only [grid,e,if_true]
      exact List.mem_of_mem_drop (ih _ (by simp [len]) _)

def pub (a : Config) : Expr := .payload (RedTable.width a) (.drop (2*(Signature.paramsWord a.q).length+1) (.reg 0))
def args (a : Config) (pw key : W) := tuple [HORSTPlantedTree.packet a pw key,.literal key,.reg 1,pub a]
def limit (a : Config) (pw key : W) := 16*(RedTable.width a+pw.length+key.length+1)
theorem prepared (a : Config) (pw key priv images : W) (hs : priv.length=RedTable.width a)
    (hp : images.length=RedTable.width a) :
    (route (HORSTPlantedTree.layout a) (args a pw key)).M.run
      (RedHandler.state (encodeTuple [Signature.paramsWord a.q,images]) priv [])=
      PMF.pure (encodeTuple [encodeTuple [pw,key,images],key,priv,images]) := by
  rw [RedHandler.state,route_run _ _ _ (by simp [HORSTPlantedTree.layout,PRFMAC.length_two,hs,hp];omega)]
  have drop : (encodeTuple [Signature.paramsWord a.q,images]).drop (2*(Signature.paramsWord a.q).length+1)=MultiTapeTM.frame images := by
    rw [encodeTuple_cons,encodeTuple_single,←length_frame,List.drop_left]
  have eq:=payload_frame images []
  simp only [List.append_nil] at eq
  simp [args,HORSTPlantedTree.packet,pub,eval_tuple,eval,List.getD,drop,←hp,eq]

def images (a : Config) (j : Position.Idx a) (y : W) (t : Hybrid.Table a) :=
  (List.ofFn (a.f ∘ Hybrid.words a t)).set j.val y
def secrets (a : Config) (t : Hybrid.Table a) := List.ofFn (Hybrid.words a t)
noncomputable def init (a : Config) (j : Position.Idx a) (q : Params) (k b : ℕ) (src key : W) (H : Machine) :=
  let pw:=adsPw (HORSTPublicTree.params q) b
  (RedPlant.machine a j).M.andThenLin ((route (HORSTPlantedTree.layout a) (args a pw key)).M.andThenLin
    (Carry.onFirst (RevocationTree.Call.single (HORSTPublicTree.rootM q k b key.length src H)) (limit a pw key)))
def state (a : Config) (j : Position.Idx a) (q : Params) (key : W) (f : W → W) (y : W) (t : Hybrid.Table a) :=
  encodeTuple [HORST.tree (node f) q.depth (grid q.depth (images a j y t)),key,
    encodeTuple (secrets a t),encodeTuple (images a j y t)]

theorem imageWidth (a : Config) (j : Position.Idx a) (y : W) (t : Hybrid.Table a) (hy : y.length=a.p.outLen) :
    ∀ z∈images a j y t,z.length=a.p.outLen := by
  intro z hz
  rcases List.mem_or_eq_of_mem_set hz with h|h
  · obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact a.images _ (PRF.funWord_length _)
  · simpa [h] using hy

end Foundations.HORSTPlantedLayout
