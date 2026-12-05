import Definitions.Def_Foundations_MerkleFreshEdge
import Definitions.Def_Foundations_MerkleForgeryWire
import Definitions.Def_Foundations_HORSTManyPaths

/-! # Batched native extraction from a Merkle certificate path
Each request compares a candidate against the runtime table. After the
lookup loop the terminal machine combines presence bits with the unmodified
certificates and emits the first fresh one. -/
namespace Foundations.MerkleFreshBatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange GGMHM
open MerkleIssuedTape (W addr rows table)
open Cascade.RedLookup

def layout (B : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.write 1 3 (by decide)).seq <| (Move.write 1 0 (by decide)).seq (Move.write 1 4 (by decide))

theorem arrange (L : ℕ) (a f : W) (rs : List W)
    (ha : a.length≤L) (hf : f.length≤L) (hr : (encodeTuple rs).length≤L) :
    (router (layout L).block).run (encodeTuple (a::f::rs))=PMF.pure (encodeTuple [a,encodeTuple rs,f]) := by
  rw [run_move] <;> simp [layout,Move.seq,Move.read,Move.write,inputStore,encodeTuple_cons,
    encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

abbrev Edge := List W × W × W
abbrev Path := List (Edge × W)
def payloads (xs : Path) := xs.map Prod.snd
def req (t : GGM.VTable) (z : Edge × W) := encodeTuple [addr z.1,tableWord t]
def answer (rs : List Edge) (z : Edge × W) := resultWord (if z.1∈rs then some (true,[]) else none)
def calls (rs : List Edge) (xs : Path) := xs.map (req (table rs))
def data (rs : List Edge) (xs : Path) := xs.map fun z => (z.2,answer rs z)
noncomputable def machine (Be n B L F d : ℕ) :=
  RevocationTree.Batch.machine (lookupM Be n B)
    ((router (layout L).block).andThenLin (MerkleFreshEdge.finalM L d (8*L+4))) F d 2

theorem run (Be n B L F : ℕ) (rs : List Edge) (xs : Path) (f : W)
    (hc : rs.length≤n) (he : ∀ e∈table rs,EntOK Be e)
    (query : ∀ z∈xs,(req (table rs) z).length≤B)
    (fit : ∀ z∈xs,z.2.length≤L ∧ (answer rs z).length≤L)
    (ha : (encodeTuple (payloads xs)).length≤L) (hf : f.length≤L)
    (hr : (encodeTuple (xs.map (answer rs))).length≤L)
    (t : (lookupM Be n B).time≤F) (budget : ∀ v∈calls rs xs++[encodeTuple (payloads xs),f],v.length≤F) :
    (machine Be n B L F xs.length).run (encodeTuple (calls rs xs++[encodeTuple (payloads xs),f])) =
      PMF.pure (MerkleFreshEdge.select f (data rs xs)) := by
  let M:=lookupM Be n B
  have all : RevocationTree.Batch.allCalls M (calls rs xs)=PMF.pure (xs.map (answer rs)) := by
    unfold calls
    apply HORSTManyPaths.batch_pure
    apply List.forall₂_iff_get.mpr
    constructor
    · simp
    · intro i hi hj
      have h:=xs.getElem_mem (by simpa using hi : i<xs.length)
      simp only [List.get_eq_getElem,List.getElem_map]
      exact run_lookupM Be n B _ _ (by simpa [MerkleIssuedTape.table] using hc) he (query _ h) |>.trans
        (congrArg (fun v => PMF.pure (resultWord v)) (MerkleIssuedTape.lookup ..))
  have len : (calls rs xs).length=xs.length := by simp [calls]
  have bat:=RevocationTree.Batch.run_machine M ((router (layout L).block).andThenLin (MerkleFreshEdge.finalM L xs.length (8*L+4))) F
    (calls rs xs) [encodeTuple (payloads xs),f] t budget
  rw [len,all,PMF.pure_bind] at bat
  apply bat.trans
  simp only [List.cons_append,List.nil_append]
  rw [Machine.run_andThenLin,arrange _ _ _ _ ha hf hr,PMF.pure_bind]
  have eq1 : (data rs xs).map Prod.fst=payloads xs := by simp [data,payloads,Function.comp_def]
  have eq2 : (data rs xs).map Prod.snd=xs.map (answer rs) := by simp [data,Function.comp_def]
  have h:=MerkleFreshEdge.selected L (8*L+4) f (data rs xs) (by
    intro z hz;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hz;exact fit s hs) (by
    rw [eq1,eq2];simp [GGM.length_encodeTuple'] at ha hr ⊢;omega)
  rw [eq1,eq2,show (data rs xs).length=xs.length by simp [data]] at h
  exact h

end Foundations.MerkleFreshBatch
