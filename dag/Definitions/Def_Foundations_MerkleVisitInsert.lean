import Definitions.Def_Foundations_MerkleVisitTable
import Definitions.Def_Foundations_TDFExchange_Routing
import Definitions.Def_Foundations_CramerShoup_Answer
import Definitions.Def_Foundations_Impl_GGM_HMain
/-! # Appending a chronological key assignment to the Merkle visit tape
The runtime visit counter selects between a sampled local key pair and the
challenger's public key. Repeated addresses are appended as in the path game;
the lookup machine reads their earliest occurrence. -/
namespace Foundations.MerkleVisitInsert
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
open MerkleVisitTable GGM GGMHM Cascade.RedLookup
abbrev W := List Bool
def appendP (B g : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <| (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <| (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <| (Move.read 8 0 (by decide) (by decide) (by decide)).seq <|
  (Move.literal 9 (unary g)).seq <| (Move.equal 3 9 10).seq <| (Move.write 11 4 (by decide)).seq <|
  (Move.choose 10
    ((Move.literal 13 [true]).seq <| (Move.write 11 13 (by decide)).seq (Move.write 11 7 (by decide)))
    ((Move.literal 13 [false]).seq <| (Move.write 11 13 (by decide)).seq <|
     (Move.write 12 5 (by decide)).seq <| (Move.write 12 6 (by decide)).seq (Move.write 11 12 (by decide)))).seq <|
  (Move.write 8 11 (by decide)).seq (Move.copy 1 8)

theorem raw (B g i : ℕ) (pk sk ch addr tab : W)
    (guess : g≤B) (fit : ∀ v∈[unary i,addr,pk,sk,ch,tab],v.length≤B) :
    (router (appendP B g).block).run (encodeTuple [unary i,addr,pk,sk,ch,tab])=
      PMF.pure (tab++MultiTapeTM.frame (encE (addr,if i=g then (true,ch) else (false,encodeTuple [pk,sk])))) := by
  have h0:=fit (unary i) (by simp);have h1:=fit addr (by simp);have h2:=fit pk (by simp)
  have h3:=fit sk (by simp);have h4:=fit ch (by simp);have h5:=fit tab (by simp)
  have eq : unary i=unary g ↔ i=g := ⟨fun h => by simpa [unary] using congrArg List.length h,fun h=>h ▸ rfl⟩
  have gw : (unary g).length≤B := by simpa [unary] using guess
  by_cases same : i=g <;> rw [run_move] <;> simp [appendP,Move.seq,Move.read,Move.write,Move.copy,Move.literal,Move.equal,
    Move.choose,encE,eq,same,hd,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega

theorem insertion (B g : ℕ) (pool : ℕ → W × W) (pk : W) (seen : MerkleSlotSimulation.Visits W) (v : List W)
    (guess : g≤B) (fit : ∀ z∈[unary seen.length,encodeTuple v,(pool seen.length).1,(pool seen.length).2,pk,
      tableWord (rows pool pk g 0 seen)],z.length≤B) :
    (router (appendP B g).block).run (encodeTuple [unary seen.length,encodeTuple v,(pool seen.length).1,
      (pool seen.length).2,pk,tableWord (rows pool pk g 0 seen)])=
      PMF.pure (tableWord (rows pool pk g 0 (seen++[v]))) := by
  rw [raw _ _ _ _ _ _ _ _ guess fit,MerkleVisitTable.append]
  simp [tableWord,rows,payload,GGMHM.encodeTuple_append',encodeTuple_single]
end Foundations.MerkleVisitInsert
