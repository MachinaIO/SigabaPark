import Definitions.Def_Foundations_MerkleOnlineVisits
/-! # A fixed-depth tape loop for online Merkle path assignment
The source packet carries the remaining pool and the path itself. Each
iteration consumes one pool row and extends the current prefix. A repeated
prefix keeps its old table row and receives a new chronological visit. -/
namespace Foundations.MerkleVisitLoop
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
open GGM GGMHM Cascade.RedLookup
abbrev W := List Bool
structure State where
  i : ℕ
  prefixWord : W
  path : List W
  pool : List W
  pk : W
  tab : W
def fields (s : State) := [unary s.i,encodeTuple s.path,encodeTuple s.pool,s.pk,s.tab,s.prefixWord]
def view (g : ℕ) (s : State) (j : Fin 42) : W :=
  match j.val with
  | 3 => unary s.i | 4 => encodeTuple s.path | 5 => encodeTuple s.pool | 6 => s.pk
  | 7 => s.tab | 8 => unary g | 9 => s.prefixWord | _ => []
def next (g : ℕ) (s : State) (v k : W) (p ks : List W) : State :=
  ⟨s.i+1,s.prefixWord++MultiTapeTM.frame v,p,ks,s.pk,
    s.tab++MultiTapeTM.frame (encE (s.prefixWord,if s.i=g then (true,s.pk) else (false,k)))⟩
def init (B g : ℕ) : Move (cap B) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <| (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <| (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 7 0 (by decide) (by decide) (by decide)).seq <| (Move.read 9 0 (by decide) (by decide) (by decide)).seq (Move.literal 8 (unary g))
def tick (B : ℕ) : Move (cap B) where
  block := Route.literal 3 [true]
  act s := Function.update s 3 (s 3++[true])
  ready _ := True
  law s _ := by simp [Route.literal,NumberKit.run_emitW,List.take_of_length_le (show [true].length≤cap B by simp [cap];omega)]
def one (B : ℕ) : Move (cap B) :=
  (Move.read 11 4 (by decide) (by decide) (by decide)).seq <| (Move.read 12 5 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 10 9).seq <| (Move.write 9 11 (by decide)).seq <| (Move.write 14 10 (by decide)).seq <|
  (Move.equal 3 8 13).seq <| (Move.choose 13
    ((Move.literal 15 [true]).seq <| (Move.write 14 15 (by decide)).seq <| (Move.copy 15 6).seq (Move.write 14 15 (by decide)))
    ((Move.literal 15 [false]).seq <| (Move.write 14 15 (by decide)).seq (Move.write 14 12 (by decide)))).seq <|
  (Move.write 7 14 (by decide)).seq <| (Move.clear 13).seq <| (Move.clear 12).seq (tick B)
def finish (B : ℕ) : Move (cap B) :=
  (Move.write 1 3 (by decide)).seq <| (Move.write 1 5 (by decide)).seq (Move.write 1 7 (by decide))
def output (s : State) := encodeTuple [unary s.i,encodeTuple s.pool,s.tab]
def loop (B : ℕ) : ℕ → Move (cap B)
  | 0 => finish B
  | d+1 => (one B).seq (loop B d)
def Fits (B : ℕ) (s : State) := ∀ w∈fields s,w.length≤B
theorem unaryEq (i g : ℕ) : unary i=unary g ↔ i=g :=
  ⟨fun h=>by simpa [unary] using congrArg List.length h,fun h=>h ▸ rfl⟩
theorem unaryNext (i : ℕ) : unary i++[true]=unary (i+1) := by simp [unary,List.replicate_succ']
end Foundations.MerkleVisitLoop
