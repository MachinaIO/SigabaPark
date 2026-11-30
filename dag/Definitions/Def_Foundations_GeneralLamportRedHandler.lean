import Definitions.Def_Foundations_GeneralLamportRedLength

/-! Stateful, bounded signing handler shared by the table and planted-image
experiments. A one-bit prefix on the saved signed message distinguishes an
unused log from a log containing the empty message. -/
namespace Foundations.GeneralLamport.Native.RedHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP
open Yao.PrepWriter Cascade.PacketRoute ShamirRoot
abbrev W := List Bool

def state (pk xs log : W) := encodeTuple [pk,xs,log]
def active (a : Config) (q log : W) : Bool := decide (Signature.IsMsg a.q q ∧ log=[])
def safe (a : Config) (q log : W) := if active a q log then q else a.m0
def saved (q log : W) (b : Bool) := if b then true::q else log
def send (j : Option ℕ) (bs : W) (b : Bool) := b && !(j.any (fun i => hd (bs.drop i)))
def admitted (yes no : Writer) := test 1 0 (blank 5 yes no) no
def permits (j : Option ℕ) := match j with
  | none => test 6 0 (lit [true]) (lit [false])
  | some i => test 6 0 (test 1 i (lit [false]) (lit [true])) (lit [false])

noncomputable def openState (L : ℕ) (a : Config) := route L [1,2] (cat (tuple [QueryLength.writer 1 (QueryLength.bits a),field L 1]) (field L 2))

theorem openState_run (L : ℕ) (a : Config) (q es : W) 
    (hl : (encodeTuple [q,es]).length≤L) :
    (openState L a).M.run (encodeTuple [q,es])=PMF.pure (encodeTuple [[decide (Signature.IsMsg a.q q)],q]++es) := by
  rw [openState,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hl]
  have h0 : (q).length≤L := (field_len _ _ (by simp : (q)∈[q,es])).trans hl
  have h1 : (es).length≤L := (field_len _ _ (by simp : (es)∈[q,es])).trans hl
  simp [cat,value_tuple,QueryLength.writer,QueryLength.bit,field,slice,env,port,ld,updApp,List.take_of_length_le,h0,h1]

noncomputable def prepare (L : ℕ) (a : Config) := route L [1,2,3,4,5] (tuple [admitted (field L 2) (lit a.m0),field L 2,field L 3,field L 4,field L 5,admitted (lit [true]) (lit [false])])

theorem prepare_run (L : ℕ) (a : Config) (q pk xs log : W) 
    (hl : (encodeTuple [[decide (Signature.IsMsg a.q q)],q,pk,xs,log]).length≤L) :
    (prepare L a).M.run (encodeTuple [[decide (Signature.IsMsg a.q q)],q,pk,xs,log])=PMF.pure (encodeTuple [safe a q log,q,pk,xs,log,[active a q log]]) := by
  rw [prepare,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hl]
  have h0 : ([decide (Signature.IsMsg a.q q)]).length≤L := (field_len _ _ (by simp : ([decide (Signature.IsMsg a.q q)])∈[[decide (Signature.IsMsg a.q q)],q,pk,xs,log])).trans hl
  have h1 : (q).length≤L := (field_len _ _ (by simp : (q)∈[[decide (Signature.IsMsg a.q q)],q,pk,xs,log])).trans hl
  have h2 : (pk).length≤L := (field_len _ _ (by simp : (pk)∈[[decide (Signature.IsMsg a.q q)],q,pk,xs,log])).trans hl
  have h3 : (xs).length≤L := (field_len _ _ (by simp : (xs)∈[[decide (Signature.IsMsg a.q q)],q,pk,xs,log])).trans hl
  have h4 : (log).length≤L := (field_len _ _ (by simp : (log)∈[[decide (Signature.IsMsg a.q q)],q,pk,xs,log])).trans hl
  by_cases hm : Signature.IsMsg a.q q <;> by_cases hz : log=[] <;> simp_all [admitted,value_tuple,blank,test,lit,field,slice,env,port,ld,updApp,List.take_of_length_le,active,safe]

noncomputable def choose (L : ℕ) (j : Option ℕ) := route L [1,2,3,4,5,6] (tuple [tuple [field L 1,field L 4],tuple [field L 3,field L 4,test 6 0 (cat (lit [true]) (field L 2)) (field L 5)],permits j])

theorem choose_run (L : ℕ) (j : Option ℕ) (bs q pk xs log : W) (b : Bool) 
    (hl : (encodeTuple [bs,q,pk,xs,log,[b]]).length≤L) :
    (choose L j).M.run (encodeTuple [bs,q,pk,xs,log,[b]])=PMF.pure (encodeTuple [encodeTuple [bs,xs],state pk xs (saved q log b),[send j bs b]]) := by
  rw [choose,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hl]
  have h0 : (bs).length≤L := (field_len _ _ (by simp : (bs)∈[bs,q,pk,xs,log,[b]])).trans hl
  have h1 : (q).length≤L := (field_len _ _ (by simp : (q)∈[bs,q,pk,xs,log,[b]])).trans hl
  have h2 : (pk).length≤L := (field_len _ _ (by simp : (pk)∈[bs,q,pk,xs,log,[b]])).trans hl
  have h3 : (xs).length≤L := (field_len _ _ (by simp : (xs)∈[bs,q,pk,xs,log,[b]])).trans hl
  have h4 : (log).length≤L := (field_len _ _ (by simp : (log)∈[bs,q,pk,xs,log,[b]])).trans hl
  have h5 : ([b]).length≤L := (field_len _ _ (by simp : ([b])∈[bs,q,pk,xs,log,[b]])).trans hl
  cases j <;> cases b <;> simp_all [value_tuple,permits,saved,send,state,test,cat,lit,field,slice,env,port,ld,updApp,List.take_of_length_le,Bool.not_eq_true']; split <;> simp_all

noncomputable def finish (L : ℕ)  := route L [1,2,3] (cat (test 3 0 (field L 1) (framed (lit []))) (framed (field L 2)))

theorem finish_run (L : ℕ) (sig es : W) (b : Bool) 
    (hl : (encodeTuple [encodeTuple [sig],es,[b]]).length≤L) :
    (finish L ).M.run (encodeTuple [encodeTuple [sig],es,[b]])=PMF.pure (encodeTuple [if b then sig else [],es]) := by
  rw [finish,route_run _ _ _ _ (by unfold Reserved;decide) (by decide) (by decide) rfl hl]
  have h0 : (encodeTuple [sig]).length≤L := (field_len _ _ (by simp : (encodeTuple [sig])∈[encodeTuple [sig],es,[b]])).trans hl
  have h1 : (es).length≤L := (field_len _ _ (by simp : (es)∈[encodeTuple [sig],es,[b]])).trans hl
  have h2 : ([b]).length≤L := (field_len _ _ (by simp : ([b])∈[encodeTuple [sig],es,[b]])).trans hl
  cases b <;> simp_all [test,cat,framed,lit,field,slice,env,port,ld,updApp,List.take_of_length_le,encodeTuple_cons,encodeTuple_nil]

noncomputable def enc (a : Config) : Stage := ⟨a.E,a.E.cost,le_rfl⟩
noncomputable def pick (a : Config) : Stage :=
  ⟨selector a.p.outLen a.ids.length,selectorCost a.p.outLen a.ids.length,selector_cost ..⟩
noncomputable def handler (L : ℕ) (a : Config) (j : Option ℕ) :=
  seq (openState L a) (seq (prepare L a) (seq (first L (enc a))
    (seq (choose L j) (seq (first L (pick a)) (finish L)))))
end Foundations.GeneralLamport.Native.RedHandler
