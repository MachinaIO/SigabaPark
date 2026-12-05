import Definitions.Def_Foundations_CramerShoup_RedAnswerRange

/-! # Replay rejection and the local or forwarded decryption request -/
namespace Foundations.CSM.DecDispatch
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath QueryState
variable (C : CramerShoup.Comp)

def code : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,fieldAt 5 4 0,fieldAt 6 3 0,fieldAt 7 3 1,
   fieldAt 8 7 0,fieldAt 9 7 1,fieldAt 10 8 2,fieldAt 11 6 0,.put 12 [],.put 13 [true],
   .select 14 6 12 12 13,.select 15 10 9 13 12,.select 16 10 12 12 15,
   .select 17 16 12 5 12,.select 18 16 12 14 12,.select 19 18 12 12 11,
   .tuple 1 [19,18,17,8]]

def pick (a b yes no : Word) : Word := if a = b then yes else no

def result (n : ℕ) (x : Word) :=
  let pair := Access.get n 0 x
  let a := Access.get n 0 (Access.get n 1 x)
  let flag := Access.get n 0 pair
  let base := Access.get n 1 pair
  let st := Access.get n 0 base
  let q := Access.get n 1 base
  let seen := Access.get n 2 st
  let zero := ([] : Word).take n
  let one := [true].take n
  let matchTag := pick flag zero zero one
  let replay := pick seen zero zero (pick seen q one zero)
  let fallback := pick replay zero a zero
  let tag := pick replay zero matchTag zero
  Access.pack n [pick tag zero zero (Access.get n 0 flag),tag,fallback,st]

theorem execute (n : ℕ) (x : Word) : eval n code (inputStore 0 x) 1 = result n x := rfl


def seen (s : Data) (q : Word) : Bool := decide (s.replay ≠ [] ∧ s.replay = q)

def action (gate replay : Bool) : Word := if !replay && gate then [true] else []
def fallback (replay : Bool) (a : Word) : Word := if replay then [] else a
def request (gate replay : Bool) (q : Word) : Word := if !replay && gate then rawC C q else []

def packetOut (b gate : Bool) (s : Data) (q d : Word) :=
  let replay := seen s q
  encodeTuple [request C gate replay q,action gate replay,fallback replay d,packet b s]

def gateWord (gate : Bool) (q : Word) : Word := if gate then MultiTapeTM.frame (rawC C q) else []

theorem run (b gate : Bool) (s : Data) (q d : Word) (hs : QueryState.Fits C s) (hq : q.length < Nb C) (hd : d.length ≤ Sz C) :
    let x := encodeTuple [packet b s,q]
    (machine C code).run (encodeTuple [encodeTuple [gateWord C gate q,x],encodeTuple [d]]) =
      PMF.pure (packetOut C b gate s q d) := by
  intro x
  let st := packet b s
  let g := gateWord C gate q
  let pair := encodeTuple [g,x]
  let a := encodeTuple [d]
  have hp : 1 ≤ Sz C := by unfold Sz; omega
  have hst := QueryState.size C b s hs
  change st.length ≤ 600*Sz C at hst
  have hc := (raw_lengths C q).2.2
  have hct : C.ctLen ≤ Sz C := by unfold Sz; omega
  have hg : g.length ≤ 3*Sz C := by cases gate <;> simp [g,gateWord] <;> omega
  have hx : x.length ≤ nn C := by change (encodeTuple [st,q]).length ≤ nn C; simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have hpair : pair.length < nn C := by
    change (encodeTuple [g,encodeTuple [st,q]]).length < nn C
    simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; unfold Nb at hq; omega
  have ha : a.length < nn C := by simp [a,encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega
  have ho : (encodeTuple [pair,a]).length ≤ 4*nn C+4 := by simp [encodeTuple_cons,encodeTuple_nil]; omega
  have hmem : ∀ y ∈ [pair,a], y.length < nn C := by intro y hy; simp at hy; rcases hy with rfl|rfl <;> assumption
  have first := follow_field (nn C) [pair,a] 0 hmem (by change 0 < 2; decide)
  have second := follow_field (nn C) [pair,a] 1 hmem (by change 1 < 2; decide)
  rw [PacketCode.run _ _ _ ho,execute]
  dsimp only [result]
  change Access.get _ 0 (encodeTuple [pair,a]) = pair at first
  change Access.get _ 1 (encodeTuple [pair,a]) = a at second
  rw [first,second]
  dsimp only [pair,a]
  rw [Access.at_tuple [d] 0 (by change 0 < 1; decide) ha.le,
    Access.at_tuple [g,x] 0 (by change 0 < 2; decide) hpair.le,Access.at_tuple [g,x] 1 (by change 1 < 2; decide) hpair.le]
  dsimp only [List.getElem_cons_zero,List.getElem_cons_succ]
  dsimp only [x]
  rw [Access.at_tuple [st,q] 0 (by change 0 < 2; decide) hx,Access.at_tuple [st,q] 1 (by change 1 < 2; decide) hx]
  dsimp only [List.getElem_cons_zero,List.getElem_cons_succ]
  rw [Access.private_field b s 2 (by decide) (show st.length ≤ nn C by unfold nn Nb; omega)]
  dsimp only [List.getElem_cons_zero,List.getElem_cons_succ]
  have hg' : (MultiTapeTM.frame (rawC C q)) ≠ [] := ElGamalE.frame_ne_nil _
  have hg0 : Access.get (nn C) 0 (MultiTapeTM.frame (rawC C q)) = rawC C q := by
    simp [Access.get,field,follow,SelectCall.scan_single _ _ (show (rawC C q).length < nn C by unfold nn Nb; omega)]
  have hG : ∀ y ∈ [request C gate (seen s q) q,action gate (seen s q),fallback (seen s q) d,packet b s], y.length ≤ nn C := by
    intro y hy; simp only [List.mem_cons,List.not_mem_nil,or_false] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · unfold request; split <;> simp [nn,Nb] <;> omega
    · unfold action; split <;> simp [nn,Nb] <;> omega
    · unfold fallback; split <;> simp [nn,Nb] <;> omega
    · change st.length ≤ nn C; unfold nn Nb; omega
  have hOne : [true].length ≤ nn C := by simp [nn,Nb]; omega
  rw [packetOut,← Access.pack_eq hG]
  cases gate <;> by_cases he : s.replay = [] <;> by_cases heq : s.replay = q <;>
    simp [st,pick,g,gateWord,hg',hg0,List.take_of_length_le hOne,request,action,fallback,seen,he,heq]

theorem bounded : Bounded (fun C _ => machine C code) := by
  apply boundedCode _ 3000; intro C; unfold code; packet_budget

end Foundations.CSM.DecDispatch
