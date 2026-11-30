import Definitions.Def_Foundations_CramerShoup_RedEncArgs

/-! # Returning and recording the local or external encryption result -/
namespace Foundations.CSM.ReturnEnc
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing PacketCode FieldPath QueryState
open SelectCall (scan_single)
variable (C : CramerShoup.Comp)

def code : List Instr :=
  [fieldAt 3 0 0,fieldAt 4 0 1,fieldAt 5 0 2,fieldAt 6 5 0,fieldAt 7 5 1,.get 8 5 (dropFields 3),
    .frame 9 3,.cat 10 4 9,.tuple 11 [6,7,10],.cat 12 11 8,.put 13 [],
    .select 14 4 13 13 10,.select 15 4 13 5 12,.tuple 1 [14,15]]

def update (s : Data) (p c : Word) : Word × Data :=
  if p = [] then ([],s) else
    let a := p ++ MultiTapeTM.frame c
    (a,{s with replay := a})

theorem bounded : Bounded (fun C _ => machine C code) := by
  apply boundedCode _ 5000; intro C; unfold code; packet_weight

def computed (n : ℕ) (x : Word) :=
  let c := Access.get n 0 x
  let hdr := Access.get n 1 x
  let st := Access.get n 2 x
  let seed := follow n (dropFields 3) st
  let a := hdr ++ (MultiTapeTM.frame (c.take n)).take n
  let st' := Access.pack n [Access.get n 0 st,Access.get n 1 st,a] ++ seed.take n
  Access.pack n [if hdr = [] then [] else a,if hdr = [] then st else st']

theorem execute (n : ℕ) (x : Word) : eval n code (inputStore 0 x) 1 = computed n x := by cases n <;> rfl

theorem run (b : Bool) (s : Data) (p c : Word) (hs : QueryState.Fits C s) (hp : p.length ≤ 300*Sz C)
    (hc : c.length ≤ Sz C) :
    (machine C code).run (encodeTuple [c,p,packet b s]) =
      PMF.pure (encodeTuple [(update s p c).1,packet b (update s p c).2]) := by
  have hsz := QueryState.size C b s hs
  have hpos : 1 ≤ Sz C := by unfold Sz; omega
  have hseed := (Access.seed_size C b s hs).1
  have hcap : (packet b s).length ≤ nn C := by unfold nn Nb; omega
  have hi : (encodeTuple [c,p,packet b s]).length ≤ nn C := by simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega
  unfold QueryState.Fits mass at hs
  rw [PacketCode.run _ _ _ (by omega),execute]
  unfold computed
  rw [Access.at_tuple _ 0 (by change 0 < 3; decide) hi,Access.at_tuple _ 1 (by change 1 < 3; decide) hi,
    Access.at_tuple _ 2 (by change 2 < 3; decide) hi]
  dsimp only [List.getElem_cons_zero,List.getElem_cons_succ]
  rw [Access.private_field b s 0 (by decide) hcap,Access.private_field b s 1 (by decide) hcap,Access.rest _ b s hcap]
  dsimp only [List.getElem_cons_zero,List.getElem_cons_succ]
  have h1 : c.length ≤ nn C := by unfold nn Nb; omega
  have h2 : (MultiTapeTM.frame c).length ≤ nn C := by rw [length_frame]; unfold nn Nb; omega
  have h3 : (seed b s).length ≤ nn C := by unfold nn Nb; omega
  rw [List.take_of_length_le h1,List.take_of_length_le h2,List.take_of_length_le h3]
  let a := p ++ MultiTapeTM.frame c
  have ha : a.length ≤ 303*Sz C := by simp [a]; omega
  have hw : s.witness.length ≤ nn C := by unfold nn Nb; omega
  have hv : s.view.length ≤ nn C := by unfold nn Nb; omega
  have ha' : a.length ≤ nn C := by unfold nn Nb; omega
  have hs' : (packet b {s with replay := a}).length ≤ nn C := by
    change (encodeTuple [s.witness,s.view,a] ++ seed b s).length ≤ nn C
    simp [encodeTuple_cons,encodeTuple_nil,nn,Nb]; omega
  have hpack : Access.pack (nn C) [s.witness,s.view,a] = encodeTuple [s.witness,s.view,a] := by
    apply Access.pack_eq; intro x hx; simp at hx; rcases hx with rfl|rfl|rfl <;> assumption
  rw [hpack]
  congr 1
  by_cases empty : p = []
  · simp only [empty,update,ite_true]
    apply Access.pack_eq; intro x hx; simp at hx; rcases hx with rfl|rfl <;> simp_all
  · simp only [empty,update,ite_false]
    apply Access.pack_eq
    intro x hx; simp at hx; rcases hx with rfl|rfl
    · exact ha'
    · exact hs'

end Foundations.CSM.ReturnEnc
