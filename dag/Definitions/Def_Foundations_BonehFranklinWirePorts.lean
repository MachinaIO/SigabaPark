import Definitions.Def_Foundations_BonehFranklinNativeLookup
import Definitions.Def_Foundations_BonehFranklinChallengePort

/-! Size the three cryptographic ports directly from their input words.
Every auxiliary capacity is independent of the exponents in the ticket
and of the decoded contents of the private cache. -/
namespace Foundations.BonehFranklin.WirePorts
open SigabaNeo SigabaNeo.Tape.Prog Cslib IndexedSimulator IndexedCacheTape ShamirRoot
open ROM (Word)
def span (P : CP) (d : Ticket) (q tab m : Word) :=
  q.length+tab.length+m.length+d.specialBase.length+d.header.length+d.target.length+P.val.q.log2+2
def room (n : ℕ) := 40*(n+1)
def encEntry (P : CP) (q : Word) (r : Option (Fin P.val.q)) := GGM.encE (q,entry P r)
theorem cons_wire (P : CP) (q : Word) (r : Option (Fin P.val.q)) (s : Cache P) :
    wire P ((q,r)::s)=Turing.MultiTapeTM.frame (encEntry P q r)++wire P s := by
  simp [wire,Cascade.RedLookup.tableWord,IndexedCacheTape.repr,encEntry,encodeTuple_cons]
private theorem entry_size (P : CP) (q : Word) (r : Option (Fin P.val.q)) :
    (encEntry P q r).length≤4*(q.length+P.val.q.log2+3) := by
  cases r <;> simp [encEntry,GGM.encE,entry,GGM.length_encodeTuple',BLSBoundedSampler.word] <;> omega
private theorem table_size (P : CP) (s : Cache P) :
    s.length≤(wire P s).length ∧ ∀ e∈repr P s,(GGM.encE e).length≤(wire P s).length := by
  induction s with
  | nil => simp [wire,IndexedCacheTape.repr,Cascade.RedLookup.tableWord,encodeTuple_nil]
  | cons z s ih =>
    rcases z with ⟨q,r⟩
    rw [cons_wire,List.length_append,length_frame]
    refine ⟨by simp;omega,?_⟩
    intro e he
    obtain rfl|old := List.mem_cons.mp he
    · change (encEntry P q r).length≤_;omega
    · exact (ih.2 _ old).trans (Nat.le_add_left ..)
noncomputable def lookup (P : CP) (d : Ticket) (idx t : ℕ) (pub : Bool) (q tab : Word) :=
  let B := room (span P d q tab [])
  (LookupPort.stage P B tab.length idx B t).M.run
    (encodeTuple [q,tab,NativeLookup.base P d pub,NativeLookup.marked d pub])
noncomputable def challenge (P : CP) (C : Components) (d : Ticket) (idx t : ℕ) (q tab m : Word) :=
  let B := room (span P d q tab m)
  (ChallengePort.stage P C B tab.length idx B t).M.run (encodeTuple [q,tab,d.header,d.target,m])
def rendered (P : CP) (d : Ticket) (pub : Bool) (r : Option (Fin P.val.q)) (s : Cache P) :=
  encodeTuple [NativeLookup.result P d pub r,[(entry P r).1],wire P s]

attribute [local irreducible] LookupPort.stage ChallengePort.stage

theorem lookup_run (P : CP) (a β ρ z : Fin P.val.q) (idx t : ℕ) (pub : Bool) (q : Word) (s : Cache P) :
    let d := ticket P a β ρ z
    lookup P d idx t pub q (wire P s) =
      (BLSBoundedSampler.boundedFin P.val.q t).map fun v =>
        let u := update P idx q s v
        rendered P d pub u.1 u.2 := by
  let d := ticket P a β ρ z
  let B := room (span P d q (wire P s) [])
  have sz := table_size P s
  have fresh (r : Option (Fin P.val.q)) : GGMHM.EntOK B (q,entry P r) := by
    change (encEntry P q r).length<B
    have := entry_size P q r;dsimp [B,room,span];omega
  have grown (r : Option (Fin P.val.q)) : (wire P ((q,r)::s)).length≤B := by
    rw [cons_wire,List.length_append,length_frame];have := entry_size P q r;dsimp [B,room,span];omega
  have h := LookupPort.run P B (wire P s).length idx B t (if pub then 1 else a.val) q (NativeLookup.marked d pub) s
    sz.1 (by intro e he;have := sz.2 e he;unfold GGMHM.EntOK;dsimp [B,room,span];omega)
    fresh (by dsimp [B,span,room];omega) (by cases pub <;> simp [NativeLookup.marked,B,room,span] <;> omega) grown
  have b : NativeLookup.base P d pub=P.val.g1 (if pub then 1 else a.val) := by cases pub <;> rfl
  dsimp only
  unfold lookup
  rw [show NativeLookup.base P (ticket P a β ρ z) pub=_ from b]
  apply h.trans
  congr 1;funext v
  exact congrArg (fun w => encodeTuple [w,[(entry P (update P idx q s v).1).1],wire P (update P idx q s v).2])
    (NativeLookup.output_eq P a β ρ z pub (update P idx q s v).1)

theorem challenge_run (P : CP) (C : Components) (d : Ticket) (idx t : ℕ) (q m : Word) (s : Cache P) :
    challenge P C d idx t q (wire P s) m =
      (BLSBoundedSampler.boundedFin P.val.q t).bind fun v =>
        let u := update P idx q s v
        ChallengePort.out P C d m u.1 u.2 := by
  have sz := table_size P s
  apply ChallengePort.run _ _ _ _ _ _ _ _ _ _ _ sz.1
  · intro e he;have := sz.2 e he;unfold GGMHM.EntOK;dsimp [room,span];omega
  · intro r;change (encEntry P q r).length<_;have := entry_size P q r;dsimp [room,span];omega
  all_goals dsimp [room,span];omega
end Foundations.BonehFranklin.WirePorts
