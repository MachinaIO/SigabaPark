import Definitions.Def_Foundations_SigChallengeIDResponsePacket

/-! # Full-packet prover response through the primitive oracle -/
namespace Foundations.SigChallengeIDResponsePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer word)
open SigChallengeIDPacketRetirement (halves spare dispatch initial)
open SigChallengeIDPacketDispatch (result)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDVerifierJournal (Row journal)
open SigChallengeIDResponsePacket (start finish loaded)

def bound (n L B : ℕ) := 4*B+2*n+L+20
noncomputable def port {ops : ℕ} (op : Fin ops) (n L B : ℕ) :=
  SigChallengeIDOptionalQuery.routine op (start n L B) finish n L (bound n L B)

theorem limits (p : Bool) (q : W) (rs : List Row) (ps : List (Option W)) :
    let out := result false p q rs ps
    out.payload.length≤q.length ∧ out.token.length≤1 := by
  unfold result SigChallengeIDSlotInvariant.transition
  split
  next i z e =>
    have len := (EtM.decodeArgs_some e).2
    rw [←len,PRFMAC.length_two]
    simp only [Bool.false_eq_true,ite_false]
    repeat' split
    all_goals simp <;> omega
  next => simp

theorem runs {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (op : Fin ops)
    (p t : Bool) (n L B : ℕ) (q vk saved : W) (rs : List Row) (ps : List (Option W))
    (hq : q.length≤B) (hw : (word p t vk saved (journal rs) (bits ps)).length≤B)
    (good : SigChallengeIDVerifierRetire.good n rs) :
    let out := result false p q rs ps
    let st := word p t vk saved (journal out.rows) (bits out.provers)
    Relay.FwdRuns O (port op n L B) (Inline.layout q [] (word p t vk saved (journal rs) (bits ps)))
      (fun u => if hd out.token && decide (out.payload.length=n) then
        (O (op,out.payload) u).map (fun r => (Inline.layout q (r.1.take L) st,r.2))
        else PMF.pure (Inline.layout q [] st,u)) := by
  intro out st
  let base := word p t vk saved (journal rs) (bits ps)
  let s := Inline.layout (m:=21) q [] base
  let z := loaded q out.token st out.payload n L
  have sizes := hw
  simp only [word,SigChallengeIDControlPorts.pack,List.length_cons,List.length_append,MultiTapeTM.length_frame,bits,List.length_map] at sizes
  have hst : st.length≤B := by
    obtain ⟨rowBound,provBound⟩ := SigChallengeIDPacketDispatch.table_bounds false p q rs ps
    change (journal out.rows).length≤(journal rs).length at rowBound
    change out.provers.length=ps.length at provBound
    dsimp only [st];simp only [word,SigChallengeIDControlPorts.pack,List.length_cons,List.length_append,MultiTapeTM.length_frame,bits,List.length_map,provBound];omega
  have d := SigChallengeIDPacketDispatch.law false p t B n q vk saved rs ps hq (by omega) (by omega) (by omega) (by omega) good
  rw [SigChallengeIDDispatchPort.ordinary] at d
  have prep : (start n L B).run s=z := by
    rw [start,run_seq];change (SigChallengeIDResponsePacket.load n L).run ((dispatch false n B).run (Inline.layout q [] (word p t vk saved (journal rs) (bits ps))))=_
    rw [d];exact SigChallengeIDResponsePacket.load_run ..
  have b := bound n L B
  have fits : Fits s (fun _ => bound n L B) := by
    intro i;simp only [s,Inline.layout];split_ifs <;> simp_all [bound,base] <;> omega
  have ⟨hp,ht⟩ := limits p q rs ps
  change out.payload.length≤q.length at hp
  change out.token.length≤1 at ht
  have zfit : Fits z (fun _ => bound n L B) := by
    intro i;unfold z loaded;split
    next ok =>
      have he := Bool.and_eq_true_iff.mp ok
      have len := of_decide_eq_true he.2
      fin_cases i <;> simp [halves,spare,outer,Inline.layout,SigChallengeIDPacketRetirement.zero,bound,unary,len] <;> omega
    next => fin_cases i <;> simp [halves,spare,outer,Inline.layout,SigChallengeIDPacketRetirement.zero,bound] <;> omega
  have en : z 19≠[] → SigChallengeIDOptionalQuery.Enabled z out.payload n L := by
    unfold z loaded;split
    next h =>
      intro _;exact ⟨rfl,(of_decide_eq_true (Bool.and_eq_true_iff.mp h).2).le,rfl,rfl⟩
    next => intro h;exact False.elim (h rfl)
  have midfit : ∀ w : W,w.length≤L → Fits (Function.update z (SigChallengeIDOptionalQuery.pins tOut) w) (fun _ => bound n L B) := by
    intro w hw i
    by_cases hi : i=SigChallengeIDOptionalQuery.pins tOut
    · simp [hi,bound];omega
    · simpa [Function.update_of_ne hi] using zfit i
  have h := SigChallengeIDOptionalQuery.runs O op _ _ n L _ s out.payload (SigChallengeIDResponsePacket.flags n L B)
    SigChallengeIDResponsePacket.finish_flags fits (prep ▸ zfit) (prep ▸ en) (prep ▸ midfit)
  dsimp only at h
  rw [prep] at h
  convert h using 1 <;> try rfl
  funext u
  have out0 : z 20=[] := by unfold z loaded;split <;> rfl
  have erased : finish.run z=Inline.layout q [] st := by
    have eq := SigChallengeIDResponsePacket.cleaned q out.token st out.payload [] n L
    rwa [show Function.update z 20 []=z from (out0 ▸ Function.update_eq_self 20 z)] at eq
  have zFlag : z 19=if hd out.token && decide (out.payload.length=n) then [true] else [] := by
    unfold z loaded;split <;> rfl
  rw [zFlag];split <;> simp [erased,z,show SigChallengeIDOptionalQuery.pins tOut=(20:Fin 24) from rfl,SigChallengeIDResponsePacket.cleaned]

end Foundations.SigChallengeIDResponsePort
