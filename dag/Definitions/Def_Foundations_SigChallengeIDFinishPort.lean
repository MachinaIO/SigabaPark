import Definitions.Def_Foundations_SigChallengeIDFinishCost

/-! # Compiled verifier completion on live and rejected requests -/
namespace Foundations.SigChallengeIDFinishPort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open SigChallengeIDControlPorts (W)
open SigChallengeIDJournalFrame (outer word)
open SigChallengeIDVerifierOpenPort (packet spent)
open SigChallengeIDPacketRetirement (halves spare zero)
open SigChallengeIDPacketDispatch (result)
open SigChallengeIDFirstWitnessTape (savedWord retain)
open SigChallengeIDFinishCost (pre post port limit budget)
open SigChallengeIDFinishPacket (ready)
open SigChallengeIDVerifierJournal (row journal)
open SigChallengeIDSlotOpening (bits)
open SigChallengeIDFinishPrimitive (entry)
open MRoutine (tIn tOut)

theorem bounds (n B : ℕ) (q vk : W) (old : Option (W × W)) (s : ID.GameState)
    (hw : (packet vk (savedWord old) s).length≤B) :
    vk.length≤B ∧ (savedWord old).length≤B ∧ (journal s.verifiers).length+1≤B ∧ s.provers.length≤B := by
  simp only [packet,word,SigChallengeIDControlPorts.pack,List.length_cons,List.length_append,MultiTapeTM.length_frame,bits,List.length_map] at hw
  omega

theorem live {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (op : Fin ops)
    (n B : ℕ) (q vk : W) (old : Option (W × W)) (s : ID.GameState) (i : ℕ) (c z : W) (a : Bool)
    (hq : q.length≤B) (hw : (packet vk (savedWord old) s).length≤B)
    (h : SigChallengeIDVerifierRetire.good n s.verifiers) (he : entry q s=some (i,c,a,z)) :
    let rows := journal (s.verifiers.set i none)
    let ws (saved : Option (W × W)) := word s.impersonating (spent s) vk (savedWord saved) rows (bits s.provers)
    Relay.FwdRuns O (port op n B) (Inline.layout q [] (packet vk (savedWord old) s)) (fun u =>
      (O (op,encodeTuple [c,z]) u).map fun r => let ok := r.1==encBit true
        (Inline.layout q (encBit ok) (ws (retain old a ok c z)),r.2)) := by
  intro rows ws
  let out := result true s.impersonating q s.verifiers s.provers
  obtain ⟨hv,hs,hj,hl⟩ := bounds n B q vk old s hw
  have e := SigChallengeIDDispatchSemantics.finish q s
  rw [he] at e
  change out.token=row (some (c,a)) ∧ out.payload=z ∧ out.rows=s.verifiers.set i none at e
  have ep : out.provers=s.provers := by
    unfold out result;split <;> rfl
  have hc : c.length=n := h c a (SigChallengeIDFinishPrimitive.member q s _ he)
  have hz : z.length≤q.length := by
    unfold entry at he
    cases eq : decodeArgs 2 q with
    | none => simp [eq] at he
    | some xs =>
      obtain ⟨ind,w,rfl⟩ := List.length_eq_two.mp (EtM.decodeArgs_some eq).1
      have eql := (EtM.decodeArgs_some eq).2
      rw [←eql,PRFMAC.length_two]
      simp [eq,bind,Option.bind] at he
      split at he <;> simp_all
      split at he <;> simp_all <;> omega
  let M := limit n B
  let V := budget n B
  have bm : B≤M := by dsimp [M,limit];omega
  have pair : (encodeTuple [c,z]).length≤M := by rw [PRFMAC.length_two];dsimp [M,limit];omega
  have shr := (SigChallengeIDPacketDispatch.table_bounds true s.impersonating q s.verifiers s.provers).1
  change (journal out.rows).length≤_ at shr
  rw [e.2.2] at shr
  have rlen : rows.length+1≤M := by dsimp [rows];omega
  have base : (ws old).length≤B := by
    simp only [ws,rows,word,packet,SigChallengeIDControlPorts.pack,List.length_cons,List.length_append,MultiTapeTM.length_frame] at hw ⊢;omega
  let v := Inline.layout (m:=21) q [] (packet vk (savedWord old) s)
  let w := ready q (ws old) c z a
  have disp := SigChallengeIDPacketDispatch.law true s.impersonating (spent s) B n q vk (savedWord old) s.verifiers s.provers hq hv hs hl hj h
  rw [SigChallengeIDDispatchPort.ordinary] at disp
  change _=halves (outer q out.token (word _ _ _ _ (journal out.rows) (bits out.provers))) (spare out.payload) at disp
  rw [e.1,e.2.1,e.2.2,ep] at disp
  have actual : (pre n B).run v=w := by
    rw [SigChallengeIDFinishCost.pre,run_seq];change (SigChallengeIDFinishPacket.load M).run _=_
    rw [show v=Inline.layout q [] (word s.impersonating (spent s) vk (savedWord old) (journal s.verifiers) (bits s.provers)) from rfl,disp]
    exact SigChallengeIDFinishPacket.load_run M q (ws old) c z a pair
  have fit : Fits v (fun _ => V) := by intro j;simp only [v,Inline.layout];split_ifs <;> simp_all [V,budget,limit] <;> omega
  have fitw : Fits w (fun _ => V) := by
    intro j;fin_cases j <;> simp [w,ready,halves,spare,zero,outer,Inline.layout,row,V,budget,unary,hc,PRFMAC.length_two,limit] <;> omega
  have fitr (r : W) (hr : r.length≤2) : Fits (Function.update w (SigChallengeIDOptionalQuery.pins tOut) r) (fun _ => V) := by
    intro j;by_cases hj : j=SigChallengeIDOptionalQuery.pins tOut
    · simp [hj,V,budget];omega
    · simpa [Function.update_of_ne hj] using fitw j
  have enabled : w 19≠[] → SigChallengeIDOptionalQuery.Enabled w (encodeTuple [c,z]) M 2 :=
    fun _ => ⟨rfl,pair,rfl,rfl⟩
  have hp := SigChallengeIDFinishCost.pre_bounds n B
  have hf := SigChallengeIDFinishCost.post_bounds n B
  have compiled := SigChallengeIDOptionalQuery.runs O op _ _ M 2 V v (encodeTuple [c,z]) ⟨hp.1,hp.2.1⟩ ⟨hf.1,hf.2.1⟩
    fit (actual ▸ fitw) (actual ▸ enabled) (actual ▸ fitr)
  dsimp only at compiled
  rw [actual] at compiled
  simp only [if_neg (show w 19≠[] from by change [true]≠[];simp)] at compiled
  convert compiled using 1 <;> try rfl
  funext u
  apply congrArg (fun f => (O (op,encodeTuple [c,z]) u).map f)
  funext r
  rw [show SigChallengeIDOptionalQuery.pins tOut=(20:Fin 24) from rfl]
  change (_,r.2)=((SigChallengeIDFinishPacket.endP M).run (Function.update (ready q (ws old) c z a) 20 (r.1.take 2)),r.2)
  rw [SigChallengeIDFinishPacket.finish M q vk rows (bits s.provers) c z r.1 old s.impersonating (spent s) a
    (hv.trans bm) (hs.trans bm) rlen (by simpa [bits] using hl.trans bm) pair]
  congr 1
  funext j;fin_cases j <;> rfl

theorem rejected {ops : ℕ} {U : Type} (O : Fin ops × W → StateT U PMF W) (op : Fin ops)
    (n B : ℕ) (q vk : W) (old : Option (W × W)) (s : ID.GameState)
    (hq : q.length≤B) (hw : (packet vk (savedWord old) s).length≤B)
    (h : SigChallengeIDVerifierRetire.good n s.verifiers) (he : entry q s=none) :
    let v := Inline.layout (m:=21) q [] (packet vk (savedWord old) s)
    Relay.FwdRuns O (port op n B) v (fun u => PMF.pure (v,u)) := by
  intro v
  let out := result true s.impersonating q s.verifiers s.provers
  let st := packet vk (savedWord old) s
  let w := halves (outer q [] st) (spare out.payload)
  obtain ⟨hv,hs,hj,hl⟩ := bounds n B q vk old s hw
  have e := SigChallengeIDDispatchSemantics.finish q s
  rw [he] at e
  change out.token=[] ∧ out.rows=s.verifiers at e
  have ep : out.provers=s.provers := by unfold out result;split <;> rfl
  have hp : out.payload.length≤q.length := by
    unfold out result;split
    next i z eq => simp only [ite_true];rw [←(EtM.decodeArgs_some eq).2,PRFMAC.length_two];omega
    next => simp
  have disp := SigChallengeIDPacketDispatch.law true s.impersonating (spent s) B n q vk (savedWord old) s.verifiers s.provers hq hv hs hl hj h
  rw [SigChallengeIDDispatchPort.ordinary] at disp
  change _=halves (outer q out.token (word _ _ _ _ (journal out.rows) (bits out.provers))) (spare out.payload) at disp
  rw [e.1,e.2,ep] at disp
  have actual : (pre n B).run v=w := by
    rw [SigChallengeIDFinishCost.pre,run_seq];change (SigChallengeIDFinishPacket.load _).run _=_
    rw [show v=Inline.layout q [] (word s.impersonating (spent s) vk (savedWord old) (journal s.verifiers) (bits s.provers)) from rfl,disp]
    exact SigChallengeIDFinishPacket.load_invalid ..
  let M := limit n B
  let V := budget n B
  have fit : Fits v (fun _ => V) := by intro j;simp only [v,Inline.layout];split_ifs <;> simp_all [V,budget,limit] <;> omega
  have fw : Fits w (fun _ => V) := by
    intro j;fin_cases j <;> simp [w,halves,spare,zero,outer,Inline.layout,V,budget,limit,st] <;> omega
  have fr (r : W) (hr : r.length≤2) : Fits (Function.update w (SigChallengeIDOptionalQuery.pins tOut) r) (fun _ => V) := by
    intro j;by_cases hj : j=SigChallengeIDOptionalQuery.pins tOut
    · simp [hj,V,budget];omega
    · simpa [Function.update_of_ne hj] using fw j
  have en : w 19≠[] → SigChallengeIDOptionalQuery.Enabled w [] M 2 := fun no => False.elim (no rfl)
  have a := SigChallengeIDFinishCost.pre_bounds n B
  have b := SigChallengeIDFinishCost.post_bounds n B
  have cert := SigChallengeIDOptionalQuery.runs O op _ _ M 2 V v [] ⟨a.1,a.2.1⟩ ⟨b.1,b.2.1⟩ fit
    (actual ▸ fw) (actual ▸ en) (actual ▸ fr)
  dsimp only at cert;rw [actual] at cert
  have clean : (post n B).run w=v := by
    rw [show (post n B).run w=halves (outer q [] st) zero from SigChallengeIDFinishPacket.invalid M q st out.payload]
    exact SigChallengeIDDispatchPort.ordinary q st
  simpa only [port,M,V,if_pos (show w 19=[] from rfl),clean] using cert

end Foundations.SigChallengeIDFinishPort
