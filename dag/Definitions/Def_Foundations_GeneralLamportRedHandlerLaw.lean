import Definitions.Def_Foundations_GeneralLamportRedHandler
import Definitions.Def_Foundations_GeneralLamportNativePosition

/-! One compiled handler serves both the ordinary signing log and the
withheld-coordinate signing log. Oversized queries are truncated at one bit
past the maximum message length before reaching the handler. -/
namespace Foundations.GeneralLamport.Native.RedHandler
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib ShamirRoot
open Position (Idx)

def pubLimit (a : Config) := 2*(Signature.paramsWord a.q).length+2*(a.ids.length*(2*a.p.outLen+1))+2
def L (a : Config) := 100*(pubLimit a+a.ids.length*(2*a.p.outLen+1)+a.ids.length+a.v+2)

def tok (log : Log) := (log.head?.map (fun r => true::r.1)).getD []
def ans (a : Config) (j : Option (Idx a)) (xs : Idx a → W) :=
  match j with
  | none => Position.answer a xs
  | some i => Position.withheld a xs i

theorem take_valid (a : Config) (q : W) : Signature.IsMsg a.q (q.take (a.v+1)) ↔ Signature.IsMsg a.q q := by
  by_cases h : q.length≤a.v
  · rw [List.take_of_length_le (by omega : q.length≤a.v+1)]
  · have h₁ : ¬Signature.IsMsg a.q q := fun hm => h (a.bounded _ hm)
    have h₂ : ¬Signature.IsMsg a.q (q.take (a.v+1)) := by
      intro hm;have := a.bounded _ hm;simp [List.length_take] at this;omega
    simp [h₁,h₂]

theorem machine_run (a : Config) (j : Option ℕ) (q pk log : W) (xs : List W)
    (hq : q.length≤a.v+1) (hp : pk.length≤pubLimit a) (ht : log.length≤a.v+1)
    (hl : xs.length=a.ids.length) (hw : ∀ x∈xs,x.length=a.p.outLen) :
    let b := active a q log
    let bs := mask (a.P (safe a q log))
    ((handler (L a) a j).M).run (encodeTuple [q,state pk (encodeTuple xs) log])=
      PMF.pure (encodeTuple [if send j bs b then encodeTuple (select bs xs) else [],
        state pk (encodeTuple xs) (saved q log b)]) := by
  intro b bs
  let es := encodeTuple xs
  let st := state pk es log
  let z := safe a q log
  let sg := encodeTuple (select bs xs)
  let ns := state pk es (saved q log b)
  have hm : Signature.IsMsg a.q z := by
    unfold z safe;split
    · rename_i hc
      exact (of_decide_eq_true hc).1
    · exact a.m0_valid
  have hz := a.bounded _ hm
  have hn : bs.length=a.ids.length := by simp [bs,mask]
  have hx : es.length=a.ids.length*(2*a.p.outLen+1) := (Glue.length_encodeTuple_eq _ _ hw).trans (by rw [hl])
  have hsig : sg.length≤a.ids.length*(2*a.p.outLen+1) := (selected_width _ _ _ hw).trans_eq (by rw [hl])
  have hs : (saved q log b).length≤a.v+2 := by cases b <;> simp [saved] <;> omega
  have hst : st.length=2*pk.length+2*es.length+2*log.length+3 := by simp [st,state,PRFMAC.length_three]
  have hns : ns.length≤2*pk.length+2*es.length+2*(a.v+2)+3 := by simp [ns,state,PRFMAC.length_three];omega
  have len (ws : List W) : (encodeTuple ws).length = (ws.map (fun w => 2*w.length+1)).sum := by
    induction ws with
    | nil => rfl
    | cons x xs ih => simp [encodeTuple_cons,ih,length_frame]
  have h0 : (encodeTuple [q,st]).length≤L a := by rw [len];simp [L] ;omega
  have h1 : (encodeTuple [[decide (Signature.IsMsg a.q q)],q,pk,es,log]).length≤L a := by rw [len];simp [L];omega
  have h2 : (encodeTuple [z,q,pk,es,log,[b]]).length≤L a := by rw [len];simp [L];omega
  have h3 : (encodeTuple [bs,q,pk,es,log,[b]]).length≤L a := by rw [len];simp [L];omega
  have h4 : (encodeTuple [encodeTuple [bs,es],ns,[send j bs b]]).length≤L a := by rw [len];simp [L,PRFMAC.length_two];omega
  have h5 : (encodeTuple [encodeTuple [sg],ns,[send j bs b]]).length≤L a := by rw [len];simp [L,encodeTuple_single];omega
  have openLaw := openState_run (L a) a q st h0
  have eq : encodeTuple [[decide (Signature.IsMsg a.q q)],q]++st =
      encodeTuple [[decide (Signature.IsMsg a.q q)],q,pk,es,log] := by simp [st,state,encodeTuple_cons,encodeTuple_nil]
  rw [eq] at openLaw
  have middle := carried (L a) (enc a) z bs [q,pk,es,log,[b]] h2 (a.encoder.run z hm)
  have last := carried (L a) (pick a) (encodeTuple [bs,es]) (encodeTuple [sg]) [ns,[send j bs b]] h4
    (selector_run _ _ _ _ hn hl hw)
  rw [handler,followed _ _ _ _ openLaw,followed _ _ _ _ (prepare_run _ _ _ _ _ _ h1),
    followed _ _ _ _ middle,followed _ _ _ _ (choose_run _ _ _ _ _ _ _ _ h3),
    followed _ _ _ _ last,finish_run _ _ _ _ h5]

theorem token_blank (log : Log) : tok log=[] ↔ log=[] := by cases log <;> simp [tok]

theorem token_len (a : Config) (log : Log) (h : Position.inv a log) : (tok log).length≤a.v+1 := by
  cases log with
  | nil => simp [tok]
  | cons z zs => simpa [tok] using Nat.succ_le_succ (a.bounded _ (h.2 z (.head ..)))

theorem mark_bit (a : Config) (m : W) (j : Idx a) :
    hd ((mask (a.P m)).drop j.val)=decide (j∈a.P m) := by
  simp [mask,hd,List.headD_eq_head?_getD,List.head?_drop,List.getElem?_ofFn,j.isLt]

theorem signing (a : Config) (j : Option (Idx a)) (q pk : W) (xs : Idx a → W) (log : Log)
    (hp : pk.length≤pubLimit a) (hw : ∀ i,(xs i).length=a.p.outLen) (hi : Position.inv a log) :
    let es := encodeTuple (List.ofFn xs)
    ((handler (L a) a (j.map Fin.val)).M).run (encodeTuple [q.take (a.v+1),state pk es (tok log)])=
      (Position.withAnswer a (ans a j xs) (0,q) log).map
        fun r => encodeTuple [r.1,state pk es (tok r.2)] := by
  intro es
  have hm := take_valid a q
  rw [machine_run _ _ _ _ _ _ (List.length_take_le ..) hp (token_len a log hi) (by simp)
    (by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx;exact hw i)]
  unfold Position.withAnswer
  by_cases h : Signature.IsMsg a.q q ∧ (some 1 : Option ℕ).all (fun n => decide (log.length<n))=true
  · rw [if_pos h]
    have hv := a.bounded _ h.1
    have eq : q.take (a.v+1)=q := List.take_of_length_le (by omega)
    have he : log=[] := List.length_eq_zero_iff.mp (by simpa using h.2)
    subst log
    rw [eq,PMF.pure_map]
    have ha : active a q (tok [])=true := by simp [active,tok,h.1]
    simp only [safe,ha,ite_true,saved]
    cases j with
    | none => rfl
    | some i =>
      by_cases hu : i∈a.P q <;> simp [send,ans,Position.withheld,Position.answer,mark_bit,hu,tok,es]
  · rw [if_neg h]
    have ha : active a (q.take (a.v+1)) (tok log)=false := by
      apply decide_eq_false
      rintro ⟨hv,hz⟩
      apply h;exact ⟨hm.mp hv,by simp [(token_blank log).mp hz]⟩
    simp only [ha,send,Bool.false_and,saved,Bool.false_eq_true,ite_false,PMF.pure_map];rfl

end Foundations.GeneralLamport.Native.RedHandler
