import Definitions.Def_Foundations_FDHGeneratedSlotLoss
import Definitions.Def_Foundations_FDHSignatureExperiment

/-! # Ordinary FDH signing journal in the native ROM experiment
Erasing the chronological signature journal leaves the standard FDH
two-port oracle. Its private query log records exactly the signed messages
in reverse order. Repeated valid signatures produce repeated records,
and rejected requests leave the journal unchanged. -/
namespace Foundations.FDHNativeSigningJournal
open SigabaNeo Cslib ROM FDHROM FDHSignatureExperiment

noncomputable def allowed (p : Signature.Params) (m : Word) := decide (Signature.IsMsg p m)
abbrev Joint := Table × State
noncomputable def port (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk : Word) (q : Fin 2 × Word) : StateT Joint PMF Word :=
  Fin.lastCases (liftGame (ROM.hash h true q.2)) (fun j => signPort h p i none sk (j,q.2)) q.1

def CorrectLog (s : Joint) := s.2.schemeLog=(s.1.map Prod.fst).reverse

def Signing (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk : Word) (inv : Word → Word) : Prop :=
  ∀ m,Signature.IsMsg p m → ∀ s,ROMSignature.sign h p i sk m s=(ROM.hash h false m s).map (Prod.map inv id)

theorem logStep (h : ROM.Params) (b : Bool) (m : Word) (s : State) (z : Word × State)
    (hz : z∈(ROM.hash h b m s).support) :
    z.2.schemeLog=if b then s.schemeLog else m::s.schemeLog := by
  rw [←show (uniformWord h.outLen).map (FDHAdaptiveSlot.supply h (b,m) s)=ROM.hash h b m s from FDHAdaptiveSlot.sampled h (b,m) s] at hz
  obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
  cases b <;> by_cases len : m.length≤h.maxInput <;> cases old : s.table.lookup m <;>
    simp [FDHAdaptiveSlot.supply,len,old,record,program]

theorem keep (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk : Word) (inv : Word → Word) (sign : Signing h p i sk inv) (q : Fin 2 × Word)
    (s : Joint) (ok : CorrectLog s) (a : Word) (t : Joint) (hr : (a,t)∈(port h p i sk q s).support) : CorrectLog t := by
  obtain ⟨op,m⟩ := q
  fin_cases op
  · change (a,t)∈(signPort h p i none sk (0,m) s).support at hr
    by_cases good : Signature.IsMsg p m
    · simp only [port,Fin.lastCases_castSucc,signPort,Option.all_none,and_true,good,ite_true,sign m good,PMF.map_comp] at hr
      obtain ⟨z,hz,eq⟩ := (PMF.mem_support_map_iff ..).mp hr
      rw [←show ((s.1++[(m,inv z.1)]),z.2)=t from congrArg Prod.snd eq]
      change z.2.schemeLog=_
      simp [logStep h false m s.2 z hz,show s.2.schemeLog=_ from ok]
    · have eq : (a,t)=([],s) := by simpa [port,signPort,good] using hr
      rw [show t=s from congrArg Prod.snd eq];exact ok
  · change (a,t)∈((ROM.hash h true m s.2).map (fun z => (z.1,s.1,z.2))).support at hr
    obtain ⟨z,hz,eq⟩ := (PMF.mem_support_map_iff ..).mp hr
    rw [←show (s.1,z.2)=t from congrArg Prod.snd eq]
    exact (logStep h true m s.2 z hz).trans ok

theorem project (h : ROM.Params) (p : Signature.Params) (i : ROMSignature.Implementation)
    (sk : Word) (inv : Word → Word) (sign : Signing h p i sk inv)
    (room : ∀ m,Signature.IsMsg p m → m.length≤h.maxInput) (A : Machine 2) (input : Word) :
    (A.runWith (port h p i sk) input ([],empty)).map (Prod.map id Prod.snd) =
      A.runWith (real h (allowed p) inv) input empty := by
  apply ProbOracleComp.runWith_map_state
  intro q s
  obtain ⟨op,m⟩ := q
  fin_cases op
  · change (signPort h p i none sk (0,m) s).map (Prod.map id Prod.snd)=_
    by_cases good : Signature.IsMsg p m
    · simp [port,signPort,good,room m good,sign m good,PMF.map_comp,real,allowed,isPublic,Function.comp_def]
      rfl
    · simp [port,signPort,good,real,allowed,isPublic]
  · change ((ROM.hash h true m s.2).map _).map _=ROM.hash h true m s.2
    rw [PMF.map_comp];exact PMF.map_id _
end Foundations.FDHNativeSigningJournal
