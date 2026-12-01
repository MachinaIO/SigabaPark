import Definitions.Def_Foundations_SealedTagTrialSpace

/-! Both ports of the stopped MAC trial on a common tape bank. -/
namespace Foundations.SealedTagTrialPorts
open SigabaNeo Cslib Turing CSM Tape Tape.Prog NonceRouteWorkspace EtMR
open SealedTagOneSignature (W History candidate)
open SealedTagAppendTape (state)
open SealedTagTrialSpace (Safe rowCap historyCap)
structure Params where
  p : MAC.Params
  T : ℕ
  R : ℕ
  v : ℕ
  n : ℕ
  t : ℕ
  H : ℕ
  j : ℕ
namespace Params
def width (a : Params) := rowCap a.T a.R a.v a.n a.t
def S (a : Params) := historyCap a.H a.width
def B (a : Params) := SealedTagTrialExchange.scale a.p a.T a.R a.S a.v a.n a.t
noncomputable def P (a : Params) := SealedTagTrialExchange.prepare a.p a.B a.H a.j
noncomputable def N (a : Params) := SealedTagTrialReply.machine a.B a.v a.n a.t
def D (a : Params) := a.S+a.T+a.width+1
noncomputable def F (a : Params) := SealedTagTrialFinish.machine a.D a.H a.n a.t
noncomputable def bank (a : Params) := padded (padded a.P a.N) a.F
noncomputable def C (a : Params) := carrier (a.D+2*a.n+3)
noncomputable def ports (a : Params) (o : Fin 2) : Relay.FwdRoutine (nT a.bank) 1 :=
  if o=0 then SealedTagTrialExchange.handler a.p a.bank a.T a.R a.S a.v a.n a.t a.H a.j
    ((pad_left a.P a.N).trans (pad_left _ _)) ((pad_right a.P a.N).trans (pad_left _ _))
  else LocalRoutine.routine a.C 1 a.bank a.F (pad_right ..) a.T (4*nn a.C+4+a.F.cost) false
end Params
theorem output (n t : ℕ) (w : W) (rs : History) : (candidate n t w rs).length≤2*n+2 := by
  unfold candidate
  split <;> try simp
  split <;> try simp
  split <;> try simp
  split <;> try simp
  simp only [SealedTagExtraction.candidate,SealedTagExtraction.plain,PRFMAC.length_two,List.length_take,List.length_drop,OTP.length_xorWord]
  omega
noncomputable def host {σ : Type} (a : Params) (O : Fin 1 × W → StateT σ PMF W) (q : Fin 2 × W) (s : History × σ) : PMF (W × History × σ) :=
  if q.1=0 then
    let m := SealedTagTrialCap.message a.p a.H q.2 s.1
    (O (0,SealedTagTrialRequest.request a.p a.j m s.1) s.2).bind fun z =>
      (SealedTagTrialExchange.result a.p a.v a.n a.t a.j a.R m s.1 z.1).map fun r => (r.1,r.2,z.2)
  else PMF.pure (candidate a.n a.t q.2 s.1,s)
theorem portLaw {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (a : Params) (o : Fin 2) (q : W) (rs : History)
    (hq : q.length≤a.T) (hs : Safe a.H a.width a.n rs) :
    Relay.FwdRuns O (a.ports o) (Inline.layout q [] (state rs))
      (fun u => (host a O (o,q) (rs,u)).map fun z => (Inline.layout q z.1 (state z.2.1),z.2.2)) := by
  have hst := SealedTagTrialSpace.space _ _ _ _ hs
  change (state rs).length≤a.S at hst
  by_cases e : o=0
  · simpa [Params.ports,e,host,PMF.map_bind,PMF.map_comp,Function.comp_def] using
      SealedTagTrialExchange.transaction O a.p a.bank a.T a.R a.S a.v a.n a.t a.H a.j
        ((pad_left a.P a.N).trans (pad_left _ _)) ((pad_right a.P a.N).trans (pad_left _ _)) q rs hq hst
  · let C := a.C
    have ce := width_eq (a.D+2*a.n+3)
    change nn C=nn (carrier 0)+4096*(a.D+2*a.n+3) at ce
    have fit := SealedTagTrialFinish.extract a.D a.H a.n a.t q rs (by dsimp [Params.D];omega)
      (by dsimp [Params.D];omega) hs.1 (fun r hr => (hs.2.1 r hr).trans (by dsimp [Params.D];omega))
      (fun r hr => (hs.2.2.1 r hr).trans (by dsimp [Params.D];omega)) hs.2.2.2
    have cc := output a.n a.t q rs
    have clip : q.take (a.T+1)=q := List.take_of_length_le (by omega)
    let K := 4*nn C+4+a.F.cost
    have h := LocalRoutine.runs_step C O a.bank a.F (pad_right ..) a.T K q (state rs)
      (by dsimp [Params.D] at ce;omega) (by dsimp [Params.D] at ce;omega) (by dsimp [K];omega)
      (by have := a.F.time_le_cost;dsimp [K];omega) (by
        simp [LocalRoutine.input,clip,GGM.length_encodeTuple',K];dsimp [Params.D] at ce;omega)
      (PMF.pure (candidate a.n a.t q rs,state rs)) (by simpa only [Params.F,PMF.pure_map,LocalRoutine.input,clip,Bool.false_eq_true,ite_false] using fit)
      (by intro z hz;rw [PMF.mem_support_pure_iff] at hz;subst z;dsimp [Params.D] at ce;dsimp;omega)
    simpa [Params.ports,e,host,PMF.pure_map] using h
end Foundations.SealedTagTrialPorts
