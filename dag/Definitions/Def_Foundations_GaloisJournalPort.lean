import Definitions.Def_Foundations_GaloisJournalJob
import Definitions.Def_Foundations_SigChallengeIDHostFuel

/-! One actual encryption or verification query followed by a bounded replay-journal update. -/
namespace Foundations.GaloisJournalPort
open SigabaNeo Cslib Turing Tape Tape.Prog CSM TDFExchange EtMR NonceRouteWorkspace
open GaloisRuntimeStream (W)
open GaloisJournalJob (needle delta)
def before (D : ℕ) : Move (cap D) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 5 4).seq <| (Move.write 6 4 (by decide)).seq <|
  (Move.write 6 3 (by decide)).seq <| (Move.write 1 5 (by decide)).seq <| (Move.write 1 6 (by decide))
noncomputable def pre (D : ℕ) := router (before D).block
theorem prepared (D : ℕ) (q log : W) (hq : q.length≤D) (hl : log.length≤D) :
    (pre D).run (encodeTuple [log,q])=PMF.pure (encodeTuple [q,encodeTuple [q,log]]) := by
  rw [pre,run_move]
  · simp [before,Move.seq,Move.read,Move.write,Move.copy,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap]
  · simp [GGM.length_encodeTuple',cap];omega
  · simp [before,Move.seq,Move.read,Move.write,Move.copy,inputStore,encodeTuple_cons,encodeTuple_nil,peel_frame,peel_single,List.append_assoc,cap] <;> omega
def result (v : Bool) (q ans : W) (xs : List W) : W × List W :=
  if needle v q∈xs then ([],xs) else (ans,delta v q ans++xs)
structure Params where
  T : ℕ
  R : ℕ
namespace Params
def width (a : Params) := 16*(a.T+a.R+1)
def H (a : Params) := 2*a.T
def D (a : Params) := a.H*(2*a.width+1)+a.T+a.R+a.width+1
noncomputable def N (a : Params) (o : Fin 2) := GaloisJournalJob.machine a.D a.H (decide (o=1))
noncomputable def bank (a : Params) := padded (pre a.D) (padded (a.N 0) (a.N 1))
theorem fits (a : Params) (o : Fin 2) : (a.N o).tapes≤a.bank.tapes := by
  fin_cases o
  · exact (pad_left ..).trans (pad_right ..)
  · exact (pad_right ..).trans (pad_right ..)
noncomputable def C (a : Params) := carrier (16*(a.D+1))
noncomputable def port (a : Params) (o : Fin 2) :=
  ExchangeRoutine.routine a.C o a.bank (pre a.D) (a.N o) (pad_left ..) (a.fits o) a.T a.R
    (4*nn a.C+4+(pre a.D).cost+(a.N o).cost) false
end Params
def Inv (a : Params) (n : ℕ) (xs : List W) := xs.length+2*n≤a.H ∧ ∀ w∈xs,w.length≤a.width
theorem space (a : Params) (n : ℕ) (xs : List W) (hs : Inv a n xs) : (encodeTuple xs).length≤a.D := by
  have h : (encodeTuple xs).length≤xs.length*(2*a.width+1) := by
    have each := hs.2
    clear hs
    induction xs with
    | nil => simp [encodeTuple_nil]
    | cons w ws ih =>
      have e := ih (fun y hy => each y (List.mem_cons_of_mem _ hy))
      have b := each w List.mem_cons_self
      rw [encodeTuple_cons,List.length_append,MultiTapeTM.length_frame,List.length_cons];simp only [Nat.add_mul,one_mul];omega
  apply h.trans
  exact (Nat.mul_le_mul_right _ (by have := hs.1;omega : xs.length≤a.H)).trans (by dsimp [Params.D];omega)
noncomputable def joint {σ : Type} (a : Params) (O : Fin 2 × W → StateT σ PMF W) (q : Fin 2 × W) (s : List W × σ) :=
  (O q s.2).map (fun z => let r := result (decide (q.1=1)) q.2 (z.1.take a.R) s.1; (r.1,r.2,z.2))
theorem transaction {σ : Type} (a : Params) (O : Fin 2 × W → StateT σ PMF W) (o : Fin 2) (q : W)
    (n : ℕ) (xs : List W) (hq : q.length≤a.T) (hs : Inv a n xs) :
    Relay.FwdRuns O (a.port o) (Inline.layout q [] (encodeTuple xs)) (fun u =>
      (joint a O (o,q) (xs,u)).map fun z => (Inline.layout q z.1 (encodeTuple z.2.1),z.2.2)) := by
  let P := pre a.D
  let N := a.N o
  let K := 4*nn a.C+4+P.cost+N.cost
  let v := decide (o=1)
  have wid := width_eq (16*(a.D+1))
  change nn a.C=nn (carrier 0)+4096*(16*(a.D+1)) at wid
  have dims : a.T+a.R+a.width≤a.D := by dsimp [Params.D];omega
  have log := space a n xs hs
  have clip : q.take (a.T+1)=q := List.take_of_length_le (by omega)
  have cap : CommitQuery.limit a.C a.R=a.R := Nat.min_eq_left (by omega)
  let out := fun ans : W => let z := result v q (ans.take a.R) xs;PMF.pure (z.1,encodeTuple z.2)
  have h := NonceRouteExchange.step a.C O o a.bank P N (pad_left ..) (a.fits o) a.T a.R K q (encodeTuple xs)
    q (encodeTuple [q,encodeTuple xs]) (by omega) (by omega) (by dsimp [K];omega)
    (by have := P.time_le_cost;dsimp [K];omega) (by have := N.time_le_cost;dsimp [K];omega)
    (by simp [LocalRoutine.input,clip,PRFMAC.length_two,K];omega)
    (by simpa [P,LocalRoutine.input,clip] using prepared a.D q (encodeTuple xs) (by omega) log)
    (by omega) (by rw [PRFMAC.length_two];omega) out (by
      intro ans
      have f := GaloisJournalJob.commit a.D a.H v q (ans.take a.R) xs (by omega) ((List.length_take_le ..).trans (by omega)) log
        (by have := hs.1;omega) (fun w hw => (hs.2 w hw).trans (by omega))
      by_cases hit : needle v q∈xs <;>
        simpa only [N,Params.N,out,v,result,hit,ite_true,ite_false,cap,PMF.pure_map,←encodeTuple_cons] using f) (by
      intro ans z hz
      rw [PMF.mem_support_pure_iff] at hz;subst z
      have ha := List.length_take_le a.R ans
      have dv := GaloisJournalFields.sizes q
      have da := GaloisJournalFields.sizes (ans.take a.R)
      dsimp only [out,result]
      split
      · dsimp;omega
      · cases v <;> simp [delta,GaloisJournalJob.nonce,GaloisJournalJob.entry,encodeTuple_cons,encodeTuple_nil,MultiTapeTM.length_frame] <;> omega)
  simpa [Params.port,P,N,K,out,joint,PMF.map_comp,Function.comp_def,←PMF.bind_pure_comp] using h
end Foundations.GaloisJournalPort
