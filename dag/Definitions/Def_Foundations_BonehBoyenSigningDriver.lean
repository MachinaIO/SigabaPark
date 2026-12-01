import Definitions.Def_Foundations_BonehBoyenJournalPort
import Definitions.Def_Foundations_BLSClosedDriver

/-! A closed one-port signing driver for the fixed-width BB and SG signing
slots. It loads public and private words from its input and runs the original
adaptive machine on the public word. The terminal packet contains its raw
forgery and the complete signed journal in chronological order. -/
namespace Foundations.BonehBoyen.SigningDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib ShamirRoot AdaptiveForgery JournalPort
open Yao.PrepWriter Cascade.PacketRoute Cascade.PacketChain
def rowBound (l r : ℕ) := 4*(l+r)+5
def capacity (N Q l r : ℕ) := 2*(2*N+Q+Q*rowBound l r)+4
def bound (N Q l r T : ℕ) := 4*(capacity N Q l r+N+T+2)
def valid (l r Q : ℕ) (j : Journal) := j.length≤Q ∧ ∀ v∈j,v.1.length=l ∧ v.2.length≤r
private theorem log_len (l r : ℕ) (j : Journal) (h : ∀ v∈j,v.1.length=l ∧ v.2.length≤r) :
    (logWord j).length≤j.length*rowBound l r := by
  induction j with
  | nil => simp [logWord,encodeTuple_nil]
  | cons x j ih =>
    have lens := h x (by simp)
    have hi := ih (fun v hv => h v (by simp [hv]))
    change (encodeTuple (encodeTuple [x.1,x.2]::j.map _)).length≤_
    rw [encodeTuple_cons,List.length_append,length_frame]
    change 2*(encodeTuple [x.1,x.2]).length+1+(logWord j).length≤_
    simp only [PRFMAC.length_two,List.length_cons,Nat.add_mul,Nat.one_mul]
    unfold rowBound at *;omega

theorem sized (pk sk : Word) (N Q l r : ℕ) (j : Journal) (hp : pk.length≤N) (hs : sk.length≤N)
    (good : valid l r Q j) : (encoded pk sk Q j).length≤capacity N Q l r := by
  have hj := (log_len l r j good.2).trans (Nat.mul_le_mul_right _ good.1)
  simp [encoded,store,GGM.length_encodeTuple',capacity];omega

def emit (B : ℕ) (fetch : Bool) :=
  if fetch then tuple [field B 2,tuple [field B 2,field B 3,field B 4,field B 5]] else tuple [field B 1,field B 5]
noncomputable def access (B : ℕ) (fetch : Bool) := chain (BLSQuotaPorts.openState B)
  fun n => route n [1,2,3,4,5] (emit n fetch)

theorem access_run (B : ℕ) (fetch : Bool) (q pk sk tok log : Word)
    (fit : (encodeTuple [q,store pk sk tok log]).length≤B) :
    (access B fetch).M.run (encodeTuple [q,store pk sk tok log])=
      PMF.pure (if fetch then encodeTuple [pk,store pk sk tok log] else encodeTuple [q,log]) := by
  have h := BLSQuotaPorts.openState_run B q (store pk sk tok log) fit
  have eq : encodeTuple [q]++store pk sk tok log=encodeTuple [q,pk,sk,tok,log] := by simp [store,encodeTuple_cons,encodeTuple_nil]
  rw [eq] at h
  apply pure_chain _ _ _ _ h
  intro hh
  let ws := [q,pk,sk,tok,log]
  let n := (BLSQuotaPorts.openState B).bound
  have f (v : Word) (hv : v∈ws) := List.take_of_length_le ((field_len _ _ hv).trans hh)
  rw [route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl hh]
  cases fetch <;> simp (config:={decide:=true}) [emit,value_tuple,field,slice,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,
    f q (by simp [ws]),f pk (by simp [ws]),f sk (by simp [ws]),f tok (by simp [ws]),f log (by simp [ws]),store]

noncomputable def stages (p : Signature.Params) (l Q N : ℕ) (S : Stage) (A : Machine 1) : BLSClosedDriver.Stages 1 :=
  let r := S.M.time
  let C := capacity N Q l r
  let B := bound N Q l r A.time
  ⟨GGMHM.idM C,Fin.lastCases (access B true).M (fun _ => (port p l B S).M),(access B false).M,N,C,N+r⟩
noncomputable def machine (p : Signature.Params) (l Q N : ℕ) (S : Stage) (A : Machine 1) :=
  BLSClosedDriver.machine (stages p l Q N S A) A
def trace (z : Word × Journal) := encodeTuple [z.1,logWord z.2]

theorem run (p : Signature.Params) (l Q N : ℕ) (S : Stage) (A : Machine 1) (pk sk : Word)
    (hp : pk.length≤N) (hs : sk.length≤N) (width : ∀ m, Signature.IsMsg p m ↔ m.length=l)
    (D : Word → PMF Word) (actual : ∀ m, Signature.IsMsg p m →
      S.M.run (encodeTuple [Signature.paramsWord p,sk,m])=(D m).map fun y => encodeTuple [y]) :
    (machine p l Q N S A).run (encoded pk sk Q [])=(A.runWith (oracle p Q D) pk []).map trace := by
  let r := S.M.time
  let st := stages p l Q N S A
  let B := bound N Q l r A.time
  let E := encoded pk sk Q
  let O : Fin 2 × Word → StateT Journal PMF Word := fun (q : Fin 2 × Word) (j : Journal) =>
    Fin.lastCases (PMF.pure (pk,j)) (fun i : Fin 1 => oracle p Q D (i,q.2) j) q.1
  have init : valid l r Q [] := by simp [valid]
  have cap (j : Journal) (ok : valid l r Q j) := sized pk sk N Q l r j hp hs ok
  have pack (q : Word) (j : Journal) (ok : valid l r Q j) (len : q.length≤A.time+1) :
      (encodeTuple [q,E j]).length≤B := by
    have := cap j ok
    rw [PRFMAC.length_two];dsimp [B,bound,E];omega
  have small (q : Word) (ok : Signature.IsMsg p q) (y : Word) (hy : y∈(D q).support) : y.length≤r := by
    have mem : encodeTuple [y]∈(S.M.run (encodeTuple [Signature.paramsWord p,sk,q])).support := by
      rw [actual q ok];exact (PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩
    have := MLoop.length_le_time_of_mem_run _ _ _ mem
    simp [encodeTuple_cons,encodeTuple_nil] at this;dsimp [r];omega
  have keep (q : Word) (j : Journal) (ok : valid l r Q j) (z : Word × Journal) (hz : z∈(oracle p Q D (0,q) j).support) :
      valid l r Q z.2 ∧ z.1.length≤r := by
    by_cases legal : Signature.IsMsg p q ∧ j.length<Q
    · rw [oracle,if_pos legal] at hz
      obtain ⟨y,hy,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
      have sy := small q legal.1 y hy
      refine ⟨⟨by simp;omega,?_⟩,sy⟩
      intro v hv
      rcases List.mem_append.mp hv with old | new
      · exact ok.2 _ old
      · obtain rfl := List.mem_singleton.mp new;exact ⟨(width q).1 legal.1,sy⟩
    · simp only [oracle,legal,ite_false,PMF.mem_support_pure_iff] at hz
      subst z;exact ⟨ok,Nat.zero_le _⟩
  have source := BLSClosedDriver.law st A (E []) (PMF.pure []) E (valid l r Q) O
    (by rw [PMF.pure_map];exact GGMHM.run_idM _ _ (cap [] init))
    (by simpa using init) cap (by
      intro o q j hq hj
      have hlen : q.length≤A.time+1 := by change q.length≤0+(A.time+1) at hq;simpa using hq
      refine Fin.lastCases ?_ (fun i => ?_) o
      · simp only [st,stages,Fin.lastCases_last,O,PMF.pure_map]
        exact access_run B true q pk sk _ _ (pack q j hj hlen)
      · have hi : i=0 := Subsingleton.elim ..;subst i
        simp only [st,stages,Fin.lastCases_castSucc,O]
        exact JournalPort.run p l B Q S pk sk q j width D actual (pack q j hj hlen))
    (by
      intro o q j _ hj
      refine Fin.lastCases ?_ (fun i => ?_) o
      · intro z hz;simp only [O,Fin.lastCases_last,PMF.mem_support_pure_iff] at hz;subst z;exact ⟨hj,hp.trans (Nat.le_add_right ..)⟩
      · intro z hz
        have hi : i=0 := Subsingleton.elim ..;subst i
        have hz' := keep q j hj z (by simpa only [O,Fin.lastCases_castSucc] using hz)
        exact ⟨hz'.1,hz'.2.trans (Nat.le_add_left ..)⟩)
    (by intro j _ z hz;simp only [O,Fin.lastCases_last,PMF.mem_support_pure_iff] at hz;subst z;exact hp)
  simp only [PMF.pure_bind,O,Fin.lastCases_last,Fin.lastCases_castSucc] at source
  apply source.trans
  rw [PMF.map]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  have hj := ProbOracleComp.runWith_invariant (oracle p Q D) (valid l r Q)
    (fun q j hj y j' hy => (keep q.2 j hj (y,j') hy).1) (A.machine.runOracle A.time pk) [] init z.1 z.2 hz
  have hw := Turing.MultiTapePTM.length_output_runOracle_le A.machine (oracle p Q D) A.time pk z.1 [] z.2 hz
  exact access_run B false z.1 pk sk _ _ (pack _ _ hj (hw.trans (Nat.le_succ _)))

theorem uniform : ∃ K d : ℕ, ∀ (p : Signature.Params) (l Q N : ℕ) (S : Stage) (A : Machine 1),
    (machine p l Q N S A).cost≤K*(BLSClosedDriver.size ⟨1,by decide,stages p l Q N S A,A⟩+1)^d := by
  obtain ⟨K,d,h⟩ := BLSClosedDriver.total
  exact ⟨K,d,fun p l Q N S A => h ⟨1,by decide,stages p l Q N S A,A⟩⟩
end Foundations.BonehBoyen.SigningDriver
