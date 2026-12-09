import Definitions.Def_Foundations_SaltCollisionPorts

/-! # Adaptive raw signing simulator on the TCR challenger

A fixed legal-query ordinal is encoded by a unary countdown in the initial
work tape. The native inliner advances that tape only on accepted messages.
The following joint law covers arbitrary external challenger state. -/
namespace Foundations.SaltCollisionDriver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib CSM Turing
open NonceRouteWorkspace SaltCollisionPorts SaltedTargetRelay

set_option maxRecDepth 4096

structure Inputs where
  p : TCRHash.Params
  b : Signature.Params
  s : Impl Signature.sig
  mode : Bool
  D : Machine
  sk : W
  slots : ℕ
  T : ℕ

def Inputs.size (g : Inputs) := 1+g.slots+g.T+g.p.keyLen+(SaltedCommitTape.dummy g.p).length+
  g.sk.length+(Signature.paramsWord g.b).length+g.D.time

structure Setup extends Inputs where
  signer : Machine
  signer_eq : signer = SaltedChosenSigner.machine b s mode toInputs.size D

noncomputable def setupOf (v : Inputs) : Setup :=
  ⟨v,SaltedChosenSigner.machine v.b v.s v.mode v.size v.D,rfl⟩

abbrev Setup.size (g : Setup) := g.toInputs.size

noncomputable def Setup.first (g : Setup) := pre g.p g.size
noncomputable def Setup.last (g : Setup) := post g.b g.s g.mode g.size g.p.keyLen g.D g.sk
noncomputable def Setup.work (g : Setup) := carrier (g.size+g.signer.time+1)
noncomputable def Setup.space (g : Setup) := 4*nn g.work+4+g.first.cost+g.last.cost
noncomputable def Setup.port (g : Setup) :=
  ExchangeRoutine.routine g.work (ops:=1) 0 (padded g.first g.last) g.first g.last
    (pad_left ..) (pad_right ..) g.T g.p.keyLen g.space false

def flag (g : Setup) (m : W) := decide (TCRHash.IsMsg g.p m)
def take (g : Setup) (st m : W) := flag g m && st.headD false
def next (g : Setup) (st m : W) := if flag g m then st.tail else st

noncomputable def receive (g : Setup) (st m a : W) : PMF (W × W) := batch g.signer g.p.keyLen g.sk
  (a.take g.p.keyLen) (EtMM.flagW (take g st m)) (EtMM.flagW (flag g m)) (next g st m) m

theorem bounds (g : Setup) (st m a : W) (hs : st.length≤g.size) (y : W × W)
    (hy : y∈(receive g st m a).support) : y.2=next g st m ∧ y.1.length≤g.signer.time :=
  batchBound g.signer g.p.keyLen g.sk (a.take g.p.keyLen) (EtMM.flagW (take g st m))
    (EtMM.flagW (flag g m)) (next g st m) m y hy

noncomputable def jointOf {τ : Type} (μ : PMF (W × τ)) (f : W → PMF (W × W)) : PMF (W × W × τ) :=
  μ.bind fun a => (f a.1).map fun y => (y.1,(y.2,a.2))

noncomputable def joint {τ : Type} (g : Setup) (O : Fin 1 × W → StateT τ PMF W)
    (q : Fin 1 × W) (st : W × τ) : PMF (W × W × τ) :=
  jointOf (O (0,(plan g.p st.1 q.2).1) st.2) (receive g st.1 q.2)

theorem transaction {τ : Type} (g : Setup) (O : Fin 1 × W → StateT τ PMF W)
    (st m : W) (hs : st.length≤g.size) (hm : m.length≤g.T) :
    Relay.FwdRuns O g.port (Inline.layout m [] st) (fun u => (joint g O (0,m) (st,u)).map
      fun r => (Inline.layout m r.1 r.2.1,r.2.2)) := by
  have wide := width_eq (g.size+g.signer.time+1)
  change nn g.work = _ at wide
  have hT : g.T≤g.size := by unfold Setup.size Inputs.size;omega
  have hk : g.p.keyLen≤g.size := by unfold Setup.size Inputs.size;omega
  have hd : (SaltedCommitTape.dummy g.p).length≤g.size := by unfold Setup.size Inputs.size;omega
  have hb : 1≤g.size := by unfold Setup.size Inputs.size;omega
  have hm' := hm.trans hT
  have hu : (next g st m).length≤g.size := by unfold next;split <;> simp_all only [List.length_tail] <;> omega
  have hf (x : Bool) : (EtMM.flagW x).length≤g.size := by cases x <;> simp [EtMM.flagW] <;> omega
  have he : m.take (g.T+1)=m := List.take_of_length_le (by omega)
  have lim : CommitQuery.limit g.work g.p.keyLen=g.p.keyLen := Nat.min_eq_left (by omega)
  unfold joint jointOf
  simp only [PMF.map_bind,PMF.map_comp,Function.comp_def]
  apply NonceRouteExchange.step (out:=receive g st m) g.work O 0 (padded g.first g.last) g.first g.last (pad_left ..) (pad_right ..)
    g.T g.p.keyLen g.space m st (plan g.p st m).1 (plan g.p st m).2 (by omega) (by omega)
    (by unfold Setup.space;omega) (by have := Machine.time_le_cost g.first;unfold Setup.space;omega)
    (by have := Machine.time_le_cost g.last;unfold Setup.space;omega)
  · simp [LocalRoutine.input,he,GGM.length_encodeTuple',Setup.space];omega
  · simpa [LocalRoutine.input,he,Setup.first] using preLaw g.p g.size st m hs hm' hd hb
  · dsimp [plan];split <;> omega
  · change (encodeTuple [EtMM.flagW (take g st m),EtMM.flagW (flag g m),next g st m,m]).length<nn g.work
    have h₁ := hf (take g st m);have h₂ := hf (flag g m)
    simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
  · intro a
    rw [lim]
    change (post g.b g.s g.mode g.size g.p.keyLen g.D g.sk).run
      (encodeTuple [a.take g.p.keyLen,EtMM.flagW (take g st m),EtMM.flagW (flag g m),next g st m,m]) = _
    simp only [receive,g.signer_eq]
    exact postLaw g.b g.s g.mode g.size g.p.keyLen g.D g.sk
      (a.take g.p.keyLen) (EtMM.flagW (take g st m)) (EtMM.flagW (flag g m)) (next g st m) m hk
      (by unfold Setup.size Inputs.size;omega) ((List.length_take_le ..).trans hk) (hf _) (hf _) hu hm'
  · intro a r hr
    obtain ⟨eq,h⟩ := bounds g st m a hs r hr
    exact ⟨by omega,by rw [eq];omega⟩

def schedule (j n : ℕ) : W := if n≤j then List.replicate (j-n) false ++ [true] else []
theorem scheduled (j n : ℕ) : (schedule j n).headD false=decide (j=n) ∧ (schedule j n).tail=schedule j (n+1) := by
  rcases lt_trichotomy n j with less|rfl|past
  · obtain ⟨l,hl⟩ : ∃ l,j-n=l+1 := ⟨j-n-1,by omega⟩
    simp [schedule,show n≤j by omega,show n+1≤j by omega,show j≠n by omega,hl,List.replicate_succ,
      show j-(n+1)=l by omega]
  · simp [schedule]
  · simp [schedule,show ¬n≤j by omega,show ¬n+1≤j by omega,show j≠n by omega]

noncomputable def machine (g : Setup) (A : Machine 1) (j : ℕ) :=
  InlineFwd.fwdMachine (fun _ : Fin 1 => g.port) A (schedule j 0) g.port.time g.signer.time

theorem jointBound {τ : Type} (μ : PMF (W × τ)) (f : W → PMF (W × W)) (B L : ℕ)
    (hf : ∀ a y, y∈(f a).support → y.2.length≤B ∧ y.1.length≤L)
    (z : W × W × τ) (hz : z∈(jointOf μ f).support) :
    z.2.1.length≤B ∧ z.1.length≤L := by
  rw [jointOf,PMF.mem_support_bind_iff] at hz
  obtain ⟨a,_,ha⟩ := hz
  rw [PMF.mem_support_map_iff] at ha
  obtain ⟨y,hy,rfl⟩ := ha
  exact hf a.1 y hy

theorem keeps {τ : Type} (g : Setup) (O : Fin 1 × W → StateT τ PMF W)
    (q : Fin 1 × W) (st : W) (u : τ) (hs : st.length≤g.size)
    (r : W × W × τ) (hr : r∈(joint g O q (st,u)).support) :
    r.2.1.length≤g.size ∧ r.1.length≤g.signer.time := by
  have hn : (next g st q.2).length≤g.size := by
    unfold next
    split
    · exact (by rw [List.length_tail];omega : st.tail.length≤st.length).trans hs
    · exact hs
  have each (a : W) (y : W × W) (hy : y∈(receive g st q.2 a).support) :
      y.2.length≤g.size ∧ y.1.length≤g.signer.time :=
    let h := bounds g st q.2 a hs y hy
    ⟨h.1.symm ▸ hn,h.2⟩
  exact jointBound (O (0,(plan g.p st q.2).1) u) (receive g st q.2) g.size g.signer.time each r hr

theorem run {τ : Type} (g : Setup) (O : Fin 1 × W → StateT τ PMF W) (A : Machine 1) (j : ℕ)
    (ht : A.time≤g.T) (hj : j<g.slots) (x : W) (u : τ) :
    (machine g A j).runWith O x u = (A.runWith (joint g O) x (schedule j 0,u)).map fun z => (z.1,z.2.2) := by
  have init : (schedule j 0).length≤g.size := by simp [schedule,Setup.size,Inputs.size];omega
  exact InlineFwd.runWith_fwdMachine (fun _ : Fin 1 => g.port) A (schedule j 0) g.port.time g.signer.time O
    (fun st : W => st) (fun st => st.length≤g.size) (joint g O) (fun _ => le_rfl)
    (fun i m st hm hs => by
      obtain rfl : i=0 := Subsingleton.elim ..
      exact transaction g O st m hs (hm.trans ht))
    (fun i m st t _ hs r hr => keeps g O (i,m) st t hs r hr)
    (schedule j 0) init rfl x u

end Foundations.SaltCollisionDriver
