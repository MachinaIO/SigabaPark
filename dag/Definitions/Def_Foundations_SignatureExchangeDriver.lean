import Definitions.Def_Foundations_RandomNonceExchange
import Definitions.Def_Foundations_NonceRouteWorkspace

/-! # Adaptive tape driver for a sampled signing request and a private continuation

A request port emits the external query together with the saved fields. The
answer port consumes the bounded external answer and those fields. The same
stateful host runs throughout the original attacker's execution. -/
namespace Foundations.SignatureExchangeDriver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM NonceRouteWorkspace
abbrev W := List Bool

structure Ports where
  first : Machine
  last : Machine
  width : ℕ
  replies : ℕ
  output : ℕ

def span (p : Ports) (T : ℕ) := p.width+p.replies+p.output+T+1
noncomputable def work (p : Ports) (T : ℕ) := carrier (span p T)
noncomputable def space (p : Ports) (T : ℕ) := 4*nn (work p T)+4+p.first.cost+p.last.cost
noncomputable def port (p : Ports) (T : ℕ) :=
  ExchangeRoutine.routine (work p T) (ops:=1) 0 (padded p.first p.last) p.first p.last (pad_left ..) (pad_right ..)
    T p.replies (space p T) false
noncomputable def machine (p : Ports) (A : Machine 1) :=
  let H := port p A.time
  InlineFwd.fwdMachine (fun _ : Fin 1 => H) A [] H.time p.output

structure Law (p : Ports) (T : ℕ) where
  request : W → PMF (W × W)
  reply : W → W → PMF W
  first : ∀ q,q.length≤T → p.first.run (encodeTuple [[],q])=(request q).map (fun x => encodeTuple [x.1,x.2])
  saved : ∀ q,q.length≤T → ∀ x∈(request q).support,x.1.length≤p.width ∧ x.2.length≤p.width
  last : ∀ q,q.length≤T → ∀ x∈(request q).support,∀ a:W, a.length≤p.replies →
    p.last.run (MultiTapeTM.frame a ++ x.2)=(reply x.2 a).map fun r => encodeTuple [r,[]]
  output : ∀ q,q.length≤T → ∀ x∈(request q).support,∀ a:W,a.length≤p.replies →
    ∀ r∈(reply x.2 a).support,r.length≤p.output

noncomputable def oracle {σ : Type} {p T} (h : Law p T) (O : Fin 1 × W → StateT σ PMF W)
    (q : Fin 1 × W) (u : σ) :=
  (h.request q.2).bind fun x => (O (0,x.1) u).bind fun a =>
    (h.reply x.2 (a.1.take p.replies)).map fun r => (r,a.2)
noncomputable def joint {σ : Type} {p T} (h : Law p T) (O : Fin 1 × W → StateT σ PMF W)
    (q : Fin 1 × W) (u : Unit × σ) := (oracle h O q u.2).map fun z => (z.1,(),z.2)

theorem transaction {σ : Type} (p : Ports) (T : ℕ) (h : Law p T) (O : Fin 1 × W → StateT σ PMF W)
    (q : W) (hq : q.length≤T) :
    Relay.FwdRuns O (port p T) (Inline.layout q [] [])
      (fun u => (joint h O (0,q) ((),u)).map fun r => (Inline.layout q r.1 [],r.2.2)) := by
  have wide : nn (work p T)=nn (carrier 0)+4096*span p T := width_eq _
  have nT : T+1≤span p T := by unfold span;omega
  have nr : p.replies≤span p T := by unfold span;omega
  have nw : p.width≤span p T := by unfold span;omega
  have no : p.output≤span p T := by unfold span;omega
  have cut : q.take (T+1)=q := List.take_of_length_le (by omega)
  have lim : CommitQuery.limit (work p T) p.replies=p.replies := Nat.min_eq_left (by omega)
  let out := fun (x : W × W) (a : W) => (h.reply x.2 (a.take p.replies)).map fun z => (z,([] : W))
  have st := RandomNonceExchange.step (work p T) O 0 (padded p.first p.last) p.first p.last (pad_left ..) (pad_right ..)
    T p.replies (space p T) q [] (h.request q) (by omega) (by simp) (by unfold space;omega)
    (by have := Machine.time_le_cost p.first;unfold space;omega) (by have := Machine.time_le_cost p.last;unfold space;omega)
    (by simp [LocalRoutine.input,cut,space,GGM.length_encodeTuple'];omega)
    (by simpa only [LocalRoutine.input,Bool.false_eq_true,ite_false,cut] using h.first q hq)
    (by intro x hx;have hh := h.saved q hq x hx;omega) out
    (by intro x hx a;simpa only [lim,out,PMF.map_comp,Function.comp_def] using h.last q hq x hx (a.take p.replies) (List.length_take_le ..))
    (by intro x hx a r hr;obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
        have hh := h.output q hq x hx _ (List.length_take_le ..) z hz
        change z.length < _ ∧ 0 < _;omega)
  simpa only [port,joint,oracle,out,PMF.map_bind,PMF.map_comp,Function.comp_def] using st

theorem run {σ : Type} (p : Ports) (A : Machine 1) (h : Law p A.time)
    (O : Fin 1 × W → StateT σ PMF W) (x : W) (u : σ) :
    (machine p A).runWith O x u=A.runWith (oracle h O) x u := by
  have h₀ : (machine p A).runWith O x u=
      (A.runWith (joint h O) x ((),u)).map fun z => (z.1,z.2.2) := by
    apply InlineFwd.runWith_fwdMachine _ A [] _ _ O (fun _ : Unit => []) (fun _ => True) _
    · intro _;rfl
    · rintro i q ⟨⟩ hq _
      obtain rfl : i=0 := Subsingleton.elim ..
      exact transaction p _ h O q hq
    · intro i q s t hq _ z hz
      simp only [joint,oracle,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hz
      obtain ⟨_,⟨v,hv,a,_,r,hr,rfl⟩,rfl⟩ := hz
      exact ⟨trivial,h.output q hq v hv _ (List.length_take_le ..) r hr⟩
    · trivial
    · rfl
  have eq := ProbOracleComp.runWith_map_state (oracle h O) (joint h O) (fun s : σ => ((),s))
    (fun _ _ => rfl) (A.machine.runOracle A.time x) u
  change _=A.runWith _ x ((),u) at eq
  rw [h₀,←eq,PMF.map_comp];exact PMF.map_id _

noncomputable def budget (T width replies output firstCost lastCost : ℕ) :=
  let n := width+replies+output+T+1
  let Y := 4*(nn (carrier 0)+4096*n)+4+firstCost+lastCost+output
  RedJointCost.factorFor 1 1*Y^20

theorem cost (p : Ports) (A : Machine 1) : (machine p A).cost≤
    budget A.time p.width p.replies p.output p.first.cost p.last.cost*A.cost := by
  let H := port p A.time
  let Y := space p A.time+p.output
  have he : nn (work p A.time)=nn (carrier 0)+4096*span p A.time := width_eq _
  have ht : A.time≤nn (work p A.time) := by unfold span at he;omega
  have one : 1≤Y := by unfold Y space;omega
  have hn : nn (work p A.time)≤Y := by unfold Y space;omega
  have hp : p.first.cost≤Y := by unfold Y space;omega
  have hs : p.last.cost≤Y := by unfold Y space;omega
  have hr := RedJointCost.exchange (work p A.time) (ops:=1) 0 (padded p.first p.last) p.first p.last (pad_left ..) (pad_right ..) A.time p.replies (space p A.time) Y false one hn (ht.trans hn) (Nat.le_add_right ..) hp hs
  have tk : 3^max p.first.tapes p.last.tapes≤Y := by
    rcases le_total p.first.tapes p.last.tapes with h|h
    · rw [max_eq_right h];exact (EtMR.pow_tapes_le _).trans hs
    · rw [max_eq_left h];exact (EtMR.pow_tapes_le _).trans hp
  have b := RedJointCost.factorFor_le (fun _ : Fin 1 => H) H.time p.output Y one tk (fun _ => hr.2) hr.1 (Nat.le_add_left ..)
  have factor : budget A.time p.width p.replies p.output p.first.cost p.last.cost=RedJointCost.factorFor 1 1*Y^20 := by simp only [budget,Y,space,he,span]
  rw [factor]
  exact (InlineFwd.cost_fwdMachine_le ..).trans (Nat.mul_le_mul_right _ b)
end Foundations.SignatureExchangeDriver
