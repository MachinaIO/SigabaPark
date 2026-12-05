import Definitions.Def_Foundations_SignatureExchangeDriver

/-! # Stateful two-channel transport for signcryption CCA reductions
Each signing or opening request retains its private continuation across
one external call. Both channels share the host's evolving challenge history. -/
namespace Foundations.SigncryptionCCATransport
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM NonceRouteWorkspace
open SignatureExchangeDriver (W Ports Law)
abbrev Channels := Fin 2 → Ports
def limit (p : Channels) (T : ℕ) := T+1+∑ j,((p j).width+(p j).replies+(p j).output)
noncomputable def tapes (p : Channels) := Finset.univ.sup fun j => max (p j).first.tapes (p j).last.tapes
noncomputable def pad (p : Channels) := HashSignS.padM (tapes p)
theorem fits (p : Channels) (j : Fin 2) : (p j).first.tapes≤(pad p).tapes ∧ (p j).last.tapes≤(pad p).tapes :=
  let h:=Finset.le_sup (f:=fun j => max (p j).first.tapes (p j).last.tapes) (Finset.mem_univ j)
  ⟨(le_max_left ..).trans h,(le_max_right ..).trans h⟩
noncomputable def space (p : Channels) (j : Fin 2) (T : ℕ) :=
  4*nn (carrier (limit p T))+4+(p j).first.cost+(p j).last.cost
noncomputable def port (p : Channels) (T : ℕ) (j : Fin 2) :=
  ExchangeRoutine.routine (carrier (limit p T)) j (pad p) (p j).first (p j).last (fits p j).1 (fits p j).2
    T (p j).replies (space p j T) false
noncomputable def clock (p : Channels) (T : ℕ) := ∑ j,(port p T j).time
noncomputable def machine (p : Channels) (A : Machine 2) :=
  InlineFwd.fwdMachine (port p A.time) A [] (clock p A.time) (limit p A.time)

noncomputable def oracle {σ : Type} {p : Channels} {T : ℕ} (h : ∀ j,Law (p j) T) (O : Fin 2 × W → StateT σ PMF W)
    (q : Fin 2 × W) (s : σ) := ((h q.1).request q.2).bind fun x => (O (q.1,x.1) s).bind fun a =>
      ((h q.1).reply x.2 (a.1.take (p q.1).replies)).map fun z => (z,a.2)
noncomputable def joint {σ : Type} {p : Channels} {T : ℕ} (h : ∀ j,Law (p j) T) (O : Fin 2 × W → StateT σ PMF W)
    (q : Fin 2 × W) (s : Unit × σ) := (oracle h O q s.2).map fun z => (z.1,(),z.2)

theorem bounds (p : Channels) (T : ℕ) (j : Fin 2) :
    (p j).width+(p j).replies+(p j).output+T+1≤limit p T := by
  have hh:=Finset.single_le_sum (f:=fun j => (p j).width+(p j).replies+(p j).output) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  unfold limit;omega

theorem transaction {σ : Type} (p : Channels) (T : ℕ) (h : ∀ j,Law (p j) T) (O : Fin 2 × W → StateT σ PMF W)
    (j : Fin 2) (q : W) (hq : q.length≤T) :
    Relay.FwdRuns O (port p T j) (Inline.layout q [] []) (fun s =>
      (joint h O (j,q) ((),s)).map fun z => (Inline.layout q z.1 [],z.2.2)) := by
  let C:=carrier (limit p T)
  have wid : nn C=nn (carrier 0)+4096*limit p T:=width_eq _
  have b:=bounds p T j
  have cut : q.take (T+1)=q:=List.take_of_length_le (by omega)
  have lim : CommitQuery.limit C (p j).replies=(p j).replies:=Nat.min_eq_left (by omega)
  let out:=fun (x : W × W) (a : W) => ((h j).reply x.2 (a.take (p j).replies)).map fun z => (z,([]:W))
  have st:=RandomNonceExchange.step C O j (pad p) (p j).first (p j).last (fits p j).1 (fits p j).2 T (p j).replies
    (space p j T) q [] ((h j).request q) (by omega) (by simp) (by unfold space;dsimp [C];omega)
    (by have :=(p j).first.time_le_cost;unfold space;omega) (by have :=(p j).last.time_le_cost;unfold space;omega)
    (by simp [LocalRoutine.input,cut,space,GGM.length_encodeTuple'];dsimp [C] at wid;omega)
    (by simpa [LocalRoutine.input,cut] using (h j).first q hq)
    (by intro x hx;have hh:=(h j).saved q hq x hx;omega) out
    (by intro x hx a;simpa [lim,out,PMF.map_comp,Function.comp_def] using (h j).last q hq x hx (a.take (p j).replies) (List.length_take_le ..))
    (by intro x hx a r hr;obtain ⟨z,hz,rfl⟩:=(PMF.mem_support_map_iff ..).mp hr
        have hh:=(h j).output q hq x hx _ (List.length_take_le ..) z hz;change z.length<_ ∧ 0<_;omega)
  simpa only [port,C,joint,oracle,out,PMF.map_bind,PMF.map_comp,Function.comp_def] using st

theorem execution {σ : Type} (p : Channels) (A : Machine 2) (h : ∀ j,Law (p j) A.time)
    (O : Fin 2 × W → StateT σ PMF W) (x : W) (s : σ) :
    (machine p A).runWith O x s=A.runWith (oracle h O) x s := by
  have law : (machine p A).runWith O x s=(A.runWith (joint h O) x ((),s)).map (fun z => (z.1,z.2.2)) := by
    apply InlineFwd.runWith_fwdMachine _ A [] _ _ O (fun _ : Unit => []) (fun _ => True) _
    · intro j;exact Finset.single_le_sum (f:=fun j => (port p A.time j).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    · intro j q u hq _;exact transaction p A.time h O j q hq
    · intro j q u s hq hu v hv
      obtain ⟨a,ha,rfl⟩:=(PMF.mem_support_map_iff ..).mp hv
      obtain ⟨z,hz,hr₁⟩:=(PMF.mem_support_bind_iff ..).mp ha
      obtain ⟨a,_,hr₂⟩:=(PMF.mem_support_bind_iff ..).mp hr₁
      obtain ⟨answer,hans,rfl⟩:=(PMF.mem_support_map_iff ..).mp hr₂
      have hh:=(h j).output q hq z hz _ (List.length_take_le ..) answer hans
      have bb:=bounds p A.time j
      exact ⟨trivial,by simp;omega⟩
    · trivial
    · rfl
  apply law.trans
  apply ProbOracleComp.runWith_map_state (joint h O) (oracle h O) Prod.snd _ _ ((),s)
  intro q t;simp only [joint,PMF.map_comp,Function.comp_def];exact PMF.map_id _
end Foundations.SigncryptionCCATransport
