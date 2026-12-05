import Definitions.Def_Foundations_SigChallengeIDPublicSign

/-! # Initialize a verifier from the primitive input and mount it beside the signing oracle -/
namespace Foundations.SigChallengeIDPublicMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine GlueP GGMHM ElGamalM EtMR
open SigChallengeIDControlPorts (W)
open MultiTapeTM (frame)
open ThresholdSetupPacket (table)

def installed (pw : W) (skip V : ℕ) (q : W) := frame pw++(q.drop skip).take V
def setup (pw : W) (skip V : ℕ) : Prog 42 :=
  .prim (.clear 2) ⨾ .prim (.copy 3 0) ⨾ dropL 3 skip ⨾ NumberKit.emitW 2 (frame pw) ⨾ appendP 2 3 V ⨾ .prim (.clear 3)

theorem init (pw : W) (skip V : ℕ) (q st : W) :
    (setup pw skip V).run (table q [] st)=table q [] (installed pw skip V q) := by
  simp only [setup,run_seq,run_prim,Prim.apply,run_dropL,NumberKit.run_emitW,run_appendP (by decide : (2:Fin 42)≠3)]
  funext i;fin_cases i <;> rfl

theorem supported (pw base vk : W) (V : ℕ) (h : (frame vk).length≤V) :
    installed pw (frame base).length V (encodeTuple [base,vk])=encodeTuple [pw,vk] := by
  simp [installed,encodeTuple_cons,encodeTuple_nil,List.take_of_length_le h]

def capacity (pw : W) (V : ℕ) := (frame pw).length+V
theorem pref_le (pw : W) (skip V : ℕ) (q : W) : (installed pw skip V q).length≤capacity pw V := by
  simp only [installed,capacity,List.length_append];gcongr;exact List.length_take_le ..

theorem flags (pw : W) (skip V : ℕ) : (setup pw skip V).LoopFree ∧ (setup pw skip V).CoinFree := by
  have a := cf_dropL (3:Fin 42) skip
  have b := NumberKit.coinFree_emitW (2:Fin 42) (frame pw)
  have c := coinFree_appendP (2:Fin 42) 3 V
  refine ⟨by simp [setup,LoopFree,lf_dropL,DHM.lf_emitW,loopFree_appendP],?_⟩
  simp only [CoinFree] at *;simp only [setup,coinFreeB,a,b,c,Bool.true_and]

noncomputable def driver (A : Machine 2) (V : ℕ) := InSubmit.submit (ThresholdOracleClock.machine A) V
noncomputable def family (M : Machine) (pw : W) (skip V T L : ℕ) : Fin 3 → Relay.FwdRoutine (nT M) 1 :=
  let K := capacity pw V
  ![SigChallengeIDPublicSign.routine M T L K,SigChallengeIDPublicPort.routine M T K,
    ThresholdPaddedPort.routine 1 M T (T+K) (setup pw skip V)]
noncomputable def machine (M : Machine) (pw : W) (skip V L : ℕ) (A : Machine 2) :=
  let D := driver A V
  let H := family M pw skip V D.time L
  InlineFwd.fwdMachine H D [] (∑ i,(H i).time) (L+1)

noncomputable def channels {U : Type} (O : Fin 1 × W → StateT U PMF W) (M : Machine) (pre : W) (L : ℕ)
    (arg : Fin 2 × W) : StateT U PMF W := fun u =>
  if arg.1=0 then (O (0,arg.2) u).map fun r => (r.1.take L,r.2)
  else (M.run (pre++arg.2)).map fun w => (SigChallengeIDPublicPort.answer w,u)

noncomputable def joint {U : Type} (O : Fin 1 × W → StateT U PMF W) (M : Machine) (pw : W) (skip V L : ℕ)
    (arg : Fin 3 × W) : StateT (W × U) PMF W := fun (st,u) =>
  Fin.lastCases (PMF.pure ([],installed pw skip V arg.2,u)) (fun i =>
    (channels O M st L (i,arg.2) u).map fun r => (r.1,st,r.2)) arg.1

theorem run {U : Type} (O : Fin 1 × W → StateT U PMF W) (M : Machine) (pw : W)
    (skip V L : ℕ) (A : Machine 2) (x : W) (u : U) (hx : x.length≤V) :
    (machine M pw skip V L A).runWith O x u=A.runWith (channels O M (installed pw skip V x) L) x u := by
  let D := driver A V
  let T := D.time
  let K := capacity pw V
  let H := family M pw skip V T L
  let J := joint O M pw skip V L
  have phys (i : Fin 3) (q st : W) (hq : q.length≤T) (hs : st.length≤K) :
      Relay.FwdRuns O (H i) (Inline.layout q [] st) (fun t =>
        (J (i,q) (st,t)).map fun r => (Inline.layout q r.1 r.2.1,r.2.2)) := by
    fin_cases i
    · have h := SigChallengeIDPublicSign.runs O M T L K q st hq hs
      change Relay.FwdRuns O _ _ (fun t => ((((O (0,q) t).map _).map _).map _))
      simp only [PMF.map_comp,Function.comp_def];exact h
    · have h := SigChallengeIDPublicPort.runs O M T K q st hq hs
      change Relay.FwdRuns O _ _ (fun t => ((((M.run (st++q)).map _).map _).map _))
      simp only [PMF.map_comp,Function.comp_def];exact h
    · have h := ThresholdPaddedPort.runs O M T (T+K) (setup pw skip V) (flags ..).1 (flags ..).2 q st _ _ hq
          (by omega) (by omega) (init pw skip V q st)
      change Relay.FwdRuns O _ _ (fun t => (PMF.pure (([] : W),installed pw skip V q,t)).map _)
      simp only [PMF.pure_map];exact h
  have inv (i : Fin 3) (q st : W) (t : U) (_ : q.length≤T) (hs : st.length≤K) :
      ∀ r∈(J (i,q) (st,t)).support,r.2.1.length≤K ∧ r.1.length≤L+1 := by
    intro r hr
    fin_cases i
    · change r∈(((O (0,q) t).map _).map _).support at hr
      obtain ⟨_,hv,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
      exact ⟨hs,(List.length_take_le L v.1).trans (Nat.le_succ _)⟩
    · change r∈(((M.run (st++q)).map _).map _).support at hr
      obtain ⟨_,hv,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hv
      exact ⟨hs,by simp [SigChallengeIDPublicPort.answer]⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨pref_le ..,Nat.zero_le _⟩
  have law := InlineFwd.runWith_fwdMachine H D [] _ _ O id (fun st : W => st.length≤K) J
    (fun i => Finset.single_le_sum (fun j _ => Nat.zero_le ((H j).time)) (Finset.mem_univ i))
    phys inv [] (Nat.zero_le _) rfl x u
  refine law.trans ?_
  change ((InSubmit.submit (ThresholdOracleClock.machine A) V).runWith J x ([],u)).map _=_
  rw [InSubmit.runWith_submit_le _ _ _ _ hx _ (fun r _ => ThresholdOracleClock.halts A _ x r.2)]
  change ((PMF.pure (([] : W),installed pw skip V x,u)).bind _).map _=_
  rw [PMF.pure_bind,ThresholdOracleClock.law]
  let pre := installed pw skip V x
  let base := channels O M pre L
  let f (t : U) := (pre,t)
  have he := SchnorrID.runWith_stateMap_inv base (fun q : Fin 2 × W => J (q.1.castSucc,q.2)) f (fun _ => True)
    (fun q s _ => by simp [J,joint,Fin.lastCases_castSucc,base,f]) (fun _ _ _ _ _ => trivial)
    (A.machine.runOracle A.time x) u trivial
  change A.runWith _ x (pre,u)=(A.runWith base x u).map _ at he
  rw [he,PMF.map_comp]
  exact PMF.map_id _

end Foundations.SigChallengeIDPublicMachine
