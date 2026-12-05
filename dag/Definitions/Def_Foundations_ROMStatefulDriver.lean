import Definitions.Def_Foundations_OPRFOneMorePairResult
import Definitions.Def_Foundations_ThresholdGSPrivatePorts

/-! # Compiling stateful ROM reduction drivers
A local channel executes a supplied tape on the private state and request.
An ordinary-host channel prepares one external request and a continuation,
then resumes from the actual host answer. Every branch shares the same
private register. The compiled machine has exactly the ordinary host ports. -/
namespace Foundations.ROMStatefulDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing CSM MRoutine EtMR ROM
open NonceRouteWorkspace
variable {a e : ℕ}
structure Op (e : ℕ) where
  channel : Option (Fin e)
  before : Machine
  after : Machine

def localM (M : Machine) : Op e := ⟨none,M,M⟩
def exchange (ch : Fin e) (prep post : Machine) : Op e := ⟨some ch,prep,post⟩
abbrev Plan (a e : ℕ) := Fin a → Op e
noncomputable def headM (F : Plan a e) (i : Fin a) := OPRFOneMorePairResult.machine (F i).before
noncomputable def tailM (F : Plan a e) (i : Fin a) := OPRFOneMorePairResult.machine (F i).after
noncomputable def width (F : Plan a e) (T L : ℕ) (init : Word) :=
  T+L+init.length+(∑ i,((headM F i).cost+(tailM F i).cost))+10
noncomputable def tapes (F : Plan a e) := ∑ i,((headM F i).tapes+(tailM F i).tapes)
noncomputable def pad (F : Plan a e) := HashSignS.padM (tapes F)
theorem limits (F : Plan a e) (i : Fin a) (T L : ℕ) (init : Word) :
    (headM F i).cost≤width F T L init ∧ (tailM F i).cost≤width F T L init ∧
    (headM F i).tapes≤(pad F).tapes ∧ (tailM F i).tapes≤(pad F).tapes := by
  have c := Finset.single_le_sum (f:=fun j => (headM F j).cost+(tailM F j).cost)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have t := Finset.single_le_sum (f:=fun j => (headM F j).tapes+(tailM F j).tapes)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  change _ ∧ _ ∧ _≤tapes F ∧ _≤tapes F
  unfold width tapes;omega

noncomputable def space (b : ℕ) := 4*nn (carrier b)+4+b
noncomputable def ports (F : Plan a e) (T L : ℕ) (init : Word) (i : Fin a) :=
  let b:=width F T L init
  let h:=limits F i T L init
  match (F i).channel with
  | none => LocalRoutine.routine (carrier b) e (pad F) (headM F i) h.2.2.1 T (space b) false
  | some ch => ExchangeRoutine.routine (carrier b) ch (pad F) (headM F i) (tailM F i) h.2.2.1 h.2.2.2 T L (space b) false

noncomputable def clock (F : Plan a e) (T L : ℕ) (init : Word) := ∑ i,(ports F T L init i).time
noncomputable def machine (F : Plan a e) (A : Machine a) (L : ℕ) (init : Word) : Machine e :=
  InlineFwd.fwdMachine (m:=42+mTapes (pad F)) (ports F A.time L init) A init (clock F A.time L init) (width F A.time L init)

theorem cost (F : Plan a e) (A : Machine a) (L : ℕ) (init : Word) :
    (machine F A L init).cost ≤
      (InlineFwd.fwdFactor0 (ports F A.time L init) (clock F A.time L init) (width F A.time L init) init.length *
       InlineFwd.wsFactor init.length) * A.cost :=
  InlineFwd.cost_fwdMachine_le (ports F A.time L init) A init _ _

variable {σ : Type}
noncomputable def host (F : Plan a e) (L : ℕ) (O : Fin e × Word → StateT σ PMF Word)
    (z : Fin a × Word) (u : Word × σ) : PMF (Word × Word × σ) :=
  let μ := OPRFOneMorePairResult.effect (F z.1).before (encodeTuple [u.1,z.2])
  match (F z.1).channel with
  | none => μ.map fun r => (r.1,r.2,u.2)
  | some ch => μ.bind fun p => (O (ch,p.1) u.2).bind fun y =>
    (OPRFOneMorePairResult.effect (F z.1).after (MultiTapeTM.frame (y.1.take L) ++ p.2)).map fun r => (r.1,r.2,y.2)

theorem sizes (M : Machine) (x : Word) (r : Word × Word) (h : r∈(OPRFOneMorePairResult.effect M x).support) :
    r.1.length≤(OPRFOneMorePairResult.machine M).cost ∧ r.2.length≤(OPRFOneMorePairResult.machine M).cost := by
  have mem : encodeTuple [r.1,r.2]∈((OPRFOneMorePairResult.machine M).run x).support := by
    rw [OPRFOneMorePairResult.law]
    exact (PMF.mem_support_map_iff ..).mpr ⟨r,h,rfl⟩
  have len := (ElGamalM.length_le_time_of_mem _ _ _ mem).trans (Machine.time_le_cost _)
  rw [PRFMAC.length_two] at len
  omega

theorem route (F : Plan a e) (T L : ℕ) (init : Word) (O : Fin e × Word → StateT σ PMF Word)
    (i : Fin a) (q s : Word) (hq : q.length≤T) (hs : s.length≤width F T L init) :
    Relay.FwdRuns O (ports F T L init i) (Inline.layout q [] s) (fun u =>
      (host F L O (i,q) (s,u)).map (fun r => (Inline.layout q r.1 r.2.1,r.2.2))) := by
  let b:=width F T L init
  have h := limits F i T L init
  have hT : T+L+1≤b := by dsimp [b,width];omega
  have wide : 8*b+8≤nn (carrier b) := by rw [width_eq];dsimp [b,width];omega
  have cut : q.take (T+1)=q := List.take_of_length_le (by omega)
  have slim : CommitQuery.limit (carrier b) L=L := Nat.min_eq_left (by omega)
  let μ := OPRFOneMorePairResult.effect (F i).before (encodeTuple [s,q])
  have fit (r) (hr : r∈μ.support) : r.1.length<nn (carrier b) ∧ r.2.length<nn (carrier b) := by
    obtain ⟨x,y⟩ := sizes _ _ r hr
    change r.1.length≤(headM F i).cost at x
    change r.2.length≤(headM F i).cost at y
    omega
  have head : (headM F i).run (LocalRoutine.input false s (q.take (T+1)))=μ.map (fun r => encodeTuple [r.1,r.2]) := by
    rw [cut];exact OPRFOneMorePairResult.law .. 
  cases ch : (F i).channel with
  | none =>
    have law := LocalRoutine.runs_step (carrier b) O (pad F) (headM F i) h.2.2.1 T (space b) q s (by omega) (by omega)
      (by unfold space;omega) ((headM F i).time_le_cost.trans (h.1.trans (by unfold space;omega)))
      (by simp [LocalRoutine.input,cut,GGM.length_encodeTuple',space];omega) μ head fit
    simpa only [ports,ch,host,PMF.map_comp,Function.comp_def,μ] using law
  | some op =>
    let out := fun (z : Word × Word) (a : Word) => OPRFOneMorePairResult.effect (F i).after (MultiTapeTM.frame (a.take L)++z.2)
    have law := ThresholdHostedBatch.transaction (carrier b) O op (pad F) (headM F i) (tailM F i) h.2.2.1 h.2.2.2 T L (space b)
      q s (by omega) (by omega) (by unfold space;omega)
      ((headM F i).time_le_cost.trans (h.1.trans (by unfold space;omega)))
      ((tailM F i).time_le_cost.trans (h.2.1.trans (by unfold space;omega)))
      (by simp [LocalRoutine.input,cut,GGM.length_encodeTuple',space];omega)
      μ Prod.fst Prod.snd out head fit
      (by intro z _ a;rw [slim];exact OPRFOneMorePairResult.law ..)
      (by intro z _ a r hr;obtain ⟨x,y⟩ := sizes _ _ r hr
          change r.1.length≤(tailM F i).cost at x;change r.2.length≤(tailM F i).cost at y;omega)
    simpa only [ports,ch,host,PMF.map_bind,PMF.map_comp,Function.comp_def,μ,out] using law

theorem run (F : Plan a e) (A : Machine a) (L : ℕ) (init x : Word) (O : Fin e × Word → StateT σ PMF Word) (u : σ) :
    (machine F A L init).runWith O x u=(A.runWith (host F L O) x (init,u)).map (fun r => (r.1,r.2.2)) := by
  let b:=width F A.time L init
  apply InlineFwd.runWith_fwdMachine (m:=42+mTapes (pad F)) _ _ _ _ b O id (fun s : Word => s.length≤b)
    (host F L O) _ (fun i q s hq hs => route F A.time L init O i q s hq hs) _ init ?_ rfl
  · intro i;exact Finset.single_le_sum (f:=fun j => (ports F A.time L init j).time) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  · intro i q s t hq hs r hr
    have h := limits F i A.time L init
    cases ch : (F i).channel with
    | none =>
      simp only [host,ch,PMF.mem_support_map_iff] at hr
      obtain ⟨v,hv,rfl⟩ := hr
      obtain ⟨x,y⟩ := sizes _ _ v hv
      exact ⟨y.trans h.1,x.trans h.1⟩
    | some op =>
      simp only [host,ch,PMF.mem_support_bind_iff,PMF.mem_support_map_iff] at hr
      obtain ⟨_,_,_,_,v,hv,rfl⟩ := hr
      obtain ⟨x,y⟩ := sizes _ _ v hv
      exact ⟨y.trans h.2.1,x.trans h.2.1⟩
  · dsimp [b,width];omega

end Foundations.ROMStatefulDriver
