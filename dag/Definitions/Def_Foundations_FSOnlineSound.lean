import Definitions.Def_Foundations_FSSoundDispatch

/-! # Native one-session Fiat–Shamir dispatcher including the final verifier call
The guest's output triggers the last verifier service even on timeout. Tagging
the last service captures proofs whose address the guest never queried. The
external verifier is invoked only at the selected fresh address. The complete
ROM state and the recorded address/challenge are preserved. -/
namespace Foundations.FSOnlineSound
open Cslib SigabaNeo ROM FSSavedRun FSHistorySound FSSoundDispatch FiatShamirROMSound FSFinalPort
open scoped ENNReal

noncomputable def terminal (h : ROM.Params) (A : Machine 1) (v : Word → PMF Word) (sel : Bool) (w : Word) (s : St) :=
  (ProbOracleComp.runWith (reply h v sel) (FSNativeSession.finish w) s).map (fun r => ((pack r.1).take (cap h A),r.2))

noncomputable def service (h : ROM.Params) (A : Machine 1) (v : Word → PMF Word) (q : Fin 2 × Word) (s : St) :=
  match q.2.reverse with
  | _::sel::ws => if q.1=0 then reply h v sel (0,ws.reverse) s else terminal h A v sel ws.reverse s
  | _ => PMF.pure ([],s)

theorem wire (h : ROM.Params) (A : Machine 1) (v : Word → PMF Word) {j : ℕ} (r : Fin (j+2))
    (o : Fin 2) (w : Word) (s : St) :
    service h A v (o,w++FSPhaseDispatch.tag r) s=if o=0 then reply h v (decide (r.val=1)) (0,w) s
      else terminal h A v (decide (r.val=1)) w s := by simp [service,FSPhaseDispatch.tag]

variable (h : ROM.Params) (A : Machine 1) (v : Word → PMF Word)
noncomputable def one (j : ℕ) := FSPhaseDispatch.host j (0 : Fin 1) (tagged h v)
noncomputable def two (j : ℕ) := FSPhaseDispatch.host j (0 : Fin 2) (service h A v)

theorem ordinary (j : ℕ) : (fun q : Fin 1 × Word => two h A v j (q.1.castSucc,q.2))=one h v j := by
  funext q s;obtain ⟨o,w⟩ := q;obtain rfl : o=0 := Subsingleton.elim ..
  obtain ⟨r,s⟩ := s
  unfold one two FSPhaseDispatch.host
  rw [wire,at_tag h v r (0,w) s];rfl

theorem last (j : ℕ) (w : Word) (s : Fin (j+2) × St) :
    ((two h A v j (Fin.last 1,w) s).map (fun r => (r.1,r.2.2))) =
    (ProbOracleComp.runWith (one h v j) (FSNativeSession.finish w) s).map
      (fun r => ((pack r.1).take (cap h A),r.2.2)) := by
  obtain ⟨r,s⟩ := s;unfold two FSPhaseDispatch.host;rw [wire]
  simp only [show (Fin.last 1 : Fin 2)≠0 by decide,ite_false,PMF.map_comp,terminal]
  unfold FSNativeSession.finish
  cases eq : candidate w with
  | none => simp
  | some o =>
    obtain ⟨y,t,z⟩ := o
    simp only [ProbOracleComp.runWith_map,ProbOracleComp.runWith_query,one,FSPhaseDispatch.host,
      PMF.map_comp,Function.comp_def]
    rw [at_tag h v r (0,encodeTuple [y,t]) s];rfl

theorem out_bound (j : ℕ) (w : Word) (s : Fin (j+2) × St) (r) (mem : r ∈ (two h A v j (Fin.last 1,w) s).support) :
    r.1.length≤cap h A := by
  have mem' := (PMF.mem_support_map_iff (f:=fun t : Word × (Fin (j+2) × St) => (t.1,t.2.2)) ..).mpr ⟨r,mem,rfl⟩
  rw [last] at mem'
  obtain ⟨t,_,e⟩ := (PMF.mem_support_map_iff ..).mp mem'
  exact (congrArg Prod.fst e) ▸ List.length_take_le ..

noncomputable def fixed (j : ℕ) := FSPhaseDispatch.machine j 0 (FSFinalPort.machine h A)

theorem run (j : ℕ) (x : Word) (s : St) :
    (fixed h A j).runWith (service h A v) x s =
    (ProbOracleComp.runWith (one h v j) (client A x) (⟨j+1,by omega⟩,s)).map
      (fun r => ((pack r.1).take (cap h A),r.2.2)) := by
  rw [fixed,FSPhaseDispatch.law]
  change ((FSFinalPort.machine h A).runWith (two h A v j) x _).map _=_
  rw [FSFinalPort.machine,OutQ.runWith_outQuery _ _ _ _ _ (by rw [ordinary];exact ThresholdOracleClock.halts A (one h v j) x _)
    (out_bound h A v j),ordinary,ThresholdOracleClock.law,PMF.map_bind]
  change _=(ProbOracleComp.runWith _ (A.machine.runOracle A.time x >>= FSNativeSession.finish) _).map _
  rw [ProbOracleComp.runWith_bind,PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun r => last h A v j r.1 r.2)

noncomputable def machine (k : ℕ) := FSRandomDispatch.machine k 0 (FSFinalPort.machine h A)

theorem history (k : ℕ) (x : Word) :
    (machine h A k).runWith (service h A (fun _ => uniformWord h.outLen)) x (empty,none) =
      (Probability.PMF.uniformOfFintype (Fin (2^k))).bind fun i =>
        (walk (O h) (client A x) empty).map (fun t => (pack t.1.1,t.1.2,pick h t i.val none)) := by
  rw [machine,FSRandomDispatch.law];apply congrArg (PMF.bind _);funext i
  rw [show FSPhaseDispatch.machine i.val (0 : Fin 2) (FSFinalPort.machine h A)=fixed h A i.val from rfl,run]
  have e := trace h i.val (client A x) ⟨i.val+1,by omega⟩ (empty,none)
  have mapped := congrArg (PMF.map (fun r : Candidate × St => ((pack r.1).take (cap h A),r.2))) e
  simp only [PMF.map_comp,Function.comp_def,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel] at mapped
  apply mapped.trans;apply Probability.PMF.map_congr_on_support;intro t ht
  have ht' : t.1 ∈ (execution h A x).support := by
    rw [show execution h A x=(walk (O h) (client A x) empty).map Prod.fst from (erase ..).symm]
    exact (PMF.mem_support_map_iff ..).mpr ⟨t,ht,rfl⟩
  simp [List.take_of_length_le (packed_bound h A x _ ht')]
end Foundations.FSOnlineSound
