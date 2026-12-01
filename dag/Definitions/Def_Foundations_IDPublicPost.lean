import Definitions.Def_Foundations_IDTerminalCost
/-! # Applying a deterministic closed postprocessor to a one-channel client
Ordinary queries continue to reach the external oracle, while the terminal
request evaluates the supplied tape machine, including on adversary timeout. -/
namespace Foundations.IDPublicPost
open SigabaNeo Cslib IDHostCircuit IDNativeOutput MerkleBounds
structure Job where
  A : Machine 1
  M : Machine
  h : ℕ
def size (i : Job) := i.A.cost+i.M.cost+i.h
noncomputable def driver (i : Job) := OutQ.outQuery (ThresholdOracleClock.machine i.A) i.M.time
def width (T h : ℕ) := 8*(T+h+1)
noncomputable def send : Wire raw := tupleW [(root raw).atField 0]
noncomputable def answer : Wire raw := ((root raw).atField 1).pair (literal raw [])
noncomputable def capture : Wire raw := ((root raw).atField 0).atField 0
noncomputable def wrap : Wire raw := (root raw).pair (literal raw [])
noncomputable def endM (i : Job) := ((capture.gate (width (driver i).time i.h)).M).andThenLin
  (i.M.andThenLin ((wrap.gate i.M.time).M))
noncomputable def D (i : Job) : Fin 2 → Machine := Fin.cases ((send.gate (width (driver i).time i.h)).M) (fun _ => GlueP.wordMP [])
noncomputable def P (i : Job) : Fin 2 → Machine := Fin.cases ((answer.gate (width (driver i).time i.h)).M) (fun _ => endM i)
noncomputable def ports (i : Job) : IDWholeRelay.Ports 2 1 :=
  ⟨IDCarrier.scan (D i 0) (IDCarrier.all (D i) (P i)),D i,P i,IDCarrier.preFit _ _ _,IDCarrier.postFit _ _ _,fun _ => 0,i.h,0⟩
noncomputable def machine (i : Job) := IDWholeRelay.wrapper (ports i) (driver i) [] (i.M.time+i.h)
private theorem endRun (i : Job) (q : W) (hq : q.length≤(driver i).time) :
    (endM i).run (IDContinuationRun.packed q [] [])=(i.M.run q).map fun a => encodeTuple [a,[]] := by
  have cap : (IDContinuationRun.packed q [] []).length≤width (driver i).time i.h := by
    simp [IDContinuationRun.packed,GGMRoutine.len_pair,width];omega
  let v : raw.D (width (driver i).time i.h) := ⟨_,cap⟩
  have first := capture.run _ v
  have ev : capture.value _ v=q := by
    simp [capture,value_at,root,raw,v,IDContinuationRun.packed,nth_tuple,List.getD]
  rw [ev] at first
  rw [endM,Machine.run_andThenLin,show ((capture.gate _).M).run (IDContinuationRun.packed q [] [])=_ from first,PMF.pure_bind,
    Machine.run_andThenLin,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro a ha
  exact wrap.run _ ⟨a,ElGamalM.length_le_time_of_mem _ _ _ ha⟩
noncomputable def host {τ : Type} (i : Job) (O : Fin 1 × W → StateT τ PMF W) (q : Fin 2 × W) (s : Unit × τ) : PMF (W × Unit × τ) :=
  if q.1=0 then (O (0,q.2) s.2).map fun a => (a.1,(),a.2)
  else (i.M.run q.2).map fun w => (w,s)
theorem run {τ : Type} (i : Job) (O : Fin 1 × W → StateT τ PMF W)
    (hlen : ∀ q t a,a∈(O q t).support → a.1.length≤ i.h) (x : W) (t : τ) :
    (machine i).runWith O x t=(i.A.runWith O x t).bind fun a => (i.M.run a.1).map fun w => (w,a.2) := by
  let ask := fun ch : Fin 2 => fun q : W => fun _ : Unit => if ch=0 then some q else none
  let J := host i O
  have out (q : W) (st : Unit × τ) (a : W × Unit × τ) (ha : a∈(J (Fin.last 1,q) st).support) : a.1.length≤ i.M.time := by
    change a∈((i.M.run q).map _).support at ha
    obtain ⟨w,hw,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
    exact ElGamalM.length_le_time_of_mem _ _ _ hw
  have sim : (machine i).runWith O x t=((driver i).runWith J x ((),t)).map (fun a => (a.1,a.2.2)) := by
    apply IDWholeRelay.run (ports i) (driver i) _ O (fun _ : Unit => []) (fun _ => True) ask J
      (fun _ _ => Nat.zero_le _) _ _ _ () trivial
    · intro ch q st hq _
      fin_cases ch
      · have cap : (encodeTuple [q,[]]).length≤width (driver i).time i.h := by simp [width,GGMRoutine.len_pair];omega
        let v : raw.D (width (driver i).time i.h) := ⟨_,cap⟩
        have e : send.value _ v=encodeTuple [q] := by simp [send,tuple_value,value_at,root,raw,v,nth_tuple,List.getD]
        exact (send.run _ v).trans (congrArg PMF.pure e)
      · exact GlueP.run_wordMP [] _
    · intro ch q st t hq _
      fin_cases ch
      · change (O (0,q) t).bind (fun n => PMF.map (fun a => (a,n.2))
            (PMF.map (fun w => (IDReturnFrames.response w,IDReturnFrames.saved w))
              (((answer.gate _).M).run (IDContinuationRun.packed q [] (n.1.take i.h)))) )=
            PMF.map (fun a => ((a.1,[]),a.2.2)) ((O (0,q) t).map fun a => (a.1,(),a.2))
        conv_rhs => rw [PMF.map_comp]
        rw [←PMF.bind_pure_comp]
        apply Probability.PMF.bind_congr_on_support
        intro a ha
        have w := hlen (0,q) t a ha
        simp only [List.take_of_length_le w]
        have cap : (IDContinuationRun.packed q [] a.1).length≤width (driver i).time i.h := by
          simp [IDContinuationRun.packed,GGMRoutine.len_pair,width];omega
        let v : raw.D (width (driver i).time i.h) := ⟨_,cap⟩
        have e : answer.value _ v=encodeTuple [a.1,[]] := by
          change encodeTuple [nth 1 (IDContinuationRun.packed q [] a.1),[]]=_;simp [IDContinuationRun.packed,nth_tuple,List.getD]
        have z := (answer.run _ v).trans (congrArg PMF.pure e)
        change PMF.map _ (PMF.map _ (((answer.gate _).M).run (IDContinuationRun.packed q [] a.1)))=_
        rw [show ((answer.gate _).M).run (IDContinuationRun.packed q [] a.1)=_ from z,PMF.pure_map,PMF.pure_map]
        simp only [(IDReturnFrames.pair a.1 []).1,(IDReturnFrames.pair a.1 []).2];rfl
      · change PMF.map _ (PMF.map _ ((endM i).run (IDContinuationRun.packed q [] [])))=PMF.map _ (PMF.map _ (i.M.run q))
        rw [endRun i q hq]
        simp only [PMF.map_comp,Function.comp_def,(IDReturnFrames.pair _ []).1,(IDReturnFrames.pair _ []).2]
    · intro ch q st t _ _ a ha;refine ⟨trivial,?_⟩
      fin_cases ch
      · change a∈((O (0,q) t).map _).support at ha
        obtain ⟨b,hb,rfl⟩ := (PMF.mem_support_map_iff ..).mp ha
        exact (hlen _ _ _ hb).trans (Nat.le_add_left ..)
      · exact (out q _ _ ha).trans (Nat.le_add_right ..)
  let base := fun q : Fin 1 × W => fun s : Unit × τ => (O q s.2).map fun a => (a.1,(),a.2)
  have ord : (fun q : Fin 1 × W => J (q.1.castSucc,q.2))=base := by
    funext q s;obtain ⟨ch,q⟩ := q;fin_cases ch;rfl
  have eq := SchnorrID.runWith_stateMap_inv base O Prod.snd (fun _ => True)
    (by intro q s _;simp only [base,PMF.map_comp,Function.comp_def];exact (PMF.map_id _).symm) (fun _ _ _ _ _ => trivial)
    (i.A.machine.runOracle i.A.time x) ((),t) trivial
  change i.A.runWith O x t=(i.A.runWith base x ((),t)).map (fun a => (a.1,a.2.2)) at eq
  rw [sim,driver,OutQ.runWith_outQuery _ _ _ _ _ (ThresholdOracleClock.halts i.A _ x ((),t)) out,ord,ThresholdOracleClock.law,eq,PMF.bind_map,PMF.map_bind]
  apply congrArg (PMF.bind _);funext a
  change PMF.map _ (PMF.map _ (i.M.run a.1))=_
  rw [PMF.map_comp];rfl
end Foundations.IDPublicPost
