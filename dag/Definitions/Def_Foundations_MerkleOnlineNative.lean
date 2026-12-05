import Definitions.Def_Foundations_MerkleVisitEnvelope
import Definitions.Def_Foundations_MerkleOnlineForgery
/-! # Native allocation inside the adaptive planted Merkle signing experiment
Every query first runs the fixed-depth allocation machine. The signing walk
reads its actual output tape. The transcript is passed to the existing raw
terminal extractor, with the same Q-times-depth loss. -/
namespace Foundations.MerkleOnlineNative
open SigabaNeo Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleTreeOracle MerkleSlotSimulation
open MerkleSlotExperiment MerkleSlotKeys MerkleIndexedForger MerkleSlotExtraction
open MerkleVisitLoopRun (keys)
abbrev W := List Bool
noncomputable def allocation (g : ℕ) (pk : W) (pool : ℕ → W × W) (p : List W) (i : ℕ) (tab : W) :=
  let s : MerkleVisitLoop.State:=⟨i,encodeTuple [],p,keys pool i p.length,pk,tab⟩
  let B:=g+MerkleVisitEnvelope.bound p.length s
  ((MerkleVisitLoopRun.machine B g p.length).run (encodeTuple (MerkleVisitLoop.fields s))).map fun w=>(decodeTuple 3 w).getD 2 []
theorem allocated (g : ℕ) (pk : W) (pool : ℕ → W × W) (p : List W) (seen : Visits W) :
    allocation g pk pool p seen.length (MerkleOnlineVisits.tape pool pk g seen)=
      PMF.pure (MerkleOnlineVisits.tape pool pk g (seen++touched [] p)) := by
  let s:=MerkleVisitLoopRun.physical pool pk g seen [] p []
  let B:=g+MerkleVisitEnvelope.bound p.length s
  have keyLength (j n : ℕ) : (keys pool j n).length=n := by induction n generalizing j with
    | zero=>rfl
    | succ n ih=>simp [MerkleVisitLoopRun.keys,ih]
  have safe:=MerkleVisitEnvelope.safe B g p.length s (by dsimp [B];omega) (by rfl)
    (by simp [s,MerkleVisitLoopRun.physical,keyLength])
  have law:=MerkleVisitLoopRun.assignment B g pool pk seen [] p [] (by dsimp [B];omega) safe
  simp only [MerkleVisitLoopRun.physical,List.append_nil] at law
  unfold allocation
  dsimp only
  unfold MerkleOnlineVisits.tape
  simp only [B,s,MerkleVisitLoopRun.physical,List.append_nil] at law
  rw [law,PMF.pure_map]
  congr 1
  have dec:=decodeTuple_encodeTuple [unary (seen.length+p.length),encodeTuple [],MerkleOnlineVisits.tape pool pk g (seen++touched [] p)]
  simpa [List.getD,MerkleOnlineVisits.tape] using congrArg (fun xs : List W=>xs.getD 2 []) dec
noncomputable def serve {U : Type} (pool : ℕ → W × W) (pk : W) (g : ℕ) (serial : W → W) (S : Machine)
    (O : W × W → StateT U PMF W) (q : W × List W) (st : (ℕ × W) × U) := do
  let tab ← allocation g pk pool q.2 st.1.1 st.1.2
  let (out,u) ← MerkleOnlinePath.path S O (MerkleOnlineGame.fetchAt tab) serial q.1 [] q.2 st.2
  pure (out,(st.1.1+q.2.length,tab),u)
theorem transcript (pool : ℕ → W × W) (pk sk : W) (g : ℕ) (serial : W → W) (sign : W → W → W → W)
    (S : Machine) (law : ∀ k i w,S.run (encodeTuple [k,i,w])=PMF.pure (sign k i w))
    {α : Type} (A : ProbOracleComp (SignReply W W W W) α) (seen : Visits W) :
    (ProbOracleComp.runWith (reference pool pk sk g serial sign) A seen).map
      (fun z=>(z.1,MerkleOnlineGame.store pool pk g z.2,()))=
    ProbOracleComp.runWith (serve pool pk g serial S (host sign sk)) A (MerkleOnlineGame.store pool pk g seen,()) := by
  apply ProbOracleComp.runWith_map_state _ _ (fun s=>(MerkleOnlineGame.store pool pk g s,())) _ A seen
  intro q s
  rw [MerkleOnlineGame.step pool pk sk g serial sign S law]
  simp [serve,MerkleOnlineGame.oracle,MerkleOnlineGame.store,allocated,MerkleOnlineGame.extended,length_touched]
noncomputable def game {Coins : Type} [Fintype Coins] [Nonempty Coins] (gen : Coins → W × W) (fallback : W × W) {N : ℕ}
    (g : Fin N) (serial : W → W) (sign : W → W → W → W) (S : Machine) (A : Attacker W W W W) :=
  (uniformOfFintype Coins).bind fun coin => (uniformOfFintype (Fin N → Coins)).bind fun t =>
    let bank:=pool gen fallback t
    let pk:=(gen coin).1
    let pub:=fun j:ℕ=>if j=g.val then pk else (bank j).1
    (ProbOracleComp.runWith (serve bank pk g.val serial S (host sign (gen coin).2)) (record (A (pub 0)) [])
        (MerkleOnlineGame.store bank pk g [],())).map fun r=>view pub (r.1,[])
theorem reduction {Coins : Type} [Fintype Coins] [Nonempty Coins] (gen : Coins → W × W) (fallback : W × W)
    (b : MerkleNativeForgeryGame.Budget) (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)] (sign : W → W → W → W)
    (S : Machine) (law : ∀ k i w,S.run (encodeTuple [k,i,w])=PMF.pure (sign k i w))
    (verify : MerkleNativeForgeryGame.Verify) (A : Attacker W W W W)
    (fit : ∀ v∈(honestViews gen fallback (Q*d) id sign A).support,good id verify d Q v → MerkleNativeForgeryGame.Fits b v) :
    ((honestViews gen fallback (Q*d) id sign A).map (test (good id verify d Q))) true ≤
      (Q*d:ℕ)*(((uniformOfFintype (Fin (Q*d))).bind fun g =>
        (game gen fallback g id sign S A).bind fun v=>MerkleNativeForgeryGame.trial b d verify v g.val) true) := by
  have eq (g : Fin (Q*d)) : game gen fallback g id sign S A=MerkleOnlineForgery.game gen fallback g id sign S A := by
    unfold game MerkleOnlineForgery.game
    apply congrArg (PMF.bind _);funext coin
    apply congrArg (PMF.bind _);funext t
    dsimp only
    rw [←transcript _ _ _ _ _ _ S law,←MerkleOnlineGame.adaptive _ _ _ _ _ _ S law]
  simp only [eq]
  exact MerkleOnlineForgery.reduction gen fallback b d Q hd sign S law verify A fit
end Foundations.MerkleOnlineNative
