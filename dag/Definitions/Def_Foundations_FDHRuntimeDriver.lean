import Definitions.Def_Foundations_IDBankInstall
import Definitions.Def_Foundations_FDHDynamicGame

/-! # Initialized native driver for dynamic FDH inversion
The input of the closed machine is the encoded challenge store. A hidden
port derives the original forger's input from that store. Both original
ports run compiled local machines over the same changing encoded state. -/
namespace Foundations.FDHRuntimeDriver
open SigabaNeo SigabaNeo.Inline Cslib Turing ROM MRoutine GGMRoutine
variable {V : Type}
abbrev Ports := Fin 3 → Machine
noncomputable def tapes (M : Ports) := Finset.univ.sup (fun j => (M j).tapes)
noncomputable def pad (M : Ports) (j : Fin 3) := IDBankInstall.reserve (M j) (tapes M) (Finset.le_sup (f := fun i : Fin 3 => (M i).tapes) (Finset.mem_univ j))
noncomputable def H (M : Ports) (T S : ℕ) (j : Fin 3) :
    Routine (42+(tapes M+tapes M+1+2)+3) := routM T S (pad M j) 0
noncomputable def clock (M : Ports) (T S : ℕ) := ∑ j,tT T S (pad M j)
noncomputable def core (M : Ports) (A : Machine 2) (U S L : ℕ) :=
  let F := QFetchU.machine [] U A
  F.inlineOracleInit (H M F.time S) [] S (clock M F.time S+0*2) L
noncomputable def joint (O : Fin 2 × Word → StateT V PMF Word) (source : V → Word)
    (q : Fin 3 × Word) (s : V) : PMF (Word × V) :=
  Fin.lastCases (PMF.pure (source s,s)) (fun j => O (j,q.2) s) q.1

theorem run (M : Ports) (A : Machine 2) (U S L : ℕ) (O : Fin 2 × Word → StateT V PMF Word)
    (source enc : V → Word) (Good : V → Prop) (s : V) (ok : Good s)
    (bounded : ∀ v,Good v → (enc v).length≤S)
    (fetch : (source s).length≤U)
    (real : ∀ j (q : Word) v,q.length≤(QFetchU.machine [] U A).time → Good v →
      (M j).run (encodeTuple [q,enc v])=(joint O source (j,q) v).map (fun r => encodeTuple [r.1,enc r.2]))
    (keep : ∀ j (q : Word) v,q.length≤(QFetchU.machine [] U A).time → Good v →
      ∀ r∈(joint O source (j,q) v).support,Good r.2 ∧ r.1.length≤L) :
    (core M A U S L).run (enc s)=(A.runWith O (source s) s).map (fun r => pairOut r.1 (enc r.2)) := by
  let F := QFetchU.machine [] U A
  have handles : HandlesP F (H M F.time S) (joint O source) enc Good (clock M F.time S) 0 L := by
    constructor
    · intro j q v hq hv
      apply (IDBankInstall.typed F.time S (pad M j) q (enc v) (bounded v hv) _ enc ?_).mono
      · exact (Finset.single_le_sum (fun k _ => Nat.zero_le (tT F.time S (pad M k))) (Finset.mem_univ j)).trans (Nat.le_add_right ..)
      · have eq := IDBankInstall.run_reserve (M j) (tapes M)
            (Finset.le_sup (f := fun i : Fin 3 => (M i).tapes) (Finset.mem_univ j))
            (encodeTuple [q.take (F.time+1),enc v])
        apply eq.trans
        rw [List.take_of_length_le (hq.trans (Nat.le_succ _))]
        exact real j q v hq hv
    · exact keep
  rw [core,Machine.run_inlineOracleInitP _ _ [] _ _ _ _ _ _ _ handles bounded s ok _ rfl]
  have get : joint O source (Fin.last 2,[]) s=PMF.pure (source s,s) := rfl
  rw [QFetchU.machine_law [] U _ A s (by rw [get];intro z hz;rw [PMF.mem_support_pure_iff] at hz;simpa [hz] using fetch),
    get,PMF.pure_bind]
  congr 2
  funext q v
  exact Fin.lastCases_castSucc ..

theorem cost (M : Ports) (A : Machine 2) (U S L : ℕ) :
    let F := QFetchU.machine [] U A
    (core M A U S L).cost ≤
      initFactorP (H M F.time S) (clock M F.time S) 0 L 0 S * F.cost := by
  let F := QFetchU.machine [] U A
  exact Machine.cost_inlineOracleInitP_le F (H M F.time S) [] S (clock M F.time S) 0 L 
end Foundations.FDHRuntimeDriver
