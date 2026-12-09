import Definitions.Def_Foundations_FDHClosedSimulator
import Definitions.Def_Foundations_LamportPostU

/-! # A clocked private ROM initialized from an inversion challenge
The inverter reads the image from the actual TDF challenge packet. The
transition table contains the guessed public coordinate and bounds. The
initial cache contains the runtime image, followed by space for a full run
of the two-channel forger. A padding log entry is never exposed. -/
namespace Foundations.FDHChallengeCache
open SigabaNeo SigabaNeo.Inline SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ROM
open GlueP GGMHM ElGamalM ROMKDF ROMKDF.CacheEncoding FDHSharedCache

def seed (m y : Word) : State := ⟨[(m,y)],[],[[]]⟩
theorem good (h : ROM.Params) (A : Machine 2) (m y : Word) (hm : m.length≤h.maxInput) (hy : y.length=h.outLen) :
    BoundedHost.Good h (calls A) A.time (seed m y) := by simp [BoundedHost.Good,seed,calls,hm,hy]

def prepare (m : Word) (T B : ℕ) : Prog 42 :=
  putW 3 m ⨾ putW 4 [false] ⨾ putW 5 (encodeTuple [([] : Word)]) ⨾ putW 6 (unary T) ⨾
    frmL 7 B [3,4,0] ⨾ frmL 8 (6*B+3) [7] ⨾ frmL 41 (12*B+7+T) [8,5,6]

theorem flags (m : Word) (T B : ℕ) : (prepare m T B).LoopFree ∧ (prepare m T B).CoinFree := by
  refine ⟨by simp [prepare,LoopFree,loopFree_putW,lf_frmL],?_⟩
  simp only [prepare,CoinFree,coinFreeB,Bool.and_eq_true]
  exact ⟨coinFree_putW ..,coinFree_putW ..,coinFree_putW ..,coinFree_putW ..,cf_frmL ..,cf_frmL ..,cf_frmL ..⟩

noncomputable def initM (m : Word) (T B : ℕ) := pM (prepare m T B) B
theorem loadLaw (m y : Word) (T B : ℕ) (hm : m.length≤B) (hy : y.length≤B) (hb : 1≤B) :
    (initM m T B).run y=PMF.pure (enc (T+1) (seed m y)) := by
  rw [initM,run_pM _ (flags ..).1 (flags ..).2 _ _ hy]
  simp only [prepare,run_seq,run_putW]
  rw [run_frmL_full 7 B [3,4,0] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [inputStore] <;> omega)]
  rw [run_frmL_full 8 (6*B+3) [7] _ (by decide) (by decide) (by
    intro i hi;simp at hi;subst i;simp [inputStore,clrL,GGM.length_encodeTuple'] <;> omega)]
  rw [run_frmL 41 _ [8,5,6] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;>
      simp [inputStore,clrL,GGM.length_encodeTuple',unary] <;> omega)]
  simp [inputStore,clrL,enc,seed,log,cache,entries,Cascade.RedLookup.tableWord,GGM.encE]

noncomputable def driver (h : ROM.Params) (A : Machine 2) (input : Word) :=
  A.inlineOracleInit (ports h A) input (space h A) (clock h A) h.outLen
noncomputable def fromImage (h : ROM.Params) (A : Machine 2) (input m : Word) :=
  let D := driver h A input
  let U := LamportPostU.unpack D.time
  ((initM m A.time (h.maxInput+h.outLen+1)).andThenLin D).andThenLin
    (U.andThenLin (SlotTape.machine U.time 0))
noncomputable def packet (h : ROM.Params) (A : Machine 2) (input m : Word) (V : ℕ) :=
  (SlotTape.machine V 2).andThenLin (fromImage h A input m)

theorem replay (h : ROM.Params) (A : Machine 2) (input m y : Word)
    (hm : m.length≤h.maxInput) (hy : y.length=h.outLen) :
    (fromImage h A input m).run y =
      (A.runWith (fun q => ROM.hash h true q.2) input (seed m y)).map Prod.fst := by
  let s := seed m y
  let O := fun (q : Fin 2 × Word) => ROM.hash h true q.2
  have bound := (MultiTapePTM.query_bounds_runOracle A.machine A.time input).1
  have hb : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) (fun _ => 1))
      (A.machine.runOracle A.time input) A.time := bound.of_le fun q => by rcases q with _|_ <;> simp
  have eq : A.runWith O input s=A.runWith (fun q => BoundedHost.hash h (calls A) q.2) input s := by
    apply PKE.runWith_congr_budget _ _ (fun u => u.publicLog.length) (calls A) _ _ hb _ (by simp [s,seed,calls,Nat.add_comm])
    · intro q u hu;simp [BoundedHost.hash,hu,O]
    · intro q u r hr;rw [hash_logged h _ u r hr];simp
  let D := driver h A input
  let U := LamportPostU.unpack D.time
  have hd : D.run (enc (calls A) s)=(A.runWith O input s).map (fun r => pairOut r.1 (enc (calls A) r.2)) := by
    rw [eq]
    exact Machine.run_inlineOracleInit A _ input _ _ _ _ _ _ (handles h A) (fun st hs => size _ _ _ _ hs) s
      (good h A m y hm hy) _ rfl
  change (((initM m A.time _).andThenLin D).andThenLin (U.andThenLin _)).run y=_
  rw [Machine.run_andThenLin,Machine.run_andThenLin,loadLaw _ _ _ _ (by omega) (by omega) (by omega),PMF.pure_bind]
  rw [show enc (A.time+1) (seed m y)=enc (calls A) s from rfl,hd,PMF.bind_map,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have hs : pairOut r.1 (enc (calls A) r.2)∈(D.run (enc (calls A) s)).support := by
    rw [hd];exact (PMF.mem_support_map_iff ..).mpr ⟨r,hr,rfl⟩
  have hu := LamportPostU.unpack_run D.time r.1 (enc (calls A) r.2) (ElGamalM.length_le_time_of_mem _ _ _ hs)
  have hh : encodeTuple [r.1,enc (calls A) r.2]∈(U.run (pairOut r.1 (enc (calls A) r.2))).support := by
    rw [show U=LamportPostU.unpack D.time from rfl,hu];simp
  simp only [Function.comp_apply,Machine.run_andThenLin,U,hu,PMF.pure_bind]
  exact SlotTape.law _ 0 _ (ElGamalM.length_le_time_of_mem _ _ _ hh)

theorem challenge (h : ROM.Params) (A : Machine 2) (input m : Word) (p : TDF.Params) (t : TDF.Instance) (V : ℕ)
    (fit : (TDF.view p t).length≤V) (hm : m.length≤h.maxInput) (hy : t.y.length=h.outLen) :
    (packet h A input m V).run (TDF.view p t) =
      (A.runWith (fun q => ROM.hash h true q.2) input (seed m t.y)).map Prod.fst := by
  rw [packet,Machine.run_andThenLin,TDF.view,SlotTape.law _ 2 _ fit,PMF.pure_bind]
  exact replay h A input m t.y hm hy

end Foundations.FDHChallengeCache
