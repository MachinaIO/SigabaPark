import Definitions.Def_Foundations_ThresholdCCAPackets
import Definitions.Def_Foundations_ThresholdCCARecord
import Definitions.Def_Foundations_ThresholdReplaceMachine
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Cost

/-! # Resuming an accepted CCA encryption query after the ordinary LR reply -/
namespace Foundations.ThresholdCCAResume
open SigabaNeo SigabaNeo.Tape.Prog Turing Cslib GGMHM
open GenericThresholdSig (Word)
open ThresholdCCAPackets (Form)

def cap (B : ℕ) := 100*(B+1)
noncomputable def carry (M : Machine) (B : ℕ) := Carry.onFirst M (cap B)

theorem carry_run (M : Machine) (B : ℕ) (x : Word) (xs : List Word) (h : (encodeTuple (x::xs)).length≤cap B) :
    (carry M B).run (encodeTuple (x::xs))=(M.run x).map (fun w => encodeTuple (w::xs)) := by
  simp only [carry,encodeTuple_cons] at *
  exact Carry.run_onFirst M _ _ _ h

noncomputable def machine (B j : ℕ) :=
  ((((ThresholdCCAPackets.machine B .replace).andThenLin (carry (ThresholdReplaceMachine.machine B j) B)).andThenLin
    (ThresholdCCAPackets.machine (cap B) .record)).andThenLin (carry (ThresholdCCARecord.machine B) B)).andThenLin
    (ThresholdCCAPackets.machine (cap B) .swap)

def updated (st d : Word) := st++MultiTapeTM.frame (GGM.encE (ThresholdCCAReplay.entry d))

theorem overwrite (B : ℕ) (j : ℕ) (cs : List Word) (a : Word) (hj : j<cs.length)
    (ha : a.length≤B) (hv : (encodeTuple cs).length≤B) :
    (ThresholdReplaceMachine.machine B j).run (encodeTuple [a,encodeTuple cs])=PMF.pure (encodeTuple (cs.set j a)) ∧
    (encodeTuple (cs.set j a)).length≤3*B+1 := by
  let l := cs.take j
  let r := cs.drop (j+1)
  have decomp : cs=l++cs[j]::r := by
    rw [←List.drop_eq_getElem_cons hj];exact (List.take_append_drop ..).symm
  have hl : l.length=j := by simp [l,Nat.min_eq_left hj.le]
  have set : cs.set j a=l++a::r := by
    conv_lhs => arg 1;rw [decomp]
    simp [List.set_append,hl]
  have h := ThresholdReplaceMachine.law B l r cs[j] a ha (decomp ▸ hv)
  rw [hl,←set,←decomp] at h
  refine ⟨h,?_⟩
  rw [set,encodeTuple_append',encodeTuple_cons,List.length_append,List.length_append,MultiTapeTM.length_frame]
  conv at hv => lhs;arg 1;arg 1;rw [decomp]
  simp only [encodeTuple_append',encodeTuple_cons,List.length_append,MultiTapeTM.length_frame] at hv
  omega

theorem law (B j : ℕ) (cs : List Word) (a d st : Word) (hj : j<cs.length) (ha : a.length≤B)
    (hv : (encodeTuple cs).length≤B) (hd : d.length≤B) (hs : st.length≤B) :
    (machine B j).run (encodeTuple [a,encodeTuple cs,d,st])=
      PMF.pure (encodeTuple [encodeTuple (cs.set j a),updated st d]) := by
  have z : ([] : Word).length≤B := Nat.zero_le _
  have zz : ([] : Word).length≤cap B := Nat.zero_le _
  obtain ⟨replace,bound⟩ := overwrite B j cs a hj ha hv
  have step1 := ThresholdCCAPackets.law B .replace a (encodeTuple cs) d st [] [] ha hv hd hs z z
  have hjobs := carry_run (ThresholdReplaceMachine.machine B j) B (encodeTuple [a,encodeTuple cs]) [d,st]
    (by simp only [cap,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega)
  rw [replace,PMF.pure_map] at hjobs
  have hB : B≤cap B := by unfold cap;omega
  have newvec : (encodeTuple (cs.set j a)).length≤cap B := by unfold cap;omega
  have st2 := ThresholdCCAPackets.law (cap B) .record (encodeTuple (cs.set j a)) d st [] [] []
    newvec (hd.trans hB) (hs.trans hB) zz zz zz
  have history := carry_run (ThresholdCCARecord.machine B) B (encodeTuple [st,d]) [encodeTuple (cs.set j a)]
    (by simp only [cap,encodeTuple_cons,encodeTuple_nil,List.length_append,List.length_nil,MultiTapeTM.length_frame];omega)
  rw [ThresholdCCARecord.append_raw _ _ _ hs hd,PMF.pure_map] at history
  have upd : (updated st d).length≤cap B := by
    simp [updated,ThresholdCCAReplay.entry,GGM.encE,GGM.length_encodeTuple',cap,MultiTapeTM.length_frame];omega
  have last := ThresholdCCAPackets.law (cap B) .swap (updated st d) (encodeTuple (cs.set j a)) [] [] [] []
    upd newvec zz zz zz zz
  simp only [ThresholdCCAPackets.input,ThresholdCCAPackets.output] at step1 st2 last
  rw [machine,Machine.run_andThenLin,Machine.run_andThenLin,Machine.run_andThenLin,Machine.run_andThenLin,
    step1,PMF.pure_bind,hjobs,PMF.pure_bind,st2,PMF.pure_bind,history,PMF.pure_bind]
  exact last

open MerkleBounds in
theorem cost {ι : Type} {z B j : ι → ℕ} (hb : Poly z B) (hj : Poly z j) :
    Poly z (fun i => (machine (B i) (j i)).cost) := by
  have capB := (const 100).mul (hb.add (const 1))
  have packet {V : ι → ℕ} (hv : Poly z V) (f : Form) :=
    ((const KM).mul (((const 100000).mul (hv.add (const 1))).pow 2)).of_le
      (fun i => ThresholdCCAPackets.cost (V i) f)
  have rep := ((const KM).mul ((((const 100).mul (hb.add (const 1))).add
    ((hj.add (const 1)).mul (((const 20).mul hb).add (const 30)))).pow 2)).of_le
    (fun i => ThresholdReplaceMachine.cost (B i) (j i))
  have recorder := ((const KM).mul (((const 100).mul (hb.add (const 1))).pow 2)).of_le (fun i => ThresholdCCARecord.cost (B i))
  exact GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost
    (GenericThresholdSig.KeyGenTape.seqCost (GenericThresholdSig.KeyGenTape.seqCost (packet hb .replace)
      (GenericThresholdDec.UniformCost.carry rep capB)) (packet capB .record))
    (GenericThresholdDec.UniformCost.carry recorder capB)) (packet capB .swap)

end Foundations.ThresholdCCAResume
