import Definitions.Def_Foundations_BonehBoyenJournalCollision
import Definitions.Def_Foundations_ROMKDFSlotTape
import Definitions.Def_Foundations_Cascade_PacketChain
import Definitions.Def_Foundations_BLSVerifyMachine

/-! Recover the colliding signed record from the actual chronological log.
A fixed index is sufficient with a linear query loss. The machine sees only
the raw forgery and serialized journal, including duplicate messages. -/
namespace Foundations.BonehBoyen.CollisionScan
open SigabaNeo Cslib Pairing PuncturedPoints Yao.PrepWriter ShamirRoot Cascade.PacketRoute Cascade.PacketChain
open scoped ENNReal
def swap (B : ℕ) := tuple [field B 2,field B 1]
noncomputable def flip (B : ℕ) := route B [1,2] (swap B)
noncomputable def slot (B j : ℕ) : Stage := ⟨ROMKDF.SlotTape.machine B j,_,ROMKDF.SlotTape.cost ..⟩
noncomputable def select (B j : ℕ) := carry (flip B) (fun n => slot n j) flip

theorem flip_run (B : ℕ) (x y : Word) (h : (encodeTuple [x,y]).length≤B) :
    (flip B).M.run (encodeTuple [x,y])=PMF.pure (encodeTuple [y,x]) := by
  rw [flip,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have h₁ := (field_len _ x (by simp : x∈[x,y])).trans h
  have h₂ := (field_len _ y (by simp : y∈[x,y])).trans h
  simp (config:={decide:=true}) [swap,value_tuple,field,slice,env,port,GlueP.ld,GlueP.updApp,
    List.take_of_length_le h₁,List.take_of_length_le h₂]

theorem run (B j : ℕ) (raw : Word) (rows : List Word) (h : (encodeTuple [raw,encodeTuple rows]).length≤B) :
    (select B j).M.run (encodeTuple [raw,encodeTuple rows])=PMF.pure (encodeTuple [raw,rows.getD j []]) := by
  apply pure_carry _ _ _ _ _ _ [raw] (flip_run _ _ _ h)
  · intro hb;exact ROMKDF.SlotTape.law _ j rows ((field_len _ _ (by simp : encodeTuple rows∈[encodeTuple rows,raw])).trans hb)
  · exact flip_run _ _ _

def indexed (P : CP) (l : ℕ) (op : Bool) (B j x : ℕ) (z : Word) : Prop :=
  ∃ raw rows, z=encodeTuple [raw,encodeTuple rows] ∧ z.length≤B ∧
    j<rows.length ∧ encodeTuple [raw,rows.getD j []]∈JournalCollision.good P l op x
noncomputable def joint (P : CP) (d : ℕ) (A : Machine) :=
  (scalar P.val).bind fun x => (A.run (encodeTuple (SearchWrapper.fields P.val d x 0 true))).map (x,·)
noncomputable def solver (P : CP) (l d : ℕ) (op : Bool) (j : ℕ) (A : Machine) :=
  JournalCollision.solver P l d op (A.andThenLin (select A.time j).M)
noncomputable def factor (P : CP) (l d : ℕ) (op : Bool) (B j : ℕ) :=
  JournalCollision.factor P l d op*(500000*(select B j).bound)

theorem gain (P : CP) (l d : ℕ) (op : Bool) (hq : 3<P.val.q) (hl : l≤CurveField.W P.val.q)
    (ds : List ℕ) (j : ℕ) (A : Machine) :
    prob (joint P d A) (fun z => indexed P l op A.time j z.1 z.2) ≤
      (qSDH.problem ⟨P.val,d,ds⟩).gain (solver P l d op j A) := by
  let law := (scalar P.val).map fun x =>
    (encodeTuple (SearchWrapper.fields P.val d x 0 true),{z | indexed P l op A.time j x z})
  have same : prob (joint P d A) (fun z => indexed P l op A.time j z.1 z.2)=A.solveProb law := by
    rw [joint,NumberKit.prob_bind_eq,NumberKit.solveProb_eq,NumberKit.tsum_map_mul]
    congr 1;apply tsum_congr;intro x;rw [PMF.toOuterMeasure_map_apply];rfl
  rw [same]
  apply LE.le.trans _ (JournalCollision.gain P l d op hq hl ds (A.andThenLin (select A.time j).M))
  apply SecondSearch.process
  rintro x z ⟨w,rows,rfl,cap,_,good⟩
  rw [run _ _ _ _ cap,PMF.support_pure];exact Set.singleton_subset_iff.mpr good

theorem cost (P : CP) (l d : ℕ) (op : Bool) (j : ℕ) (A : Machine) :
    (solver P l d op j A).cost≤factor P l d op A.time j*A.cost := by
  have h := (Machine.cost_andThenLin_le_mul A (select A.time j).M).trans (Nat.mul_le_mul_left _ (select A.time j).cost)
  exact ((JournalCollision.cost P l d op _).trans (Nat.mul_le_mul_left _ h)).trans_eq (by unfold factor;ring)

theorem any (P : CP) (l d Q : ℕ) [NeZero Q] (op : Bool) (hq : 3<P.val.q) (hl : l≤CurveField.W P.val.q)
    (ds : List ℕ) (A : Machine) : ∃ j : Fin Q,
    prob (joint P d A) (fun z => ∃ i : Fin Q,indexed P l op A.time i z.1 z.2) ≤
      Q*(qSDH.problem ⟨P.val,d,ds⟩).gain (solver P l d op j A) ∧
      (solver P l d op j A).cost≤factor P l d op A.time j*A.cost := by
  classical
  let D := joint P d A
  let E := fun i : Fin Q => {z : ℕ × Word | indexed P l op A.time i z.1 z.2}
  obtain ⟨j,_,best⟩ := (Finset.univ : Finset (Fin Q)).exists_max_image (fun i => D.toOuterMeasure (E i)) Finset.univ_nonempty
  refine ⟨j,?_,cost ..⟩
  have acc : D.toOuterMeasure (⋃ i,E i)≤Q*D.toOuterMeasure (E j) := calc
    _ ≤ ∑' i,D.toOuterMeasure (E i) := MeasureTheory.measure_iUnion_le _
    _ ≤ ∑' _ : Fin Q,D.toOuterMeasure (E j) := tsum_le_tsum fun i => best i (Finset.mem_univ _)
    _ = _ := by simp
  have cover : {z : ℕ × Word | ∃ i : Fin Q,indexed P l op A.time i z.1 z.2}=⋃ i,E i := by ext;simp [E]
  have real := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.one_ne_top (Probability.PMF.toOuterMeasure_le_one ..))) acc
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast] at real
  unfold prob;rw [cover]
  exact real.trans (mul_le_mul_of_nonneg_left (gain P l d op hq hl ds j A) (by positivity))
end Foundations.BonehBoyen.CollisionScan
