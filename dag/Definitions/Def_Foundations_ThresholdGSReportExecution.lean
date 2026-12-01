import Definitions.Def_Foundations_ThresholdGSReportLoop

/-! # Adaptive vector of physical GS proof calls
Each verification key and reconstructed decryption share is consumed in
sequence. The next share sees the preceding proof's programmed oracle table.
All reports are retained in the original server order. -/
namespace Foundations.ThresholdGSReportExecution
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM ThresholdGSReportLoop
abbrev Row := Word × Word
def frameRows (rows : List Row) := (encodeTuple (rows.map Prod.fst),encodeTuple (rows.map Prod.snd))
def args (s b : Word) (r : Row) := encodeTuple [[],s,encodeTuple [r.1,b,r.2]]
def report (a : Word) (r : Row) (proof : Word) := a ++ MultiTapeTM.frame (encodeTuple [r.2,proof])
def memory (w : ℕ) (s b : Word) (rows : List Row) (a v : Word) :=
  cursor w s b (frameRows rows).1 (frameRows rows).2 a v

def tailPacket (b s : Word) (r : Row) (rs : List Row) (a v : Word) :=
  [MultiTapeTM.frame r.2,(frameRows rs).1,(frameRows rs).2,a,b,v,s]

theorem head (w : ℕ) (b s : Word) (r : Row) (rs : List Row) (a v : Word)
    (h : r.1.length=w ∧ r.2.length=w) :
    memory w s b (r::rs) a v=encodeTuple (args s b r :: tailPacket b s r rs a v) := by
  have hk : 2*w+1=(MultiTapeTM.frame r.1).length := by simp [h.1]
  have hz : 2*w+1=(MultiTapeTM.frame r.2).length := by simp [h.2]
  simp only [memory,cursor,frameRows,List.map_cons,encodeTuple_cons]
  rw [hk,List.take_left,List.drop_left,←hk,hz,List.take_left,List.drop_left]
  simp [args,tailPacket,frameRows,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

noncomputable def step (M : Machine) (s b : Word) (r : Row) := OPRFOneMorePairResult.effect M (args s b r)
noncomputable def fold (M : Machine) (b v : Word) : List Row → Word → Word → PMF Word
  | [],s,a => PMF.pure (encodeTuple [a,encodeTuple [v,s]])
  | r::rs,s,a => (step M s b r).bind fun z => fold M b v rs z.2 (report a r z.1)

inductive Fits (M : Machine) (w B : ℕ) (b v : Word) : List Row → Word → Word → Prop where
  | done (s a : Word) (h : (memory w s b [] a v).length ≤ B) : Fits M w B b v [] s a
  | next {s a : Word} {r : Row} {rs : List Row} (width : r.1.length=w ∧ r.2.length=w)
    (fit : (memory w s b (r::rs) a v).length ≤ B)
    (room : ∀ z∈(step M s b r).support,(encodeTuple (encodeTuple [z.1,z.2]::tailPacket b s r rs a v)).length ≤ B)
    (rest : ∀ z∈(step M s b r).support,Fits M w B b v rs z.2 (report a r z.1)) : Fits M w B b v (r::rs) s a

noncomputable def kernel (M : Machine) (w B : ℕ) (x : Word) :=
  ((OPRFOneMorePairResult.machine M).run (MultiTapeTM.unframe x)).bind fun a =>
    (advance w B).M.run (MultiTapeTM.frame a ++ MultiTapeTM.dropFrame x)

theorem one (M : Machine) (w B : ℕ) (b v s a : Word) (r : Row) (rs : List Row)
    (h : r.1.length=w ∧ r.2.length=w)
    (room : ∀ z∈(step M s b r).support,(encodeTuple (encodeTuple [z.1,z.2]::tailPacket b s r rs a v)).length ≤ B) :
    kernel M w B (memory w s b (r::rs) a v) =
      (step M s b r).map fun z => memory w z.2 b rs (report a r z.1) v := by
  have stepAux {α : Type} (A R : Machine) (x rest : Word) (d : PMF α) (enc : α → Word) (f : α → Word)
      (hm : A.run x=d.map enc) (hr : ∀ z∈d.support,R.run (MultiTapeTM.frame (enc z)++rest)=PMF.pure (f z)) :
      ((A.run x).bind fun val => R.run (MultiTapeTM.frame val++rest))=d.map f := by
    rw [hm,PMF.bind_map,←PMF.bind_pure_comp]
    apply Probability.PMF.bind_congr_on_support;exact hr
  rw [head _ _ _ _ _ _ _ h]
  change kernel M w B (MultiTapeTM.frame (args s b r)++encodeTuple (tailPacket b s r rs a v))=_
  simp only [kernel,MultiTapeTM.unframe_frame_append,MultiTapeTM.dropFrame_frame_append]
  apply stepAux _ _ _ _ _ _ _ (OPRFOneMorePairResult.law ..)
  intro z hz
  have e : MultiTapeTM.frame r.2++MultiTapeTM.frame z.1=encodeTuple [r.2,z.1] := by
    simp [encodeTuple_cons,encodeTuple_nil]
  exact (advance_run w B z.1 z.2 (MultiTapeTM.frame r.2) (frameRows rs).1 (frameRows rs).2 a b v s (room z hz)).trans
    (congrArg (fun f => PMF.pure (cursor w z.2 b (frameRows rs).1 (frameRows rs).2 (a++MultiTapeTM.frame f) v)) e)

theorem execution (M : Machine) (w B : ℕ) (b v s a : Word) (rows : List Row)
    (fit : Fits M w B b v rows s a) :
    (loop (OPRFOneMorePairResult.machine M) w B rows.length).run (memory w s b rows a v)=fold M b v rows s a := by
  let S := kernel M w B
  let Inv (j : ℕ) (x : Word) := ∃ (rs : List Row) (st acc : Word),
    rs.length=j ∧ Fits M w B b v rs st acc ∧ x=memory w st b rs acc v
  have round : ∀ j x,Inv (j+1) x → ∃ u rest,x=MultiTapeTM.frame u++rest ∧
      (((OPRFOneMorePairResult.machine M).run u).bind fun z => (advance w B).M.run (MultiTapeTM.frame z++rest))=S x := by
    rintro j x ⟨rs,st,acc,len,h,rfl⟩
    cases h with
    | done => simp at len
    | next width h room tail =>
      rw [head _ _ _ _ _ _ _ width,encodeTuple_cons]
      exact ⟨_,_,rfl,by simp [S,kernel]⟩
  have invariant : ∀ j x,Inv (j+1) x → ∀ y∈(S x).support,Inv j y := by
    rintro j x ⟨rs,st,acc,len,h,rfl⟩ y hy
    cases h with
    | done => simp at len
    | next width h room tail =>
      rw [show S _=_ from one _ _ _ _ _ _ _ _ _ width room] at hy
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hy
      exact ⟨_,_,_,by simpa using len,tail z hz,rfl⟩
  have run (rs : List Row) (st acc : Word) (h : Fits M w B b v rs st acc) :
      (Iterate.kpow S rs.length (memory w st b rs acc v)).bind (finish B).M.run=fold M b v rs st acc := by
    induction h with
    | done st acc cap =>
      rw [List.length_nil,Iterate.kpow,PMF.pure_bind,fold]
      exact finish_run _ _ _ _ _ _ _ _ _ cap
    | @next st acc r rs width cap room tail ih =>
      change ((S _).bind (Iterate.kpow S rs.length)).bind _=_
      rw [show S _=_ from one _ _ _ _ _ _ _ _ _ width room,PMF.bind_map,PMF.bind_bind,fold]
      apply Probability.PMF.bind_congr_on_support
      exact ih
  have cap : (memory w s b rows a v).length ≤ B := by cases fit <;> assumption
  exact (MLoop.run_loopMachine (M:=OPRFOneMorePairResult.machine M) (R:=(advance w B).M) (Q:=(finish B).M) S Inv round invariant B rows.length _ ⟨rows,s,a,rfl,fit,rfl⟩ cap).trans (run _ _ _ fit)

end Foundations.ThresholdGSReportExecution
