import Definitions.Def_Foundations_RSARevealRetryMachine

/-! # Native fair-coin generation of the complete table of RSA blinders
A public modulus and challenge are supplied on tape. At marked positions the
compiled trial uses the challenge multiplier; at unmarked positions it uses
one. The returned tuple contains every slot in order, with empty fields for
timeouts. Its joint law factors even when several slots use the same input. -/
namespace Foundations.RSARevealTableMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashWires RSAHashStages
abbrev W := List Bool
def arg (w : ℕ) (m : Bool) := tuple [.reg 0,if m then .reg 1 else .literal (toBits w 1)]
def prep (w : ℕ) (marks : List Bool) := tuple (marks.map (arg w))
def argWord (w n y : ℕ) (mark : Bool) := RSABlinderTrial.input w n (if mark then y else 1)
theorem prepare (w n y : ℕ) (marks : List Bool) :
    (route [w,w] (prep w marks)).M.run (RSABlinderTrial.input w n y)=PMF.pure (encodeTuple (marks.map (argWord w n y))) := by
  unfold RSABlinderTrial.input
  rw [route_run _ _ _ (by simp)]
  simp only [prep,eval_tuple,List.map_map]
  congr 2;apply List.map_congr_left;intro a ha;cases a <;> simp [arg,argWord,eval,RSABlinderTrial.input]

noncomputable def identity (B : ℕ) := GGMHM.pM (.prim (.copy 41 0)) B
noncomputable def sampler (w e b T : ℕ) (marks : List Bool) :=
  let M:=RSARevealRetryMachine.machine w e b T
  let F:=M.time+4*w+2
  (route [w,w] (prep w marks)).M.andThenLin
    (RevocationTree.Batch.machine M (identity (RevocationTree.Batch.capacity F marks.length)) F marks.length 0)

noncomputable def independent {α : Type} : List (PMF α) → PMF (List α)
  | [] => PMF.pure []
  | p::ps => p.bind fun v => (independent ps).map (v::·)
noncomputable def read (z : W) := (Glue.decL z).map RSARevealRetryMachine.decode

theorem execute (w e b T n y : ℕ) (marks : List Bool) (hn : 1<n) (hw : n<2^w) (hy : y<n) (hb : b<n) :
    ((sampler w e b T marks).run (RSABlinderTrial.input w n y)).map read =
      independent (marks.map fun m => RSARevealTrialLaw.trials (RSABlinderTrial.machine w e b)
        (argWord w n y m) T) := by
  let M:=RSARevealRetryMachine.machine w e b T
  let F:=M.time+4*w+2
  let xs:=marks.map (argWord w n y)
  let Q:=identity (RevocationTree.Batch.capacity F marks.length)
  have cap : ∀ v∈xs++[],v.length≤F := by
    intro v hv;obtain ⟨m,_,rfl⟩:=List.mem_map.mp (by simpa [xs] using hv : v∈marks.map (argWord w n y))
    simp [argWord,RSABlinderTrial.input,F,encodeTuple_cons,encodeTuple_nil];omega
  have h:=RevocationTree.Batch.run_machine M Q F xs [] (by dsimp [F];omega) cap
  have len : xs.length=marks.length := by simp [xs]
  simp only [List.append_nil,List.length_nil,List.nil_append,len] at h
  rw [sampler,Machine.run_andThenLin,prepare,PMF.pure_bind,h,PMF.map_bind]
  have bound : ∀ us,us∈(RevocationTree.Batch.allCalls M xs).support →
      us.length=xs.length ∧ ∀ v∈us,v.length≤F := by
    generalize xs=ls;intro us;induction ls generalizing us with
    | nil => intro hx;have : us=[] := by simpa [RevocationTree.Batch.allCalls] using hx
             simp [this]
    | cons a ls ih =>
      intro h;rw [RevocationTree.Batch.allCalls,PMF.mem_support_bind_iff] at h
      obtain ⟨v,hv,hys⟩:=h
      obtain ⟨ys,hy',rfl⟩:=(PMF.mem_support_map_iff ..).mp hys
      obtain ⟨l,le⟩:=ih ys hy'
      exact ⟨by simp [l],fun r hr => (List.mem_cons.mp hr).elim (fun h => h ▸
        (ElGamalM.length_le_time_of_mem M _ _ hv).trans (by dsimp [F];omega)) (le _)⟩
  have eq : ((RevocationTree.Batch.allCalls M xs).bind fun vs => (Q.run (encodeTuple vs)).map read)=
      (RevocationTree.Batch.allCalls M xs).map (List.map RSARevealRetryMachine.decode) := by
    rw [←PMF.bind_pure_comp];apply Probability.PMF.bind_congr_on_support
    intro vs hv;obtain ⟨l,ws⟩:=bound vs hv
    have sz:=Glue.length_encodeTuple_le vs F ws
    change ((GGMHM.pM (.prim (.copy 41 0)) (RevocationTree.Batch.capacity F marks.length)).run _).map _=_
    rw [GGMHM.run_pM (.prim (.copy (41:Fin 42) 0)) (by trivial) rfl _ _ (by simpa [RevocationTree.Batch.capacity,l,len] using sz)]
    simp [run_prim,Prim.apply,inputStore,read,Glue.decL_encodeTuple,PMF.pure_map,Function.comp_def]
  rw [eq];change (RevocationTree.Batch.allCalls M (marks.map _)).map _=_
  clear eq bound h len cap Q xs
  induction marks with
  | nil => simp [RevocationTree.Batch.allCalls,independent,PMF.pure_map]
  | cons a ms ih =>
    simp only [List.map_cons,RevocationTree.Batch.allCalls,PMF.map_bind,PMF.map_comp,independent]
    have run:=(RSARevealRetryMachine.run w e b T n (if a then y else 1) hn hw (by split <;> omega) hb)
    change ((M.run (argWord w n y a)).bind _)=((RSARevealTrialLaw.trials _ (RSABlinderTrial.input w n (if a then y else 1)) T).bind _)
    rw [←run,PMF.bind_map];congr 1;funext v
    rw [←ih];simp only [Function.comp_apply,PMF.map_comp];rfl
end Foundations.RSARevealTableMachine
