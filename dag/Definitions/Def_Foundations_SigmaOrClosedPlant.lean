import Definitions.Def_Foundations_SigmaAndClosedBranch
import Definitions.Def_Foundations_SigmaOrActive

/-! Plant an externally supplied public key on either side of OR identification.
Only the other key is generated. The probing machine gets a tagged witness
and the two public keys in protocol order. -/
set_option maxHeartbeats 1500000
namespace Foundations.SigmaOrClosedPlant
open SigabaNeo SigabaNeo.Tape.Prog Cslib GQTape SigmaShares SigmaAndABI
open ShamirRoot RSAHashWires RSAHashStages MerkleBounds GQCost

def formatted (right : Bool) (w y y' : W) := encodeTuple [(!right)::w,if right then encodeTuple [y,y'] else encodeTuple [y',y]]
def entry (right : Bool) (u v : ℕ) :=
  let y := firstField 0 u
  let x := secondField 0 u v
  tuple [.cat (.literal [!right]) x,if right then tuple [.reg 1,y] else tuple [y,.reg 1]]
noncomputable def start (right : Bool) (header : W) (u v : ℕ) (G B : Machine) :=
  seq (save [u] (.literal (encodeTuple [header])) (SigmaParallel.stage G))
    (seq (route [limbs2 u v,u] (entry right u v)) (SigmaParallel.stage B))

theorem law (right : Bool) (header : W) (u v : ℕ) (G B : Machine) (y : W) (hy : y.length=u)
    (keys : PMF (W × W)) (hg : G.run (encodeTuple [header])=keys.map SigmaORView.report)
    (size : ∀ k∈keys.support,k.1.length=u ∧ k.2.length=v) :
    (start right header u v G B).M.run (encodeTuple [y])=keys.bind fun k => B.run (formatted right k.2 y k.1) := by
  rw [start,ShamirRoot.seq,Machine.run_andThenLin,save_law _ _ _ [y] (by simp [hy])]
  simp only [eval,SigmaParallel.stage,List.map_id_fun,id_eq,hg,PMF.map_comp,PMF.bind_map,Function.comp_apply]
  apply RSATDF.MachAssembly.bind_congr_support
  intro k hk
  let ws := [SigmaORView.report k,y]
  have f := firstField_eval ws 0 k.1 k.2 rfl
  have s := secondField_eval ws 0 k.1 k.2 rfl
  have a := (size k hk).1
  have b := (size k hk).2
  rw [a] at f;rw [a,b] at s
  have H := route_run [limbs2 u v,u] (entry right u v) ws (by simp [ws,SigmaORView.len_report,a,b,hy])
  have w : eval id (encodeTuple ws) ws (entry right u v)=formatted right k.2 y k.1 := by
    cases right <;> simp only [entry,eval_tuple,List.map_cons,List.map_nil,f,s,Bool.false_eq_true,ite_false,ite_true,
      eval,List.map_id_fun,id_eq,formatted,show ws[1]?.getD []=y from rfl] <;> rfl
  rw [w] at H
  exact followed _ _ _ _ H

theorem placed {X Y : Type} (xword : X → W) (yword : Y → W) (right : Bool) (k : X × Y) (y : Y) :
    let p := SigmaOrActive.place right k y
    encodeTuple [p.1.elim (fun a => true::xword a) (fun a => false::xword a),encodeTuple [yword p.2.1,yword p.2.2]]
      =formatted right (xword k.1) (yword y) (yword k.2) := by cases right <;> rfl

structure Input where
  header : W
  u : ℕ
  v : ℕ
  G : Machine
  B : Machine
def size (i : Input) := i.header.length+i.u+i.v+i.G.cost+i.B.cost
abbrev P := Poly size
theorem uniform : ∃ C d : ℕ,∀ (i : Input) (right : Bool),
    (start right i.header i.u i.v i.G i.B).M.cost≤C*(size i+1)^d := by
  have u : P Input.u := linear (fun i => by unfold size;omega)
  have v : P Input.v := linear (fun i => by unfold size;omega)
  have hd : P (fun i => i.header.length) := linear (fun i => by unfold size;omega)
  have g : P (fun i => i.G.cost) := linear (fun i => by unfold size;omega)
  have b : P (fun i => i.B.cost) := linear (fun i => by unfold size;omega)
  have each (right : Bool) : P (fun i => (start right i.header i.u i.v i.G i.B).bound) := by
    apply sqStage (sv _ _ _ ?_ ?_ g) (sqStage (rt _ _ ?_ ?_) b)
    all_goals cases right <;> simp only [entry,firstField,secondField,width,tuple,bytes,limbs2,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      Bool.false_eq_true,ite_false,ite_true,encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame]
    all_goals with_reducible repeat' first | assumption | exact MerkleBounds.const _ | apply Poly.add | apply Poly.mul
  obtain ⟨C,d,h⟩ := (each true).add (each false)
  refine ⟨C,d,fun i right => (Stage.cost _).trans ?_⟩
  cases right
  · exact (Nat.le_add_left ..).trans (h i)
  · exact (Nat.le_add_right ..).trans (h i)
end Foundations.SigmaOrClosedPlant
