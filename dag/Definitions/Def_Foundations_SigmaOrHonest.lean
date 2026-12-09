import Definitions.Def_Foundations_SigmaAndHonest

/-! # Honest first move for an OR proof
The selected honest branch consumes its witness and coins. The other branch
uses a sampled fixed challenge. Its share is retained in the private state. -/
set_option maxRecDepth 8192
namespace Foundations.SigmaOrHonest
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing SigmaShares SigmaORView
open GQTape ShamirRoot RSAHashStages RSAHashWires
def localLeft (left : Bool) (x d : Wd) := if left then x else SigmaShares.request x d
def localRight (left : Bool) (y d : Wd) := if left then SigmaShares.request y d else y
def inputArg (left : Bool) := tuple [if left then .reg 1 else args 1 0,if left then args 2 0 else .reg 2]
def packed (d : Wd) (l r : Wd × Wd) :=
  encodeTuple [encodeTuple [l.1,r.1],encodeTuple [d,l.2,r.2]]
def keep (ts zs : ℕ) := tuple [firstField 0 ts,.cat (.framed (.reg 1)) (secondField 0 ts zs)]
noncomputable def step (left : Bool) (u v h a b j k : ℕ) (M N : Machine) :=
  let A := SigmaAndHonest.commit (if left then u else branchWidth u h)
    (if left then branchWidth v h else v) a b j k M N
  let t := limbs2 a b
  let z := limbs2 j k
  seq (save [h,u,v] (inputArg left) (SigmaParallel.stage A.M)) (route [limbs2 t z,h,u,v] (keep t z))
noncomputable def commit (left : Bool) (u v h a b j k : ℕ) (M N : Machine) :=
  seq (save [u,v] (.literal []) (coins h)) (step left u v h a b j k M N)

theorem step_run (left : Bool) (u v h a b j k : ℕ) (M N : Machine) (x y d : Wd)
    (hx : x.length=u) (hy : y.length=v) (hd : d.length=h) (μ ν : PMF (Wd × Wd))
    (ml : M.run (localLeft left x d)=μ.map report) (mr : N.run (localRight left y d)=ν.map report)
    (sl : ∀ l∈μ.support,l.1.length=a ∧ l.2.length=j) (sr : ∀ r∈ν.support,r.1.length=b ∧ r.2.length=k) :
    (step left u v h a b j k M N).M.run (encodeTuple [d,x,y])=SigmaCompose.pair μ ν (packed d) := by
  have br := SigmaAndHonest.commit_run (if left then u else branchWidth u h) (if left then branchWidth v h else v)
    a b j k M N _ _ (by cases left <;> simp [localLeft,hx,hd,SigmaShares.request,branchWidth,length_frame] <;> omega)
    (by cases left <;> simp [localRight,hy,hd,SigmaShares.request,branchWidth,length_frame] <;> omega) μ ν ml mr sl sr
  have wire : eval id (encodeTuple [d,x,y]) [d,x,y] (inputArg left)=encodeTuple [localLeft left x d,localRight left y d] := by
    cases left <;> simp [inputArg,args,localLeft,localRight,SigmaShares.request,eval,frame_id]
  rw [step,ShamirRoot.seq,Machine.run_andThenLin,save_law _ _ _ _ (by simp [*]),wire]
  simp only [SigmaParallel.stage,br,PMF.bind_map]
  simp only [SigmaCompose.pair,PMF.bind_bind,PMF.bind_map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro l hl
  rw [←PMF.bind_pure_comp]
  apply RSATDF.MachAssembly.bind_congr_support
  intro r hr
  let T := encodeTuple [l.1,r.1]
  let Z := encodeTuple [l.2,r.2]
  let ws := [encodeTuple [T,Z],d,x,y]
  have ht : T.length=limbs2 a b := (len_report (l.1,r.1)).trans (by rw [(sl l hl).1,(sr r hr).1])
  have hz : Z.length=limbs2 j k := (len_report (l.2,r.2)).trans (by rw [(sl l hl).2,(sr r hr).2])
  have len := len_report (T,Z)
  change (encodeTuple [T,Z]).length=limbs2 T.length Z.length at len
  have hs : ws.map List.length=[limbs2 (limbs2 a b) (limbs2 j k),h,u,v] := by simp [ws,len,ht,hz,hd,hx,hy]
  have f := firstField_eval ws 0 T Z rfl
  have s := secondField_eval ws 0 T Z rfl
  rw [ht] at f; rw [ht,hz] at s
  have ke : eval id (encodeTuple ws) ws (keep (limbs2 a b) (limbs2 j k))=packed d l r := by
    simp only [keep,eval_tuple,List.map_cons,List.map_nil,f,eval,frame_id,s];rfl
  change (route _ _).M.run (encodeTuple ws)=PMF.pure (packed d l r)
  rw [route_run _ _ _ hs,ke]

theorem run_commit (left : Bool) (u v h a b j k : ℕ) (M N : Machine) (x y : Wd)
    (hx : x.length=u) (hy : y.length=v) (μ ν : Wd → PMF (Wd × Wd))
    (ml : ∀ d,d.length=h → M.run (localLeft left x d)=(μ d).map report)
    (mr : ∀ d,d.length=h → N.run (localRight left y d)=(ν d).map report)
    (sl : ∀ d,d.length=h → ∀ l∈(μ d).support,l.1.length=a ∧ l.2.length=j)
    (sr : ∀ d,d.length=h → ∀ r∈(ν d).support,r.1.length=b ∧ r.2.length=k) :
    (commit left u v h a b j k M N).M.run (encodeTuple [x,y])=
      (uniformWord h).bind fun d => SigmaCompose.pair (μ d) (ν d) (packed d) := by
  rw [commit,ShamirRoot.seq,Machine.run_andThenLin,save_law _ _ _ _ (by simp [*])]
  simp only [eval,List.map_nil,coins_run,PMF.bind_map]
  apply RSATDF.MachAssembly.bind_congr_support
  intro d ok
  have hd := BitString.length_of_mem_support_uniformList ok
  exact step_run left u v h a b j k M N x y d hx hy hd _ _ (ml d hd) (mr d hd) (sl d hd) (sr d hd)
end Foundations.SigmaOrHonest
