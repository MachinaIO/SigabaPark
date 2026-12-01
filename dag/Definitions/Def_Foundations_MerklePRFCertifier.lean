import Definitions.Def_Foundations_MerkleRandomPathDriver

/-! # Signing a random Merkle path from the PRF oracle's actual replies
The coins are already framed by the prefix-query loop. The tape machine uses
one deterministic child key generator per prefix and one indexed signing call
per edge. The raw signature retains the sampled path. -/
namespace Foundations.MerklePRFCertifier
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing RSAHashWires RSAHashStages
abbrev W := List Bool
def splitPath (w d : ℕ) (p : W) := (List.range d).map fun i => (p.drop (i*w)).take w
def fields (w d : ℕ) (root : W) := tuple ([.reg 1,.literal root]++
  (List.range d).map fun i => .take w (.drop (i*w) (.reg 2)))
def widths (w d l m : ℕ) := [(d-1)*(2*l+1),m,d*w]
def prep (w d : ℕ) (root : W) := Expr.cat (.reg 0) (fields w d root)
def bound (w d l m : ℕ) (root : W) := (d+2)*(2*(w+l+m+root.length)+1)
noncomputable def core (w d l m L : ℕ) (root : W) (D S Q : Machine) :=
  (route (widths w d l m) (prep w d root)).M.andThenLin
    (RevocationTree.Batch.machine D (MerkleCertificateBatch.machine w d m root.length L S Q)
      (D.time+bound w d l m root) (d-1) (d+2))
noncomputable def certifier (w d l m L : ℕ) (root : W) (D S Q : Machine) :=
  let ks:=widths w d l m
  let N:=bytes ks
  (route ks (tuple [.input,.reg 2])).M.andThenLin
    (Carry.onFirst (core w d l m L root D S Q) (2*(N+d*w)+2))
theorem parts (w d : ℕ) (p : W) (hp : p.length=d*w) :
    (splitPath w d p).length=d ∧ ∀ z∈splitPath w d p,z.length=w := by
  constructor
  · simp [splitPath]
  · intro z hz;obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hz
    have h : (j+1)*w≤d*w := Nat.mul_le_mul_right _ (List.mem_range.mp hj)
    simp [hp,Nat.add_mul] at h ⊢;omega
theorem routeLaw (w d l m : ℕ) (root msg p : W) (coins : List W)
    (hm : msg.length=m) (hp : p.length=d*w) (len : coins.length=d-1) (fit : ∀ c∈coins,c.length=l) :
    (route (widths w d l m) (prep w d root)).M.run (encodeTuple [encodeTuple coins,msg,p])=
      PMF.pure (encodeTuple (coins++msg::root::splitPath w d p)) := by
  rw [route_run _ _ _ (by simp [widths,Glue.length_encodeTuple_eq coins l fit,len,hm,hp])]
  simp [prep,eval,fields,eval_tuple,splitPath,Function.comp_def,RevocationTree.Batch.encode_append]
theorem execute (w d l m L : ℕ) (root msg p : W) (coins : List W)
    (hm : msg.length=m) (hp : p.length=d*w) (len : coins.length=d-1) (fit : ∀ c∈coins,c.length=l)
    (D S Q : Machine) (F : W → W) (gen : ∀ c∈coins,D.run c=PMF.pure (F c))
    (kw : ∀ c∈coins,(F c).length=root.length) :
    let nodes:=coins.map F
    let path:=splitPath w d p
    (certifier w d l m L root D S Q).run (encodeTuple [encodeTuple coins,msg,p])=
      ((RevocationTree.Batch.allCalls S (MerkleCertificateBatch.calls L msg root path nodes)).bind
        fun sigs => Q.run (encodeTuple (nodes.map (List.take L)++sigs))).map
        (fun sig => encodeTuple [sig,p]) := by
  dsimp only
  let input:=encodeTuple [encodeTuple coins,msg,p]
  let block:=splitPath w d p
  have correct:=parts w d p hp
  have widthsOK : [encodeTuple coins,msg,p].map List.length=widths w d l m := by
    simp [widths,Glue.length_encodeTuple_eq coins l fit,len,hm,hp]
  have il : input.length=bytes (widths w d l m) := by rw [←widthsOK];exact enc_len _
  have dup : (route (widths w d l m) (tuple [.input,.reg 2])).M.run input=PMF.pure (encodeTuple [input,p]) := by
    rw [route_run _ _ _ widthsOK];rfl
  have calls : RevocationTree.Batch.allCalls D coins=PMF.pure (coins.map F) := by
    apply HORSTManyPaths.batch_pure;apply List.forall₂_map_right_iff.mpr
    exact List.forall₂_same.mpr gen
  have batch:=RevocationTree.Batch.run_machine D (MerkleCertificateBatch.machine w d m root.length L S Q)
    (D.time+bound w d l m root) coins (msg::root::block) (Nat.le_add_right ..) (by
      intro v hv
      have big : w+l+m+root.length≤bound w d l m root := by unfold bound;nlinarith
      rcases List.mem_append.mp hv with h|h
      · rw [fit v h];omega
      · rcases List.mem_cons.mp h with rfl|h
        · omega
        rcases List.mem_cons.mp h with rfl|h
        · omega
        have :=correct.2 v h;omega)
  simp only [calls,PMF.pure_bind,len,List.length_cons,show block.length=d from correct.1] at batch
  have cs:=MerkleCertificateBatch.execution w m root.length L msg root block (coins.map F)
    hm rfl correct.2 (by simp [correct.1,len,block]) (by simpa using kw) S Q
  rw [show block.length=d from correct.1] at cs
  rw [certifier,Machine.run_andThenLin,dup,PMF.pure_bind,encodeTuple_cons,Carry.run_onFirst]
  · change ((core w d l m L root D S Q).run input).map _=_
    rw [core,Machine.run_andThenLin,routeLaw _ _ _ _ _ _ _ _ hm hp len fit,PMF.pure_bind,batch,cs]
    rfl
  · simp [encodeTuple_cons,encodeTuple_nil,il,hp];omega
end Foundations.MerklePRFCertifier
