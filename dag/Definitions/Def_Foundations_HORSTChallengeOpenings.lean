import Definitions.Def_Foundations_HORSTPublicTree
import Definitions.Def_Foundations_HORSTManyPaths

/-! # Signing an adaptive HORST query under a planted public-image table
The preimage tape and public-image tape are independent inputs. Paths are
computed from the latter even at the planted coordinate, while the signing
bitmap selects preimages from the former. -/
namespace Foundations.HORSTChallengeOpenings
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing MerkleTree RSAHashStages RSAHashWires
open HORST (Index siblings)
open HORSTPathMachine (leaves slot node)
open HORSTManyPaths (n proofLen openingLen openings)
abbrev W := List Bool
def order (d : ℕ) := leaves d (id : Index d → Index d)
def visits (q : Params) (pw : W) := (order q.depth).map fun i =>
  tuple [.literal pw,.reg 1,.literal (unary (slot q.depth i+1)),.literal [],.reg 3]
def prep (q : Params) (pw : W) := Expr.cat (tuple (visits q pw)) (.cat (.framed (.reg 0)) (.reg 2))
def args (q : Params) (pw key : W) (t : Index q.depth → W) :=
  (order q.depth).map fun i => encodeTuple [pw,key,unary (slot q.depth i+1),[],encodeTuple (leaves q.depth t)]
def proofs (q : Params) (f : W → W) (t : Index q.depth → W) :=
  (order q.depth).map fun i => encodeTuple (siblings (node f) q.depth t i).reverse
def layout (q : Params) (K : ℕ) := [n q,K,n q*(2*q.itemLen+1),n q*(2*q.digestLen+1)]
def limit (q : Params) (pw : W) (K : ℕ) := 2*(pw.length+K+n q+n q*(2*q.digestLen+1)+q.itemLen+1)+10
noncomputable def core (q : Params) (k b K : ℕ) (src : W) (H : Machine) :=
  let pw:=adsPw (HORSTPublicTree.params q) b
  let M:=RevocationTree.Call.single (HORSTPublicTree.pathM q k b K src H)
  let Q:=(route (HORSTManyPaths.outKs q) (HORSTManyPaths.after (n q))).M.andThenLin
    (GeneralLamport.Native.selector (openingLen q) (n q))
  (route (layout q K) (prep q pw)).M.andThenLin
    (RevocationTree.Batch.machine M Q (M.time+limit q pw K) (n q) (1+n q))

theorem fields {α : Type} (d : ℕ) (t : Index d → α) :
    (order d).map t=leaves d t := by
  let rec mapL {β : Type} (f : β → α) : ∀ d (g : Index d → β), (leaves d g).map f=leaves d (f ∘ g)
    | 0,g => rfl
    | d+1,g => by simp [leaves,List.map_append,mapL f d,Function.comp_def]
  exact mapL t d id

theorem openingWidths (q : Params) (f : W → W) (t : Index q.depth → W)
    (hf : ∀ v : W,v.length=2*q.digestLen → (f v).length=q.digestLen)
    (widths : ∀ i,(t i).length=q.digestLen) :
    ∀ p∈proofs q f t,p.length=proofLen q := by
  intro p hp;obtain ⟨i,_,rfl⟩:=List.mem_map.mp hp
  let rec treeL : ∀ d (u : Index d → W), (∀ j,(u j).length=q.digestLen) → (HORST.tree (node f) d u).length=q.digestLen
    | 0,u,h => h _
    | d+1,u,h => by
      apply hf;simp [treeL d (fun j => u (Fin.cons false j)) (fun j => h (Fin.cons false j)),treeL d (fun j => u (Fin.cons true j)) (fun j => h (Fin.cons true j))];omega
  let rec all : ∀ d (u : Index d → W) (j : Index d),(∀ j,(u j).length=q.digestLen) →
      ∀ z∈siblings (node f) d u j,z.length=q.digestLen
    | 0,_,_,_,_,h => by simp [siblings] at h
    | d+1,u,j,h,z,mem => by
      rcases List.mem_cons.mp mem with rfl|mem
      · exact treeL d _ (fun a => h _)
      · exact all d _ _ (fun a => h _) _ mem
  rw [Glue.length_encodeTuple_eq _ _ (by intro z hz;exact all _ _ _ widths _ (List.mem_reverse.mp hz))]
  simp [proofLen,HORST.length_siblings]

theorem signing (q : Params) (k b : ℕ) (src key : W) (H : Machine) (ht : 0<q.digestLen)
    (f : W → W) (hf : ∀ v : W,v.length=2*q.digestLen → (f v).length=q.digestLen)
    (call : ∀ v : W,v.length=2*q.digestLen → H.run (encodeTuple [src,key,v])=PMF.pure (MultiTapeTM.frame (f v)))
    (t sk : Index q.depth → W) (widths : ∀ i,(t i).length=q.digestLen)
    (secret : ∀ i,(sk i).length=q.itemLen) (bits : W) (bl : bits.length=n q) :
    let xs:=leaves q.depth sk
    (core q k b key.length src H).run (encodeTuple [bits,key,encodeTuple xs,encodeTuple (leaves q.depth t)])=
      PMF.pure (encodeTuple [encodeTuple (GeneralLamport.Native.select bits (openings xs (proofs q f t)))]) := by
  intro xs
  let pw:=adsPw (HORSTPublicTree.params q) b
  let ys:=leaves q.depth t
  let M:=RevocationTree.Call.single (HORSTPublicTree.pathM q k b key.length src H)
  let Q:=(route (HORSTManyPaths.outKs q) (HORSTManyPaths.after (n q))).M.andThenLin (GeneralLamport.Native.selector (openingLen q) (n q))
  have len : xs.length=n q:=HORSTPathMachine.count ..
  have ord : (order q.depth).length=n q:=HORSTPathMachine.count ..
  have fw : ∀ v∈xs,v.length=q.itemLen := by intro v hv;obtain ⟨i,rfl⟩:=HORSTPathMachine.membership _ _ _ hv;exact secret i
  have xw := Glue.length_encodeTuple_eq _ _ fw
  have yw := Glue.length_encodeTuple_eq ys q.digestLen (by intro v hv;obtain ⟨i,rfl⟩:=HORSTPathMachine.membership _ _ _ hv;exact widths i)
  have yl : ys.length=n q:=HORSTPathMachine.count ..
  rw [yl] at yw
  have one : RevocationTree.Batch.allCalls M (args q pw key t)=PMF.pure (proofs q f t) := by
    apply HORSTManyPaths.batch_pure
    apply List.forall₂_map_left_iff.mpr;apply List.forall₂_map_right_iff.mpr;apply List.forall₂_same.mpr;intro i _
    have h:=(HORSTPublicTree.publicPaths q k b src key H ht f hf call t widths i).2
    rw [show M=RevocationTree.Call.single _ from rfl,RevocationTree.Call.single_run,h,PMF.pure_map,PRFMAC.dec1_encodeTuple_single]
  have capArgs : ∀ v∈args q pw key t++bits::xs,v.length≤M.time+limit q pw key.length := by
    intro v hv;rcases List.mem_append.mp hv with h|h
    · obtain ⟨i,_,rfl⟩:=List.mem_map.mp h;have lt:=HORSTPathMachine.small q.depth i
      change (encodeTuple [pw,key,unary (slot q.depth i+1),[],encodeTuple ys]).length≤_
      simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil,List.append_nil] at *
      simp [unary,limit,n] at *;omega
    · rcases List.mem_cons.mp h with rfl|h
      · unfold limit;omega
      · have hh:=fw v h;unfold limit;omega
  have bat:=RevocationTree.Batch.run_machine M Q (M.time+limit q pw key.length) (args q pw key t) (bits::xs) (by omega) capArgs
  have lenA : (args q pw key t).length=n q:=by simp [args,ord]
  simp only [lenA,List.length_cons,len] at bat
  rw [Nat.add_comm (n q) 1] at bat
  have lay : (route (layout q key.length) (prep q pw)).M.run (encodeTuple [bits,key,encodeTuple xs,encodeTuple ys])=
      PMF.pure (encodeTuple (args q pw key t++bits::xs)) := by
    rw [route_run _ _ _ (by simp [layout,bl,xw,yw,len,yl])]
    simp [prep,visits,args,eval,Function.comp_def,ys,GGMHM.encodeTuple_append',encodeTuple_cons,frame_id]
  rw [core,Machine.run_andThenLin,lay,PMF.pure_bind]
  change (RevocationTree.Batch.machine M Q (M.time+limit q pw key.length) (n q) (1+n q)).run (encodeTuple (args q pw key t++bits::xs))=_
  rw [bat,one,PMF.pure_bind]
  have pn : (proofs q f t).length=n q:= by simp [proofs,ord]
  have pwidth:=openingWidths q f t hf widths
  dsimp only [Q]
  rw [Machine.run_andThenLin,route_run _ _ _ (by
    simp [HORSTManyPaths.outKs,bl,HORSTManyPaths.field_lengths xs _ fw,HORSTManyPaths.field_lengths _ _ pwidth,len,pn]),
    ←len,List.cons_append,HORSTManyPaths.after_law _ _ _ (pn.trans len.symm),PMF.pure_bind]
  apply GeneralLamport.Native.selector_run _ _ _ _ (bl.trans len.symm) (by simp [openings,pn,len])
  intro v hv;obtain ⟨s,hs,rfl⟩:=List.mem_map.mp hv
  simp [openingLen,encodeTuple_cons,encodeTuple_nil,fw _ (List.of_mem_zip hs).1,pwidth _ (List.of_mem_zip hs).2];omega
end Foundations.HORSTChallengeOpenings
