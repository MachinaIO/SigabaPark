import Definitions.Def_Foundations_HORSTChallengeOpenings
import Definitions.Def_Foundations_HORSTForgeryWires
/-! # A clocked adaptive HORST forgery driver on independent image and preimage tables
The first client stage sees only the root. Its chosen message is encoded and
signed against the retained tables, and the final client stage receives only
the signature, root and message. -/
namespace Foundations.HORSTForgeryDriver
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing CSM TDFExchange
open MerkleTree HORSTChallengeOpenings
open HORST (Index)
open HORSTPathMachine (leaves node)
open HORSTManyPaths (n openings)
open HORSTForgeryWires
noncomputable def signM (B : ℕ) (q : Params) (k b K : ℕ) (src : W) (H E : Machine) :=
  (Carry.onFirst E (32*(B+1))).andThenLin (core q k b K src H)
noncomputable def chain (B : ℕ) (Ask Sign Forge : Machine) :=
  (router (pre B).block).andThenLin ((Carry.onFirst Ask (32*(B+1))).andThenLin ((router (pack B).block).andThenLin
    ((Carry.onFirst Sign (64*(B+1))).andThenLin Forge)))
noncomputable def driver (B : ℕ) (q : Params) (k b K : ℕ) (src : W) (H E Ask Forge : Machine) :=
  chain B Ask (signM B q k b K src H E) Forge

private theorem carry (M : Machine) (B : ℕ) (a : W) (xs : List W) (fit : (encodeTuple (a::xs)).length≤B) :
    (Carry.onFirst M B).run (encodeTuple (a::xs))=(M.run a).map fun v => encodeTuple (v::xs) := by
  simpa only [encodeTuple_cons] using Carry.run_onFirst M B a (encodeTuple xs) fit

attribute [local irreducible] router Machine.run Machine.andThenLin Carry.onFirst core signM driver chain

theorem runChain (B : ℕ) (Ask Sign Forge : Machine) (r k x y : W) (signed : W → W)
    (fit : ∀ z∈[r,k,x,y],z.length≤B) (time : Ask.time≤B)
    (law : ∀ m∈(Ask.run r).support,Sign.run (encodeTuple [m,k,x,y])=PMF.pure (signed m)) :
    (chain B Ask Sign Forge).run (encodeTuple [r,k,x,y])=(Ask.run r).bind fun m =>
      Forge.run (encodeTuple [signed m,r,m]) := by
  have rh:=fit r (by simp);have kh:=fit k (by simp);have xh:=fit x (by simp);have yh:=fit y (by simp)
  have lim : (encodeTuple [r,k,x,y,r]).length≤32*(B+1) := by simp [GGM.length_encodeTuple'];omega
  rw [chain,Machine.run_andThenLin,preLaw B r k x y fit,PMF.pure_bind,
    Machine.run_andThenLin,carry Ask _ r [k,x,y,r] lim,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support
  intro m hm
  have mh:=(MLoop.length_le_time_of_mem_run Ask r m hm).trans time
  have fit2 : ∀ z∈[m,k,x,y,r],z.length≤B := by simp [mh,rh,kh,xh,yh]
  have lim2 : (encodeTuple [encodeTuple [m,k,x,y],r,m]).length≤64*(B+1) := by simp [GGM.length_encodeTuple'];omega
  simp only [Function.comp_apply,Machine.run_andThenLin,packLaw B m k x y r fit2,PMF.pure_bind,
    carry Sign _ _ [r,m] lim2,law m hm,PMF.pure_map]

set_option maxHeartbeats 90000 in
theorem forging (B : ℕ) (q : Params) (k b : ℕ) (src key : W) (H E Ask Forge : Machine) (ht : 0<q.digestLen)
    (f : W → W) (hf : ∀ v : W,v.length=2*q.digestLen → (f v).length=q.digestLen)
    (call : ∀ v : W,v.length=2*q.digestLen → H.run (encodeTuple [src,key,v])=PMF.pure (MultiTapeTM.frame (f v)))
    (t sk : Index q.depth → W) (widths : ∀ i,(t i).length=q.digestLen)
    (secret : ∀ i,(sk i).length=q.itemLen) (mask : W → W)
    (encode : ∀ m∈(Ask.run (HORST.tree (node f) q.depth t)).support,E.run m=PMF.pure (mask m) ∧ (mask m).length=n q)
    (budget : ∀ v∈[HORST.tree (node f) q.depth t,key,encodeTuple (leaves q.depth sk),encodeTuple (leaves q.depth t)],v.length≤B)
    (time : Ask.time≤B) :
    let root:=HORST.tree (node f) q.depth t
    let xs:=leaves q.depth sk
    (driver B q k b key.length src H E Ask Forge).run (encodeTuple [root,key,encodeTuple xs,encodeTuple (leaves q.depth t)])=
      (Ask.run root).bind fun m =>
        Forge.run (encodeTuple [encodeTuple [encodeTuple (GeneralLamport.Native.select (mask m) (openings xs (proofs q f t)))],root,m]) := by
  intro root xs
  let X:=encodeTuple xs
  let Y:=encodeTuple (leaves q.depth t)
  unfold driver
  apply runChain B Ask _ Forge root key X Y _ budget time
  intro m hm
  obtain ⟨enc,bl⟩:=encode m hm
  have kw:=budget key (by simp)
  have xw : X.length≤B:=budget _ (by simp [X,xs])
  have yw : Y.length≤B:=budget _ (by simp [Y])
  have mw:=(MLoop.length_le_time_of_mem_run Ask root m hm).trans time
  have lim : (encodeTuple [m,key,X,Y]).length≤32*(B+1) := by simp [GGM.length_encodeTuple'];omega
  rw [signM,Machine.run_andThenLin,carry E _ m [key,X,Y] lim,enc,PMF.pure_map,PMF.pure_bind]
  exact signing q k b src key H ht f hf call t sk widths secret (mask m) bl
end Foundations.HORSTForgeryDriver
