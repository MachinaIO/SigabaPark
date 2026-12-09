import Definitions.Def_Foundations_GeneralLamportExpand
import Definitions.Def_Foundations_LamportGenU

/-! Native signing for the single-seed general Lamport construction
(Boneh–Shoup §14.2.1). The first stage removes the signature parameters and
passes the message to its encoder. The second expands the secret seed and
the selector returns the ordered subtuple as one algorithm output. -/
namespace Foundations.GeneralLamport.Native
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM

def inputBound (pw : W) (v k : ℕ) := 2*(pw.length+v+k)+3
noncomputable def start (L : ℕ) := parseM [3,2,1] (frmL 41 (L+1) [1,2]) (L+1) L

theorem start_run (pw k m : W) (L : ℕ) (h : (encodeTuple [pw,k,m]).length≤L) :
    (start L).run (encodeTuple [pw,k,m])=PMF.pure (encodeTuple [m,k]) := by
  rw [start,run_parseM _ (by unfold Reserved;decide) _ (lf_frmL ..) (cf_frmL ..) _ _ _ rfl
    (fun z hz => Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ hz).trans h)) h]
  rw [PRFMAC.length_three] at h
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> simp [ld,updApp] <;> omega)]
  rfl

def startCost (L : ℕ) := KM*(L+3*(8*(L+1)+2)+(2*(5*(L+1)+2)+1)+2)^2
theorem start_cost (L : ℕ) : (start L).cost ≤ startCost L := by
  simpa [start,startCost,pcount_frmL] using cost_parseM_le [3,2,1] (lf_frmL 41 (L+1) [1,2]) (L+1) L

def pairBound (a b : ℕ) := 2*a+2*b+3

noncomputable def signer (pw : W) (v : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (xs : List W) (E : Machine) :=
  let n := xs.length
  let U := pairBound n p.keyLen
  let V := pairBound (n*(2*p.outLen+1)) n
  (start (inputBound pw v p.keyLen)).andThenLin
    ((Carry.onFirst E (pairBound v p.keyLen)).andThenLin
      ((LamportGenU.swapM U).andThenLin
        ((Carry.onFirst (expand p I xs) U).andThenLin
          ((LamportGenU.swapM V).andThenLin (selector p.outLen n)))))

theorem signer_run (q : Signature.Params) (v : ℕ) (p : PRF.Params) (I : Impl PRF.sig)
    (xs : List W) (P : W → Finset (Fin xs.length)) (E : Machine) (he : Encoding q xs.length P E)
    (F : W → W → W) (m k : W) (hm : Signature.IsMsg q m) (hv : m.length≤v)
    (hk : k.length=p.keyLen) (hx : ∀ x∈xs,x.length=p.inLen)
    (hF : ∀ x∈xs,PRF.eval p I k x=PMF.pure (F k x)) (hw : ∀ x∈xs,(F k x).length=p.outLen) :
    (signer (Signature.paramsWord q) v p I xs E).run (encodeTuple [Signature.paramsWord q,k,m]) =
      PMF.pure (encodeTuple [encodeTuple (select (mask (P m)) (xs.map (F k)))]) := by
  let bs := mask (P m)
  let vs := xs.map (F k)
  have hb : bs.length=xs.length := by simp [bs,mask]
  have hvs : ∀ y∈vs,y.length=p.outLen := by simpa [vs] using hw
  have hvl : vs.length=xs.length := List.length_map _
  have hl := Glue.length_encodeTuple_eq vs p.outLen hvs
  rw [hvl] at hl
  rw [signer,Machine.run_andThenLin,start_run _ _ _ _ (by rw [PRFMAC.length_three,inputBound];omega),
    PMF.pure_bind,Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by
      simp [encodeTuple_single,hk,pairBound];omega),he.run m hm,PMF.pure_map,PMF.pure_bind]
  change ((LamportGenU.swapM _).andThenLin _).run (encodeTuple [bs,k])=_
  rw [Machine.run_andThenLin,LamportGenU.swap_run _ _ _ (by rw [PRFMAC.length_two,pairBound,hb,hk];omega),
    PMF.pure_bind,Machine.run_andThenLin,encodeTuple_cons,Carry.run_onFirst _ _ _ _ (by
      simp [encodeTuple_single,pairBound,hb,hk];omega),expand_run p I F xs k hk hx hF hw,PMF.pure_map,PMF.pure_bind]
  change ((LamportGenU.swapM _).andThenLin _).run (encodeTuple [encodeTuple vs,bs])=_
  rw [Machine.run_andThenLin,LamportGenU.swap_run _ _ _ (by rw [PRFMAC.length_two,pairBound,hb,hl];omega),
    PMF.pure_bind,selector_run _ _ _ _ hb hvl hvs]

noncomputable def signerCost (pw : W) (v : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (n e : ℕ) :=
  let U := pairBound n p.keyLen
  let V := pairBound (n*(2*p.outLen+1)) n
  500000*startCost (inputBound pw v p.keyLen)*(500000*((4*pairBound v p.keyLen+15921400)*e)*
    (500000*LamportGenU.swapCost U*(500000*((4*U+15921400)*expandCost p I n)*
      (500000*LamportGenU.swapCost V*selectorCost p.outLen n))))

theorem signer_cost (pw : W) (v : ℕ) (p : PRF.Params) (I : Impl PRF.sig) (xs : List W) (E : Machine)
    (hx : ∀ x∈xs,x.length=p.inLen) :
    (signer pw v p I xs E).cost ≤ signerCost pw v p I xs.length E.cost := by
  let chain (A B : Machine) (a b : ℕ) (ha : A.cost≤a) (hb : B.cost≤b) :=
    (Machine.cost_andThenLin_le_mul A B).trans (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 ha) hb)
  exact chain _ _ _ _ (start_cost _) (chain _ _ _ _ (Carry.cost_onFirst_le ..)
    (chain _ _ _ _ (LamportGenU.swap_cost _) (chain _ _ _ _
      ((Carry.cost_onFirst_le ..).trans (Nat.mul_le_mul_left _ (expand_cost p I xs hx)))
      (chain _ _ _ _ (LamportGenU.swap_cost _) (selector_cost ..)))))

end Foundations.GeneralLamport.Native
