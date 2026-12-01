import Definitions.Def_Foundations_SealedTagAppendTape

/-! Choose the unique MAC query at run time from the unary count of admitted
requests. A dummy word is outside the MAC domain even when the empty
message belongs to the domain. -/
namespace Foundations.SealedTagSigningGate
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP ElGamalM GGMHM EtMR HashSignS SealedTagOneSignature
open SealedTagAppendTape (tally)
def dummyLen (p : MAC.Params) := p.msgLens.sup id+1
def dummy (p : MAC.Params) := List.replicate (dummyLen p) false
theorem outside (p : MAC.Params) : ¬MAC.IsMsg p (dummy p) := by
  intro h
  change (dummy p).length∈p.msgLens at h
  have lim := Finset.le_sup (f:=id) h
  simp only [id_eq,dummy,List.length_replicate,dummyLen] at lim
  omega
noncomputable def forms (p : MAC.Params) := (p.msgLens.sort (·≤·)).map fun n => List.replicate n (none : Option Bool)
theorem admits (p : MAC.Params) (m : W) :
    (forms p).any (fun pat => RejectionAdmission.acceptsPattern pat m)=decide (MAC.IsMsg p m) := by
  apply Bool.eq_iff_iff.mpr
  simp only [forms,List.any_eq_true,List.mem_map,Finset.mem_sort,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨n,hn,rfl⟩,yes⟩
    have h := (LamportCanonU.wild n m).mp ((OneAssociatedHostGate.fits _ _).mpr yes)
    simpa [MAC.IsMsg,HasLen,h] using hn
  · intro h
    refine ⟨_,⟨m.length,h,rfl⟩,(OneAssociatedHostGate.fits ..).mp ((LamportCanonU.wild ..).mpr rfl)⟩
noncomputable def select (p : MAC.Params) (j : ℕ) : Prog 42 := putW 7 (List.replicate j true) ⨾ .prim (.eq 2 7 8) ⨾
  .ifBit 8 (.prim (.copy 41 1)) (putW 41 (dummy p))
noncomputable def program (p : MAC.Params) (j : ℕ) : Prog 42 := .prim (.copy 39 1) ⨾ OneAssociatedHostGate.scan (forms p) ⨾
  .ifBit 41 (select p j) (putW 41 (dummy p))
noncomputable def machine (p : MAC.Params) (B j : ℕ) := parseM [1,2] (program p j) (B+1) (4*B+2)
theorem shape (p : MAC.Params) (j : ℕ) : (program p j).LoopFree ∧ (program p j).CoinFree := by
  have g := OneAssociatedHostGate.shape (forms p)
  refine ⟨⟨trivial,g.1,⟨loopFree_putW ..,trivial,trivial,loopFree_putW ..⟩,loopFree_putW ..⟩,?_⟩
  simp only [program,select,CoinFree,coinFreeB,Bool.and_eq_true_iff]
  exact ⟨trivial,g.2,⟨coinFree_putW ..,trivial,trivial,coinFree_putW ..⟩,coinFree_putW ..⟩
theorem law (p : MAC.Params) (B j : ℕ) (m : W) (rs : History) (hm : m.length≤B) (hl : rs.length≤B) :
    (machine p B j).run (encodeTuple [m,tally rs])=PMF.pure (if MAC.IsMsg p m ∧ rs.length=j then m else dummy p) := by
  have len : (tally rs).length≤B := by simpa [tally] using hl
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by simp;omega) (by rw [PRFMAC.length_two];omega)]
  apply congrArg PMF.pure
  let a := (Prim.copy (39:Fin 42) 1).apply (ld [1,2] [m,tally rs])
  let z := (OneAssociatedHostGate.scan (forms p)).run a
  have f := OneAssociatedHostGate.law (forms p) a
  have g : z 41=EtMM.flagW (decide (MAC.IsMsg p m)) := by simpa [z,a,ld,updApp,Prim.apply,admits] using f.1
  have hm' : z 1=m := (f.2 1 (by decide) (by decide)).trans rfl
  have hl' : z 2=tally rs := (f.2 2 (by decide) (by decide)).trans rfl
  have eq : tally rs=List.replicate j true ↔ rs.length=j := by
    constructor
    · intro h;simpa [tally] using congrArg List.length h
    · intro h;simp [tally,h]
  change (.ifBit 41 (select p j) (putW 41 (dummy p)) : Prog 42).run z 41=_
  rw [run_ifBit,g]
  by_cases h : MAC.IsMsg p m <;> by_cases e : rs.length=j <;> simp_all [EtMM.flagW,hd,select,run_seq,run_putW,run_prim,Prim.apply,run_ifBit,eq,beq_iff_eq]
theorem neutral (p : MAC.Params) (I : Impl MAC.sig) (k : W) (s : List (W × W)) :
    MAC.signOracle p I k (0,dummy p) s=PMF.pure ([],s) := by simp [MAC.signOracle,outside]
theorem cost : ∃ K : ℕ,K=KM ∧ ∀ p B j,(machine p B j).cost≤K*
    (256*(B+j+dummyLen p+1)+OneAssociatedSigningCost.tests (forms p))^2 := by
  refine ⟨_,rfl,fun p B j => ?_⟩
  have h := OneAssociatedSigningCost.scan (forms p)
  apply (cost_parseM_le _ (shape ..).1 _ _).trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp [program,select,pcount,pcount_putW,dummy];omega
end Foundations.SealedTagSigningGate
