import Definitions.Def_Foundations_IDHostPacket
/-! # Bounded lookup in a variable-width stream of session records
A unary slot number advances through that many framed records. At most r
selector bits are inspected, and exhausted streams yield the empty word. -/
namespace Foundations.IDHostSelect
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing.MultiTapeTM
open GGMHM GlueP ElGamalM ShamirRoot
abbrev W := List Bool
def walk : ℕ → W → W → W
  | 0,_,w => unframe w
  | n+1,m,w => walk n m.tail (if hd m then dropFrame w else w)
def skip (N : ℕ) : Prog 42 :=
  .ifBit 1 (rdN 8 2 39 (N+1) ⨾ .prim (.clear 8)) (.nop 8) ⨾ .prim (.tail 1)
def code (N : ℕ) : ℕ → Prog 42
  | 0 => rdN 41 2 39 (N+1)
  | r+1 => skip N ⨾ code N r
theorem shape (N : ℕ) : ∀ r,(code N r).LoopFree ∧ (code N r).CoinFree
  | 0 => ⟨lf_rdN ..,cf_rdN ..⟩
  | r+1 => by
    obtain ⟨lf,cf⟩ := shape N r
    refine ⟨⟨⟨⟨⟨lf_rdN ..,trivial⟩,trivial⟩,trivial⟩,lf⟩,?_⟩
    have hc := cf_rdN (8:Fin 42) 2 39 (N+1)
    simp only [CoinFree] at *
    simp [code,skip,coinFreeB,hc,cf,Prog.nop]
theorem eval (N : ℕ) : ∀ r (s : Store 42),s 39=[] → s 41=[] → (s 2).length≤N →
    run (code N r) s 41=walk r (s 1) (s 2)
  | 0,s,clean,out,cap => by
    rw [code,HashSignS.run_rdN_gen (by decide) (by decide) (by decide) _ _ clean (by omega)]
    simp [walk,out]
  | r+1,s,clean,out,cap => by
    rw [code,run_seq,walk]
    cases b : hd (s 1) <;> simp only [skip,run_seq,run_ifBit,b,ite_false,ite_true,Bool.false_eq_true,run_nop]
    · apply eval <;> simp [run_prim,Prim.apply,clean,out,cap]
    · rw [HashSignS.run_rdN_gen (by decide) (by decide) (by decide) _ _ clean (by omega)]
      apply eval <;> simp [run_prim,Prim.apply,clean,out,cap,(HashSignS.length_dropFrame_le (s 2)).trans cap]
theorem framed (l : List W) (j r : ℕ) (hj : j≤r) :
    walk r (unary j) (encodeTuple l)=l.getD j [] := by
  induction r generalizing l j with
  | zero => obtain rfl : j=0 := by omega
            cases l <;> simp [walk,unary,encodeTuple_cons,encodeTuple_nil,List.getD,unframe]
  | succ r ih =>
    cases j with
    | zero => simpa [walk,unary] using ih l 0 (by omega)
    | succ j =>
      cases l with
      | nil =>
        simpa [walk,unary,List.replicate_succ,encodeTuple_nil,List.getD,hd,dropFrame] using ih [] j (by omega)
      | cons a l =>
        simpa [walk,unary,List.replicate_succ,encodeTuple_cons,List.getD,hd] using ih l j (by omega)
noncomputable def stage (N r : ℕ) : Stage :=
  ⟨parseM [1,2] (code N r) (N+1) (4*N+2),_,cost_parseM_le _ (shape N r).1 _ _⟩
theorem law (N r : ℕ) (m w : W) (hm : m.length≤N) (hw : w.length≤N) :
    (stage N r).M.run (encodeTuple [m,w])=PMF.pure (walk r m w) := by
  change (parseM [1,2] (code N r) (N+1) (4*N+2)).run _=_
  rw [run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ [m,w] rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl <;> omega)
    (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  simpa [ld,updApp] using eval N r (ld [1,2] [m,w]) (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp,hw])
theorem count (N r : ℕ) : (code N r).pcount≤(r+1)*(10*(N+1)+10) := by
  induction r with
  | zero => simp [code,pcount_rdN];omega
  | succ r ih => simp only [code,skip,pcount,pcount_rdN,Prog.nop,Nat.succ_mul] at *;omega
end Foundations.IDHostSelect
