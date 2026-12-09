import Definitions.Def_Foundations_SigmaStoredOrCapture
import Definitions.Def_Foundations_IDCarrier

namespace Foundations.SigmaStoredOrPorts
open SigabaNeo Cslib IDHostCircuit SigmaStoredOrCapture
open SigmaOrRawFields (domain)
noncomputable def pass := ((root domain).atField 0).frame
noncomputable def preserve := ((root domain).atField 1).pair (((root domain).atField 0).atField 1)
def limit (T L b : ℕ) := 16*(T+L+b+1)
def space (T b : ℕ) := 2*(b+T)+2
noncomputable def before (T L b : ℕ) (ch : Fin 3) := ((if ch=2 then forward else pass).gate (limit T L b)).M
noncomputable def after (T L b : ℕ) (ch : Fin 3) := ((if ch=1 then post else preserve).gate (limit T L b)).M
noncomputable def ports (T L b : ℕ) : IDWholeRelay.Ports 3 3 :=
  let d := before T L b
  let p := after T L b
  ⟨IDCarrier.scan (d 0) (IDCarrier.all d p),d,p,IDCarrier.preFit _ _ _,IDCarrier.postFit _ _ _,id,L,space T b⟩
noncomputable def machine (A : Machine 3) (L : ℕ) (base : Wd) :=
  IDWholeRelay.wrapper (ports A.time L base.length) A (encodeTuple [base,[]]) L
def request (ch : Fin 3) (q base t : Wd) := if ch=2 then forwarded q base t else q
def store (ch : Fin 3) (q t r : Wd) := if ch=1 ∧ r≠[] then q else t
theorem pre (T L : ℕ) (ch : Fin 3) (q base t : Wd) (hq : q.length≤T) (ht : t.length≤T) :
    (before T L base.length ch).run (encodeTuple [q,encodeTuple [base,t]])=
      PMF.pure (IDRequestRoute.optionWord (some (request ch q base t))) := by
  have fit : (encodeTuple [q,encodeTuple [base,t]]).length≤limit T L base.length := by simp [GGMRoutine.len_pair,limit];omega
  by_cases tag : ch=2
  · simpa only [before,request,if_pos tag] using SigmaStoredOrCapture.request _ q base t fit
  · simp only [before,request,if_neg tag]
    let x : domain.D (limit T L base.length) := ⟨_,fit⟩
    apply (pass.run _ x).trans
    apply congrArg PMF.pure
    simp only [pass,frame_value,value_at,root,x,domain,nth_tuple,List.getD,List.getElem?_cons_zero,Option.getD_some]
    simp [IDRequestRoute.optionWord,Tape.Prog.encodeTuple_cons,Tape.Prog.encodeTuple_nil]
theorem result (T L : ℕ) (ch : Fin 3) (q base t r : Wd) (hq : q.length≤T) (ht : t.length≤T) (hr : r.length≤L) :
    (after T L base.length ch).run (IDContinuationRun.packed q (encodeTuple [base,t]) r)=
      PMF.pure (encodeTuple [r,encodeTuple [base,store ch q t r]]) := by
  have fit : (IDContinuationRun.packed q (encodeTuple [base,t]) r).length≤limit T L base.length := by
    simp [IDContinuationRun.packed,GGMRoutine.len_pair,limit];omega
  by_cases tag : ch=1
  · simp only [after,if_pos tag]
    refine (SigmaStoredOrCapture.record _ q base t r fit).trans ?_
    by_cases e : r=[] <;> simp [store,tag,e]
  · simp only [after,if_neg tag,store,tag,false_and,ite_false]
    let x : domain.D (limit T L base.length) := ⟨_,fit⟩
    apply (preserve.run _ x).trans
    apply congrArg PMF.pure
    change encodeTuple [_,_]=_
    simp [value_at,root,domain,x,IDContinuationRun.packed,nth_tuple,List.getD]
end Foundations.SigmaStoredOrPorts
