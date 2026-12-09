import Definitions.Def_Foundations_SigmaStoredOrRoute

namespace Foundations.SigmaStoredOrCapture
open SigabaNeo Cslib IDHostCircuit
open SigmaOrRawFields (domain)
abbrev Wd := List Bool
noncomputable def post : Wire domain :=
  let u := root domain
  let q := (u.atField 0).atField 0
  let st := (u.atField 0).atField 1
  let r := u.atField 1
  r.pair (IDMarkedDispatch.choose r (literal domain []) st ((st.atField 0).pair q))
theorem record (N : ℕ) (q base old r : Wd) (fit : (encodeTuple [encodeTuple [q,encodeTuple [base,old]],r]).length≤N) :
    (post.gate N).M.run (encodeTuple [encodeTuple [q,encodeTuple [base,old]],r])=
      PMF.pure (encodeTuple [r,encodeTuple [base,if r=[] then old else q]]) := by
  let x : domain.D N := ⟨_,fit⟩
  apply (post.run N x).trans
  apply congrArg PMF.pure
  change encodeTuple [_,if _=_ then _ else encodeTuple [_,_]] = _
  by_cases e : r=[] <;> simp [value_at,root,domain,x,nth_tuple,List.getD,literal,e]
noncomputable def forward : Wire domain :=
  let u := root domain
  let q := u.atField 0
  let st := u.atField 1
  let ix := literal domain []
  let z := q.atField 1
  let pre := (st.atField 0).cat (st.atField 1).frame
  let wrapped := ix.pair (pre.pair z)
  (IDMarkedDispatch.choose q (ix.pair z) wrapped q).frame
def forwarded (q base t : Wd) := if q=encodeTuple [[],nth 1 q] then
  encodeTuple [[],SigmaStoredOrRoute.response (base++Turing.MultiTapeTM.frame t) (nth 1 q)] else q
theorem request (N : ℕ) (q base t : Wd) (fit : (encodeTuple [q,encodeTuple [base,t]]).length≤N) :
    (forward.gate N).M.run (encodeTuple [q,encodeTuple [base,t]])=PMF.pure (IDRequestRoute.optionWord (some (forwarded q base t))) := by
  let x : domain.D N := ⟨_,fit⟩
  apply (forward.run N x).trans
  apply congrArg PMF.pure
  let arg := root domain
  let qW := arg.atField 0
  let st := arg.atField 1
  let zz := qW.atField 1
  let pre := (st.atField 0).value N x ++ (st.atField 1).frame.value N x
  simp only [forward,frame_value]
  change Turing.MultiTapeTM.frame (if qW.value N x=encodeTuple [[],zz.value N x] then
    encodeTuple [[],encodeTuple [pre,zz.value N x]] else qW.value N x) = _
  dsimp only [pre,zz,st,qW,arg]
  simp only [value_at,frame_value,root,domain,x,nth_tuple,List.getD,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  change Turing.MultiTapeTM.frame (forwarded q base t) = encodeTuple [forwarded q base t]
  simp [SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil]
end Foundations.SigmaStoredOrCapture
