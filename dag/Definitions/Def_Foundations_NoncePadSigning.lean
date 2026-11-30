import Definitions.Def_Foundations_NoncePadAdmission

/-! # Agreement between the nonce-pad reduction and the packaged nonce signer
The block-PRF oracle and the nonce MAC use independent, correctly sized keys.
For every fresh admitted packet, the compiled backend gives exactly the
signer's tag law and preserves the hash key for subsequent requests. -/
namespace Foundations.NoncePadSigning
open SigabaNeo Cslib CWR NonceWordFilter
private theorem no_pair : decodeArgs 2 []=none := by
  cases h : decodeArgs 2 [] with
  | none => rfl
  | some xs =>
    have e := EtM.decodeArgs_some h
    cases xs with
    | nil => simp at e
    | cons x xs => simp [SigabaNeo.Tape.Prog.encodeTuple_cons,Turing.MultiTapeTM.frame] at e

theorem signs (bits h : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ)
    (H : Impl UHF.sig) (F : Impl PRF.sig) (wf : PRF.WellFormed f F)
    (k j m v : W) (hk : k.length=h) (hj : j.length=f.keyLen)
    (hm : m.length∈lens) (hv : v.length=f.inLen) :
    let p := NonceTagSecurity.base bits h f lens
    let O := PRF.evalOracle f.inLen (PRF.eval f F j)
    ORf p f h eps H O (0,v++m) (some k,()) =
      (NonceMAC.sign (NonceTagMachine.params p f) (NonceTagMachine.system p f h eps H F) (k++j) m v).map
        (fun t => (t,(some k,()))) := by
  let p := NonceTagSecurity.base bits h f lens
  let O := PRF.evalOracle f.inLen (PRF.eval f F j)
  change ojE p f h eps H O (v++m) (some k) () = _
  rw [NoncePadCompiler.eval p f h eps H O v m k hv hm,NonceTagMachine.sign_law p f h eps H F _ _ _
    (by simp [p,NonceTagSecurity.base,hk,hj]) hm hv,List.take_left' hk,List.drop_left' hk]
  unfold UHF.hash
  rw [Glue.out1_eq_map _ _ rfl,PMF.bind_map,PMF.map_bind]
  apply congrArg (PMF.bind _)
  funext w
  simp only [O,PRF.evalOracle,hv,ite_true,PMF.map_comp,Function.comp_def]
  rw [←PMF.bind_pure_comp,←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  simp only [Function.comp_apply,List.take_of_length_le (wf j v hj hv y hy).le]

theorem fresh (bits h C T : ℕ) (f : PRF.Params) (lens : Finset ℕ) (eps : ℚ)
    (H : Impl UHF.sig) (F : Impl PRF.sig) (wf : PRF.WellFormed f F)
    (k j m v : W) (xs : List W) (hk : k.length=h) (hj : j.length=f.keyLen)
    (hm : m.length∈lens) (hv : v.length=f.inLen) (mc : m.length≤C) (vc : v.length≤C)
    (hl : (encodeTuple xs).length≤C) (count : xs.length≤T) (each : ∀ x ∈ xs,x.length≤C) :
    let p := NonceTagSecurity.base bits h f lens
    let O := ORf p f h eps H (PRF.evalOracle f.inLen (PRF.eval f F j))
    let S := NonceMAC.sign (NonceTagMachine.params p f) (NonceTagMachine.system p f h eps H F) (k++j) m v
    ((NoncePadAdmission.machine C T).run (encodeTuple [m,v,encodeTuple xs])).bind (fun out =>
      match decodeArgs 2 out with
      | some [job,log] => (O (0,job) (some k,())).map (fun z => (z.1,log))
      | _ => PMF.pure ([],encodeTuple xs)) =
      if v∈xs then PMF.pure ([],encodeTuple xs) else S.map (fun z => (z,encodeTuple (v::xs))) := by
  dsimp only
  rw [(NoncePadAdmission.law C T m v xs mc vc hl count each).2,PMF.pure_bind]
  by_cases replay : v∈xs
  · simp only [if_pos replay,no_pair]
  · simp only [if_neg replay,show decodeArgs 2 (encodeTuple [v++m,encodeTuple (v::xs)])=_ from CPACipher.decodeArgs_encodeTuple [v++m,encodeTuple (v::xs)]]
    rw [signs bits h f lens eps H F wf k j m v hk hj hm hv,PMF.map_comp]
    rfl
end Foundations.NoncePadSigning
