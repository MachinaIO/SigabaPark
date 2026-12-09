import Definitions.Def_Foundations_Impl_RSAHashUnitBranch

namespace Foundations.RSAHashSort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing
open RSAHashWires RSAHashStages RSAHashUnitBranch ShamirRoot

def perm (fwd : Bool) := if fwd then tuple [.reg 3,.reg 4,.reg 5,.reg 6,.reg 7,.reg 8]
  else tuple [.reg 3,.reg 4,.reg 6,.reg 5,.reg 8,.reg 7]

noncomputable def algorithm (w B e : ℕ) : Stage :=
  let ks := RSAHashFactorBranch.sizes w B
  let ks' := 1::ks
  ShamirRoot.seq (save ks (.cat (.reg 6) (.reg 7)) (diff true B))
    (ShamirRoot.seq (branch (bytes ks') (route ks' (perm true)) (route ks' (perm false))) (ordered w B e))

@[simp] theorem bit_tuple (b : Bool) (rs : List (List Bool)) : hd (encodeTuple ([b]::rs)).tail=b := rfl

theorem run_machine {n : ℕ} [NeZero n] (w B e g : ℕ) (Y A A' X : (ZMod n)ˣ) (b b' : ℕ)
    (hn : 1<n) (hw : n<2^w) (hB : 0<B) (hbb : b≠b') (hb : b<2^B) (hb' : b'<2^B) (he : e.Prime)
    (hbe : 2^B≤e) (hcol : A^e*Y^b=A'^e*Y^b') (hX : X^e=Y)
    (hinj : Function.Injective (fun z : (ZMod n)ˣ => z^e)) :
    let ws := RSAHashFactorBranch.input true w B g n (Y:ZMod n).val (A:ZMod n).val (A':ZMod n).val b b'
    (algorithm w B e).M.run (encodeTuple ws)=PMF.pure (toBits w (X:ZMod n).val) := by
  let ws := RSAHashFactorBranch.input true w B g n (Y:ZMod n).val (A:ZMod n).val (A':ZMod n).val b b'
  let ks := RSAHashFactorBranch.sizes w B
  let o := decide (b<b')
  have hws : ws.map List.length=ks := by simp [ws,ks,RSAHashFactorBranch.input,RSAHashFactorBranch.sizes]
  have cmp : (save ks (.cat (.reg 6) (.reg 7)) (diff true B)).M.run (encodeTuple ws) =
      PMF.pure (encodeTuple ([o]::ws)) := by
    apply save_run _ _ _ _ _ hws
    simpa [eval,diff,ws,RSAHashFactorBranch.input,o] using RSAHashDifference.run_machine true B b b' hB hb hb' (by intro h;contradiction)
  have hls : ([o]::ws).map List.length=1::ks := by simp [hws]
  have hs := branch_run (bytes (1::ks)) (route (1::ks) (perm true)) (route (1::ks) (perm false))
    (encodeTuple ([o]::ws)) (by rw [enc_len,hls])
  rw [bit_tuple] at hs
  change (algorithm w B e).M.run (encodeTuple ws)=_
  rw [algorithm,followed _ _ _ _ cmp]
  by_cases ho : b<b'
  · rw [if_pos (show o=true from decide_eq_true ho)] at hs
    have h := route_run (1::ks) (perm true) ([o]::ws) hls
    have h' := hs.trans (h.trans (show _=PMF.pure (encodeTuple (inputs w B Y A A' b b')) by rfl))
    rw [followed _ _ _ _ h']
    exact ordered_run w B e Y A A' X b b' hn hw hB ho hb' he hbe hcol hX hinj
  · rw [if_neg (show ¬o=true by simp [o,ho])] at hs
    have h := route_run (1::ks) (perm false) ([o]::ws) hls
    have h' := hs.trans (h.trans (show _=PMF.pure (encodeTuple (inputs w B Y A' A b' b)) by rfl))
    rw [followed _ _ _ _ h']
    exact ordered_run w B e Y A' A X b' b hn hw hB (by omega) hb he hbe hcol.symm hX hinj

end Foundations.RSAHashSort
