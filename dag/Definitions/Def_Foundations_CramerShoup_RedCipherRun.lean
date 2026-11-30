import Definitions.Def_Foundations_CramerShoup_RedCipherQuery
import Definitions.Def_Foundations_Impl_EtM
import Definitions.Def_Foundations_InlineRelay

/-! # Cipher forwarding for an adaptive adversary

The state is the AE oracle's history of raw symmetric ciphertexts. Only a
challenge-prefix decryption within the length bound uses the AE decryption
channel. All other decryption queries use the local game rule or rejection.
-/
namespace Foundations.CSM
open SigabaNeo Cslib CramerShoup

open Classical in
noncomputable def cipherRelay (C : Comp) (v w tag : List Bool)
    (dq : List Bool → PMF (List Bool))
    (host : Fin 2 × List Bool → StateT (List (List Bool)) PMF (List Bool)) :
    Fin 2 × List Bool → StateT (List (List Bool)) PMF (List Bool) := fun (op,x) hist =>
  if op = PKE.encOp then (host (0,x) hist).map fun (a,cs) =>
    (if hist = [] ∧ (CPACipher.lorPair C.pC false x).isSome then encodeTuple [v,w,tag,a] else [],cs)
  else if h : HasPre v w tag x then
    let c := Classical.choose h
    if c ∈ hist then PMF.pure ([],hist)
    else if c.length ≤ C.ctLen then (host (1,c) hist).map fun (a,cs) =>
      (PKE.encResult (PKE.decodeResult C.p a),cs)
    else PMF.pure ([false],hist)
  else (dq x).map fun a => (PKE.encResult (PKE.decodeResult C.p a),hist)

private theorem admissible (p : Cipher.Params) (b : Bool) (x : List Bool) :
    (CPACipher.lorPair p false x).isSome = (CPACipher.lorPair p b x).isSome := by
  unfold CPACipher.lorPair
  generalize decodeArgs 2 x = xs
  rcases xs with _ | ⟨_ | ⟨m, _ | ⟨n, _ | tail⟩⟩⟩ <;> try rfl
  by_cases h : Cipher.IsMsg p m ∧ Cipher.IsMsg p n ∧ m.length = n.length <;> simp [h]

theorem cipherRelay_step (C : Comp) (hm : C.pC.msgLens = C.p.msgLens)
    (v w tag k : List Bool) (dq : List Bool → PMF (List Bool)) (b : Bool)
    (q : Fin 2 × List Bool) (hist : List (List Bool)) :
    let state := fun cs : List (List Bool) => (cs.map (fun c => encodeTuple [v,w,tag,c]),false)
    hybO C b v w tag k dq (fun _ => False) q (state hist) =
      (cipherRelay C v w tag dq (AE.ccaOracle C.pC C.e true b k) q hist).map
        (fun (a,cs) => (a,state cs)) := by
  classical
  rcases q with ⟨op,x⟩
  dsimp only
  fin_cases op
  · change hybO _ _ _ _ _ _ _ _ (PKE.encOp,x) _ = _
    rw [forward_encQuery C hm b false v w tag k x hist dq (fun _ => False)]
    simp only [cipherRelay,show ((0 : Fin 2) = PKE.encOp) by rfl,admissible C.pC b x]
    cases hist with
    | nil =>
      cases h : CPACipher.lorPair C.pC b x <;>
        simp [AE.ccaOracle,h,PMF.map_comp,Function.comp_def,PKE.encOp]
    | cons c cs => simp [AE.ccaOracle,PKE.encOp]
  · change hybO _ _ _ _ _ _ _ _ (1,x) _ = PMF.map _ (cipherRelay _ _ _ _ _ _ (1,x) _)
    by_cases hp : HasPre v w tag x
    · obtain ⟨c,hd⟩ := hp
      have hx := (EtM.decodeArgs_some hd).2
      subst x
      have hp : HasPre v w tag (encodeTuple [v,w,tag,c]) := ⟨c,hd⟩
      have hc : Classical.choose hp = c := by simpa using (Classical.choose_spec hp).symm.trans hd
      by_cases hsize : c.length ≤ C.ctLen
      · rw [forward_decQuery C b false v w tag k c hist dq (fun _ => False) hsize]
        by_cases hmem : c ∈ hist <;>
          simp [cipherRelay,PKE.encOp,hp,hc,hmem,hsize,AE.ccaOracle,PMF.map_comp,Function.comp_def]
      · rw [oversized_decQuery C b false v w tag k c hist dq (fun _ => False) (by omega)]
        by_cases hmem : c ∈ hist <;> simp [cipherRelay,PKE.encOp,hp,hc,hmem,hsize]
    · rw [local_decQuery C b false v w tag k x hist dq (fun _ => False) hp]
      simp [cipherRelay,PKE.encOp,hp,PMF.map_comp,Function.comp_def]

theorem run_cipherRelay (C : Comp) (hm : C.pC.msgLens = C.p.msgLens) (b : Bool) (A : Machine 2)
    (α β γ : ℕ) (r : Rest) (k : List Bool) :
    let wrap := fun c => encodeTuple [C.P.elt β,C.P.elt γ,zpOf C r β γ,c]
    run C b A α r β γ k (dqL C α r β γ) (badNone α r β γ) =
      (A.runWith (cipherRelay C (C.P.elt β) (C.P.elt γ) (zpOf C r β γ) (dqL C α r β γ)
        (AE.ccaOracle C.pC C.e true b k)) (PKE.view C.p (pkWord C α r)) []).map
        (fun (a,cs) => (a,cs.map wrap,false)) :=
  Relay.runWith_stateMap _ _ _ (cipherRelay_step C hm _ _ _ _ _ b) _ []

end Foundations.CSM
