import Definitions.Def_Foundations_CramerShoup_CipherDomain

/-! # Forwarding encryption queries with matching message domains

The AE challenger retains raw symmetric ciphertexts. The simulated Cramer–Shoup
challenger retains each ciphertext together with the three public prefix fields.
-/
namespace Foundations.CSM
open SigabaNeo Cslib CramerShoup

theorem encAns_lorPair (C : Comp) (hm : C.pC.msgLens = C.p.msgLens)
    (b : Bool) (v w tag k q : List Bool) :
    encAns C b v w tag k q = (CPACipher.lorPair C.pC b q).map
      (fun m => (AE.enc C.pC C.e k m).map (fun c => encodeTuple [v,w,tag,c])) := by
  unfold encAns CPACipher.lorPair
  generalize decodeArgs 2 q = xs
  rcases xs with _ | ⟨_ | ⟨m, _ | ⟨n, _ | tail⟩⟩⟩ <;> try rfl
  simp only [Cipher.IsMsg,PKE.IsMsg,hm]
  by_cases h : HasLen C.p.msgLens m ∧ HasLen C.p.msgLens n ∧ m.length = n.length <;> simp only [h,ite_true,ite_false,Option.map_some,Option.map_none,and_self]

theorem forward_encQuery (C : Comp) (hm : C.pC.msgLens = C.p.msgLens)
    (b flag : Bool) (v w tag k q : List Bool) (hist : List (List Bool))
    (dq : List Bool → PMF (List Bool)) (bad : List Bool → Prop) :
    let wrap := fun c => encodeTuple [v,w,tag,c]
    hybO C b v w tag k dq bad (PKE.encOp,q) (hist.map wrap,flag) =
      (AE.ccaOracle C.pC C.e true b k (0,q) hist).map
        (fun (a,cs) => (if cs = hist then [] else wrap a,cs.map wrap,flag)) := by
  dsimp only
  cases hist with
  | nil =>
    simp only [hybO,AE.ccaOracle,ite_true,List.map_nil,ne_eq,not_true_eq_false,
      and_false,ite_false,encAns_lorPair C hm]
    cases h : CPACipher.lorPair C.pC b q with
    | none => simp
    | some m => simp [PMF.map_comp,Function.comp_def]
  | cons c cs => simp [hybO,AE.ccaOracle]

private theorem wrap_mem (v w tag c : List Bool) (hist : List (List Bool)) :
    encodeTuple [v,w,tag,c] ∈ hist.map (fun a => encodeTuple [v,w,tag,a]) ↔ c ∈ hist := by
  simp [encodeTuple_injective.eq_iff]

theorem forward_decQuery (C : Comp) (b flag : Bool) (v w tag k c : List Bool)
    (hist : List (List Bool)) (dq : List Bool → PMF (List Bool)) (bad : List Bool → Prop)
    (hc : c.length ≤ C.ctLen) :
    let wrap := fun a => encodeTuple [v,w,tag,a]
    hybO C b v w tag k dq bad (1,wrap c) (hist.map wrap,flag) =
      (AE.ccaOracle C.pC C.e true b k (1,c) hist).map
        (fun (a,cs) => (if c ∈ hist then [] else PKE.encResult (PKE.decodeResult C.p a),
          cs.map wrap,flag)) := by
  dsimp only
  have hd : decodeArgs 4 (encodeTuple [v,w,tag,c]) = some [v,w,tag,c] :=
    CPACipher.decodeArgs_encodeTuple [v,w,tag,c]
  have hp : HasPre v w tag (encodeTuple [v,w,tag,c]) := ⟨c,hd⟩
  have he : Classical.choose hp = c := by
    simpa using (Classical.choose_spec hp).symm.trans hd
  have hn : (1 : Fin 2) ≠ PKE.encOp := by decide
  by_cases hm : c ∈ hist <;>
    simp [hybO,AE.ccaOracle,hn,wrap_mem,hm,decAns,hp,he,symDec,hc,raises,
      PMF.map_comp,Function.comp_def]

theorem oversized_decQuery (C : Comp) (b flag : Bool) (v w tag k c : List Bool)
    (hist : List (List Bool)) (dq : List Bool → PMF (List Bool)) (bad : List Bool → Prop)
    (hc : C.ctLen < c.length) :
    let wrap := fun a => encodeTuple [v,w,tag,a]
    hybO C b v w tag k dq bad (1,wrap c) (hist.map wrap,flag) =
      PMF.pure (if c ∈ hist then [] else [false],hist.map wrap,flag) := by
  dsimp only
  have hd := CPACipher.decodeArgs_encodeTuple [v,w,tag,c]
  have hp : HasPre v w tag (encodeTuple [v,w,tag,c]) := ⟨c,hd⟩
  have he : Classical.choose hp = c := by simpa using (Classical.choose_spec hp).symm.trans hd
  have hn : (1 : Fin 2) ≠ PKE.encOp := by decide
  by_cases hm : c ∈ hist <;>
    simp [hybO,hn,wrap_mem,hm,decAns,hp,he,symDec,Nat.not_le_of_lt hc,raises,PKE.decodeResult,
      PKE.encResult]

open Classical in
theorem local_decQuery (C : Comp) (b flag : Bool) (v w tag k x : List Bool)
    (hist : List (List Bool)) (dq : List Bool → PMF (List Bool)) (bad : List Bool → Prop)
    (hp : ¬ HasPre v w tag x) :
    let state := hist.map (fun c => encodeTuple [v,w,tag,c])
    hybO C b v w tag k dq bad (1,x) (state,flag) = (dq x).map
      (fun a => (PKE.encResult (PKE.decodeResult C.p a),state,flag || decide (bad x))) := by
  classical
  dsimp only
  have hn : (1 : Fin 2) ≠ PKE.encOp := by decide
  have hx : x ∉ hist.map (fun c => encodeTuple [v,w,tag,c]) := by
    intro h
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
    exact hp ⟨c, CPACipher.decodeArgs_encodeTuple [v,w,tag,c]⟩
  simp [hybO,hn,hx,decAns,hp,raises]

end Foundations.CSM
