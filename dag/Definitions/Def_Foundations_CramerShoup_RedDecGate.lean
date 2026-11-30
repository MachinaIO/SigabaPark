import Definitions.Def_Foundations_CramerShoup_RedQueryBound

/-! # Extracting the AE decryption request from a Cramer–Shoup query

The route reconstructs the entire ciphertext, so malformed inputs and trailing
data are excluded. An empty AE ciphertext still produces a one-cell frame.
-/
namespace Foundations.CSM.DecGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM
variable (C : CramerShoup.Comp)

def matchesPrefix (v w tag x : List Bool) := x = encodeTuple [v,w,tag,rawC C x]

theorem extract (v w tag c : List Bool) (hv : v.length < Nb C) (hw : w.length < Nb C)
    (ht : tag.length < Nb C) (hc : c.length ≤ C.ctLen) :
    rawC C (encodeTuple [v,w,tag,c]) = c := by
  have hn : c.length < Nb C := by unfold Nb Sz; omega
  have last := scan_frame c [] (Nb C) hn
  simp only [List.append_nil] at last
  simp [rawC,encodeTuple_cons,encodeTuple_nil,scan_frame,hv,hw,ht,last,List.take_of_length_le hc]

theorem test (v w tag x : List Bool) (hv : v.length < Nb C) (hw : w.length < Nb C)
    (ht : tag.length < Nb C) : matchesPrefix C v w tag x ↔
      ∃ c, c.length ≤ C.ctLen ∧ decodeArgs 4 x = some [v,w,tag,c] := by
  constructor
  · intro h; refine ⟨rawC C x,(raw_lengths C x).2.2,?_⟩
    calc decodeArgs 4 x = decodeArgs 4 (encodeTuple [v,w,tag,rawC C x]) := congrArg _ h
         _ = _ := CPACipher.decodeArgs_encodeTuple [v,w,tag,rawC C x]
  · rintro ⟨c,hc,hd⟩
    have he := (EtM.decodeArgs_some hd).2
    subst x
    simp only [matchesPrefix,extract C v w tag c hv hw ht hc]

def route : Move (Nb C) :=
  (Move.read 3 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 4 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 5 0 (by decide) (by decide) (by decide)).seq <|
  (Move.read 6 0 (by decide) (by decide) (by decide)).seq <|
  (Move.copy 7 6).seq <|
  (Move.softRead 8 7 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 8 7 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 8 7 (by decide) (by decide) (by decide)).seq <|
  (Move.softRead 9 7 (by decide) (by decide) (by decide)).seq <|
  (Move.takeWord 10 9 (by decide) C.ctLen (by unfold Nb Sz; omega)).seq <|
  (Move.copy 11 10).seq <| (Move.write 12 3 (by decide)).seq <| (Move.write 12 4 (by decide)).seq <|
  (Move.write 12 5 (by decide)).seq <| (Move.write 12 11 (by decide)).seq <|
  (Move.equal 6 12 13).seq <| Move.choose 13 (Move.write 1 10 (by decide)) (Move.clear 1)

open Classical in
theorem run (v w tag x : List Bool) (hv : v.length < Nb C) (hw : w.length < Nb C)
    (ht : tag.length < Nb C) (hx : x.length < Nb C) :
    ((route C).machine C).run (encodeTuple [v,w,tag,x]) =
      PMF.pure (if matchesPrefix C v w tag x then MultiTapeTM.frame (rawC C x) else []) := by
  have hc := (raw_lengths C x).2.2
  have hct : C.ctLen < Nb C := by unfold Nb Sz; omega
  have hi : (encodeTuple [v,w,tag,x]).length ≤ nn C := by
    simp [encodeTuple_cons,encodeTuple_nil,nn]; omega
  rw [Move.run_machine _ _ _ hi]
  · simp (config := {maxSteps := 600000}) [route,matchesPrefix,rawC,Move.seq,Move.read,Move.copy,Move.softRead,
        Move.takeWord,Move.write,Move.equal,Move.choose,Move.clear,hd_cons,inputStore,encodeTuple_cons,
        encodeTuple_nil,peel_frame,peel_single,List.append_assoc]
    split <;> rfl
  · simp (config := {maxSteps := 600000}) [route,Move.seq,Move.read,Move.copy,Move.softRead,Move.takeWord,
      Move.write,Move.equal,Move.choose,Move.clear,hd_cons,inputStore,encodeTuple_cons,encodeTuple_nil,
      peel_frame,peel_single,List.append_assoc,hv,hw,ht,hx,hv.le,hw.le,ht.le,hct.le]

theorem bounded : Bounded (fun C _ => (route C).machine C) := by
  apply bounded_route; intro C
  simp only [route,Move.seq,Move.read,Move.copy,Move.softRead,Move.takeWord,Move.write,Move.equal,
    Move.choose,Move.clear,Route.seq,Route.read,Route.copy,Route.write,Route.clear]; decide

open CramerShoup

open Classical in
theorem dec_answer (v w tag k x : List Bool) (dq : List Bool → PMF (List Bool))
    (hv : v.length = C.P.width) (hw : w.length = C.P.width) (ht : tag.length = C.P.width)
    (hd : ∀ q, ciphertextBound C < q.length → dq q = PMF.pure [false]) :
    decAns C v w tag k dq x =
      if matchesPrefix C v w tag x then symDec C k (rawC C x) else dq x := by
  classical
  have hn : C.P.width < Nb C := by unfold Nb Sz; omega
  have eq := test C v w tag x (by omega) (by omega) (by omega)
  unfold decAns
  by_cases hp : HasPre v w tag x
  · rw [dif_pos hp]
    let c := Classical.choose hp
    have hc : decodeArgs 4 x = some [v,w,tag,c] := Classical.choose_spec hp
    have he := (EtM.decodeArgs_some hc).2
    by_cases small : c.length ≤ C.ctLen
    · rw [if_pos (eq.mpr ⟨c,small,hc⟩)]
      have hr : rawC C x = c := he ▸ extract C v w tag c (by omega) (by omega) (by omega) small
      rw [hr]
    · have hno : ¬ matchesPrefix C v w tag x := by
        intro h
        obtain ⟨a,ha,hh⟩ := eq.mp h
        rw [hc] at hh
        simp at hh
        exact small (hh ▸ ha)
      have hx := congrArg List.length he
      simp [encodeTuple_cons,encodeTuple_nil,hv,hw,ht] at hx
      have hl : ciphertextBound C < x.length := by unfold ciphertextBound; omega
      simp [hno,symDec,c] at small ⊢
      rw [hd _ hl]
      simp [symDec,c] at small ⊢ <;> omega
  · have hno : ¬ matchesPrefix C v w tag x := by
      intro h; obtain ⟨c,_,hc⟩ := eq.mp h; exact hp ⟨c,hc⟩
    simp [hp,hno]

theorem discard {Y : Type} (b : Bool) (k q : List Bool) (hist : List (List Bool)) (f : List (List Bool) → PMF Y) :
    (AE.ccaOracle C.pC C.e true b k (1,q) hist).bind (fun r => f r.2) = f hist := by
  by_cases h : q ∈ hist <;> simp [AE.ccaOracle,h,PMF.bind_map,Function.comp_def]

open Classical in
theorem forward (b : Bool) (v w tag k x : List Bool) (hist : List (List Bool))
    (dq : List Bool → PMF (List Bool)) (hv : v.length = C.P.width) (hw : w.length = C.P.width)
    (ht : tag.length = C.P.width) (hd : ∀ q, ciphertextBound C < q.length → dq q = PMF.pure [false]) :
    let wrap := fun c => encodeTuple [v,w,tag,c]
    let replay := x ∈ hist.map wrap
    let send := matchesPrefix C v w tag x
    let req := if send ∧ ¬replay then rawC C x else []
    hybO C b v w tag k dq (fun _ => False) (1,x) (hist.map wrap,false) =
      (AE.ccaOracle C.pC C.e true b k (1,req) hist).bind fun (a,cs) =>
        if replay then PMF.pure ([],cs.map wrap,false)
        else if send then PMF.pure (PKE.encResult (PKE.decodeResult C.p a),cs.map wrap,false)
        else (dq x).map fun z => (PKE.encResult (PKE.decodeResult C.p z),cs.map wrap,false) := by
  classical
  intro wrap replay send req
  have hop : (1 : Fin 2) ≠ PKE.encOp := by decide
  by_cases hr : replay
  · have hm : x ∈ hist.map wrap := hr
    simp only [hr,ite_true]
    rw [discard C b k req hist (fun cs => PMF.pure (([] : List Bool),cs.map wrap,false))]
    simp [hybO,hop,hm]
  · have hm : x ∉ hist.map wrap := hr
    simp only [hr,ite_false]
    by_cases hs : send
    · simp only [hs,ite_true,← PMF.bind_pure_comp]
      have he : x = wrap (rawC C x) := hs
      have hn : rawC C x ∉ hist := fun hc => hm (he ▸ List.mem_map_of_mem hc)
      have hl := (raw_lengths C x).2.2
      simp [req,hs,hr,AE.ccaOracle,hn,hybO,hop,hm,dec_answer C v w tag k x dq hv hw ht hd,
        show matchesPrefix C v w tag x from hs,symDec,hl,PMF.bind_map,PMF.map_comp,
        Function.comp_def,raises]
      exact (PMF.bind_pure_comp _ _).symm
    · simp only [hs,ite_false]
      rw [discard C b k req hist (fun cs => (dq x).map fun z => (PKE.encResult (PKE.decodeResult C.p z),cs.map wrap,false))]
      simp [hybO,hop,hm,dec_answer C v w tag k x dq hv hw ht hd,show ¬matchesPrefix C v w tag x from hs,raises]

end Foundations.CSM.DecGate
