import Definitions.Def_Foundations_CramerShoup_CipherExample

/-! # Failure of the cipher-wrapper law for unrestricted component domains -/

namespace Foundations.CSM.DomainExample
open SigabaNeo Cslib
open CramerShoup
set_option maxRecDepth 8192

private theorem empty_parse : decodeArgs 4 [] = none := by
  cases h : decodeArgs 4 [] with
  | none => rfl
  | some xs =>
    obtain ⟨hl,he⟩ := EtM.decodeArgs_some h
    cases xs with
    | nil => simp at hl
    | cons a as =>
      have := congrArg List.length he
      simp [SigabaNeo.Tape.Prog.encodeTuple_cons] at this

private theorem empty_query (b : Bool) (α β γ : ℕ) (r : Rest) (v w tag : List Bool) :
    hybO bundle b v w tag [] (dqL bundle α r β γ) (badNone α r β γ)
      (Fin.last 1,[]) ([],false) = PMF.pure ([false],([],false)) := by
  have hn : Fin.last 1 ≠ PKE.encOp := by decide
  simp [hybO,PKE.encOp,decAns,HasPre,empty_parse,dqL,OffL,Coll,dec_empty,raises,badNone,PKE.encResult,PKE.decodeResult]

private theorem bit_query (b : Bool) (v w tag : List Bool) (dq : List Bool → PMF (List Bool))
    (bad : List Bool → Prop) :
    hybO bundle b v w tag [] dq bad (0,query) ([],false) =
      PMF.pure (encodeTuple [v,w,tag,[b]],([encodeTuple [v,w,tag,[b]]],false)) := by
  have hm (d : Bool) : PKE.IsMsg bundle.p [d] := by change 1 ∈ ({1} : Finset ℕ); simp
  simp only [hybO,show (0 : Fin 2) = PKE.encOp by rfl,ite_true,ne_eq,not_true_eq_false,ite_false,query,
    hybrid_accepts_pair bundle _ _ (hm false) (hm true) rfl]
  cases b <;> simp [echo]

theorem game_output (b : Bool) (α β γ : ℕ) (r : Rest) :
    (run bundle b adversary α r β γ [] (dqL bundle α r β γ) (badNone α r β γ)).map Prod.fst = PMF.pure [b] := by
  let v := bundle.P.elt β
  let w := bundle.P.elt γ
  let tag := zpOf bundle r β γ
  let O := hybO bundle b v w tag [] (dqL bundle α r β γ) (badNone α r β γ)
  let s : List (List Bool) × Bool := ([],false)
  let word := encodeTuple [v,w,tag,[b]]
  let s' : List (List Bool) × Bool := ([word],false)
  have hv : v.length = group.width := length_elt (C := bundle) β
  have hw : w.length = group.width := length_elt (C := bundle) γ
  have ht : tag.length = group.width := length_elt (C := bundle) _
  have hd : O (Fin.last 1,[]) s = PMF.pure ([false],s) := empty_query b _ _ _ _ _ _ _
  let OE := fun q : Fin 1 × List Bool => O (q.1.castSucc,q.2)
  have he : OE (Fin.last 0,query) s = PMF.pure (word,s') := bit_query b _ _ _ _ _
  change PMF.map Prod.fst (adversary.runWith O _ s) = _
  rw [adversary,QFetchU.machine_law [] 1 O _ s (by rw [hd]; simp),hd,PMF.pure_bind]
  change PMF.map Prod.fst ((QFetchU.machine query replyBound readReply).runWith OE [false] s) = _
  rw [QFetchU.machine_law query replyBound OE _ s (by rw [he]; simpa using reply_length v w tag b hv hw ht),
    he,PMF.pure_bind,LamportR.runWith_closed,read_reply v w tag b hv hw ht,PMF.pure_map,PMF.pure_map]

theorem no_cipher_wrapper (D : PMF ℕ) (B : Machine 2) :
    ¬ CipherLaw bundle adversary D B := by
  intro hb
  let experiment := fun b => D.bind fun α => D.bind fun β => D.bind fun γ =>
    (restLaw bundle D).bind fun r => run bundle b adversary α r β γ []
      (dqL bundle α r β γ) (badNone α r β γ)
  have h := cipherLaw_forces_equal bundle rfl adversary B D hb [] rfl
  change pr (experiment false) win = pr (experiment true) win at h
  have projected (b : Bool) : (experiment b).map Prod.fst = PMF.pure [b] := by
    simp only [experiment,PMF.map_bind,game_output,PMF.bind_const]
  have measure (b : Bool) : pr (experiment b) win = if b then 1 else 0 := by
    change ((experiment b).toOuterMeasure (Prod.fst ⁻¹' ({[true]} : Set (List Bool)))).toReal = _
    rw [← PMF.toOuterMeasure_map_apply,projected,PMF.toOuterMeasure_pure_apply]
    cases b <;> simp
  simp [measure] at h

end Foundations.CSM.DomainExample
