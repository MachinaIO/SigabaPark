import Definitions.Def_Foundations_CramerShoup_RedLocalDec
import Definitions.Def_Foundations_CramerShoup_RedCipherRun
import Definitions.Def_Foundations_PKE_HybridLocalEnc

/-! # Bounded inspection of adaptive Cramer–Shoup queries

The bound includes both the accepted symmetric decryption length and the actual
encryption machine's maximum output. Even an oversized encryption reply remains
detectable when the adversary submits that exact word for decryption.
-/
namespace Foundations.CSM
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open CramerShoup ElGamalM
variable (C : Comp)

def inspectCap := 6*C.P.width + 2*(Te C+C.ctLen) + 4*(encFinset C.p.msgLens).length + 4

theorem inspectCap_le : inspectCap C + 2 ≤ Nb C := by unfold inspectCap Nb Sz; omega

theorem encAns_long (b : Bool) (v w tag k q : List Bool) (h : inspectCap C < q.length) :
    encAns C b v w tag k q = none := by
  unfold encAns
  split
  next l r hd =>
    split
    next hg =>
      obtain ⟨hl,hr,he⟩ := hg
      have h' := le_length_encFinset (show l.length ∈ C.p.msgLens from hl)
      have eq := congrArg List.length (EtM.decodeArgs_some hd).2
      simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil] at eq
      unfold inspectCap at h
      omega
    next => rfl
  next => rfl

theorem decAns_long (v w tag k : List Bool) (dq : List Bool → PMF (List Bool))
    (hv : v.length = C.P.width) (hw : w.length = C.P.width) (ht : tag.length = C.P.width)
    (hd : ∀ x : List Bool, ciphertextBound C < x.length → dq x = PMF.pure [false])
    (q : List Bool) (h : inspectCap C < q.length) :
    decAns C v w tag k dq q = PMF.pure [false] := by
  classical
  unfold decAns
  split
  next hp =>
    have eq := congrArg List.length (EtM.decodeArgs_some (Classical.choose_spec hp)).2
    simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil,hv,hw,ht] at eq
    unfold inspectCap at h
    simp [symDec,show ¬(Classical.choose hp).length ≤ C.ctLen by omega]
  next => apply hd; unfold inspectCap ciphertextBound at *; omega

theorem encReply_bound (b : Bool) (v w tag k q : List Bool) (hv : v.length = C.P.width)
    (hw : w.length = C.P.width) (ht : tag.length = C.P.width) {μ : PMF (List Bool)}
    (hc : encAns C b v w tag k q = some μ) (c : List Bool) (hmem : c ∈ μ.support) :
    c.length ≤ inspectCap C := by
  unfold encAns at hc
  split at hc
  next l r hd =>
    split at hc
    next h =>
      cases hc
      rw [PMF.mem_support_map_iff] at hmem
      obtain ⟨raw,hr,rfl⟩ := hmem
      rw [← cipher_raw C] at hr
      have hr' := decoded_length _ _ _ hr
      change raw.length ≤ Te C at hr'
      simp only [encodeTuple_cons,encodeTuple_nil,List.length_append,length_frame,List.length_nil,hv,hw,ht]
      unfold inspectCap; omega
    next => contradiction
  next => contradiction

theorem clipped_game_query (b : Bool) (v w tag k : List Bool) (dq : List Bool → PMF (List Bool))
    (hv : v.length = C.P.width) (hw : w.length = C.P.width) (ht : tag.length = C.P.width)
    (hd : ∀ x : List Bool, ciphertextBound C < x.length → dq x = PMF.pure [false])
    (op : Fin 2) (q : List Bool) (history : List (List Bool)) (flag : Bool)
    (hist : ∀ x ∈ history, x.length ≤ inspectCap C) :
    hybO C b v w tag k dq (fun _ => False) (op,q.take (inspectCap C+1)) (history,flag) =
      hybO C b v w tag k dq (fun _ => False) (op,q) (history,flag) := by
  by_cases short : q.length ≤ inspectCap C
  · rw [List.take_of_length_le (by omega)]
  have hl : inspectCap C < q.length := by omega
  have ht' : inspectCap C < (q.take (inspectCap C+1)).length := by simp; omega
  have hn (x : List Bool) (hx : inspectCap C < x.length) : x ∉ history :=
    fun hm => Nat.not_lt_of_le (hist x hm) hx
  by_cases ho : op = PKE.encOp
  · simp [hybO,ho,encAns_long C b v w tag k q hl,encAns_long C b v w tag k _ ht']
  · simp [hybO,ho,hn q hl,hn _ ht',decAns_long C v w tag k dq hv hw ht hd q hl,
      decAns_long C v w tag k dq hv hw ht hd _ ht',raises]

theorem history_bounded_step (b : Bool) (v w tag k : List Bool) (dq : List Bool → PMF (List Bool))
    (bad : List Bool → Prop) (hv : v.length = C.P.width) (hw : w.length = C.P.width)
    (ht : tag.length = C.P.width) (q : Fin 2 × List Bool) (s : List (List Bool) × Bool)
    (hs : s.1.length ≤ 1 ∧ ∀ x ∈ s.1, x.length ≤ inspectCap C)
    (r : List Bool × List (List Bool) × Bool) (hr : r ∈ (hybO C b v w tag k dq bad q s).support) :
    r.2.1.length ≤ 1 ∧ ∀ x ∈ r.2.1, x.length ≤ inspectCap C := by
  rcases q with ⟨op,x⟩
  rcases s with ⟨hist,f⟩
  unfold hybO at hr
  split at hr
  · split at hr
    · rw [PMF.mem_support_pure_iff] at hr; subst r; exact hs
    · next h =>
        simp only [ne_eq,not_not] at h
        subst hist
        cases ha : encAns C b v w tag k x with
        | none => simp [ha] at hr; subst r; exact hs
        | some μ =>
          simp only [ha,PMF.mem_support_map_iff] at hr
          obtain ⟨c,hc,rfl⟩ := hr
          simpa using encReply_bound C b v w tag k x hv hw ht ha c hc
  · split at hr
    · rw [PMF.mem_support_pure_iff] at hr; subst r; exact hs
    · rw [PMF.mem_support_map_iff] at hr; obtain ⟨a,_,rfl⟩ := hr; exact hs

end Foundations.CSM
