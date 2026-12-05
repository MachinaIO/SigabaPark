import Definitions.Def_Foundations_LengthGateRelay

/-! # Machine encoders for raw, length-checked hash domains
Malformed source requests are translated to a word one bit too long for the
target codec. Valid requests use the actual deterministic evaluator. -/
namespace Foundations.WordHashEncoder
open SigabaNeo Cslib HashComposeMachineView KeyedMachineCompose

abbrev Domain (lens : Finset ℕ) := {q : W // q.length ∈ lens}

noncomputable instance (lens : Finset ℕ) : Fintype (Domain lens) := by
  let inj : Domain lens → Relay.WordLe (lens.sup id) := fun q => ⟨q.val,Finset.le_sup (f:=id) q.property⟩
  letI : Finite (Domain lens) := Finite.of_injective inj (fun a b eq => Subtype.ext (congrArg (fun z : Relay.WordLe (lens.sup id) => z.val) eq))
  exact Fintype.ofFinite _

def codec {Y : Type} (P : W → Prop) [DecidablePred P] (out : Y ↪ W) : Codec {w // P w} Y where
  encodeQuery w := (0,w.val)
  decodeQuery q := if h : P q.2 then some ⟨q.2,h⟩ else none
  decodeQuery_eq_some_iff := by
    rintro ⟨o,w⟩ x
    obtain rfl : o=0 := Subsingleton.elim _ _
    by_cases h : P w
    · simp only [h,dif_pos,Option.some.injEq,Prod.mk.injEq,true_and,Subtype.ext_iff];exact eq_comm
    · have ne : x.val ≠ w := fun eq => h (eq ▸ x.property)
      simp [h,ne]
  encodeReply _ := out

def source {Y : Type} (lens : Finset ℕ) (out : Y ↪ W) : Codec (Domain lens) Y := codec (fun w => w.length ∈ lens) out
def target {Y : Type} (B : ℕ) (out : Y ↪ W) : Codec (Relay.WordLe B) Y := codec (fun w => w.length ≤ B) out

def bad (B : ℕ) : W := List.replicate (B+1) false

def code {K : Type} (lens : Finset ℕ) (B : ℕ) (h : K → Domain lens → Relay.WordLe B) (k : K) (q : W) :=
  if ok : q.length ∈ lens then (h k ⟨q,ok⟩).val else bad B

noncomputable def encoder {K Y : Type} (lens : Finset ℕ) (B T : ℕ) (out : Y ↪ W)
    (h : K → Domain lens → Relay.WordLe B) (M : K → Machine)
    (hm : ∀ k (q : Domain lens),(M k).run q.val=PMF.pure (h k q).val) :
    Encoder (source lens out) (target B out) h T (B+1) where
  program k := LengthGateRelay.machine lens T (bad B) (M k)
  code := code lens B h
  computes k q hq := by
    let e : W → W := code lens B h k
    have v (w : W) (hw : w.length ∈ lens) : (M k).run w=PMF.pure (e w) := by
      simpa [e,code,hw] using hm k ⟨w,hw⟩
    have eq := LengthGateRelay.law lens T (bad B) (M k) e v q hq
    by_cases ok : q.length ∈ lens <;> simpa [e,code,ok] using eq
  length k q _ := by unfold code;split <;> rename_i ok
                     · exact (h k ⟨q,ok⟩).property.trans (Nat.le_succ _)
                     · simp [bad]
  parse k q := by
    by_cases ok : q.length ∈ lens
    · simp [code,source,target,codec,ok,(h k ⟨q,ok⟩).property]
    · simp [code,source,target,codec,ok,bad]
  reply _ _ _ := rfl

end Foundations.WordHashEncoder
