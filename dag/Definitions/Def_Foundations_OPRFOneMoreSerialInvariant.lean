import Definitions.Def_Foundations_OPRFOneMoreInitializedTarget
import Definitions.Def_Foundations_OPRFOneMoreTargetHash

/-! # Ticket conservation and success of the serialized one-more journal
The challenge ledger splits at the next unread ticket. The prefix stores precisely the
groups assigned to first-hash inputs. A fresh first lookup moves one ticket across
this boundary, and digest insertion cannot change its position. -/
namespace Foundations.OPRFOneMoreSerialInvariant
open SigabaNeo Cslib ROM OPRFOneMoreClient OPRFOneMoreTapeView OPRFOneMoreHashTransaction
open OPRFOneMoreFirstCache OPRFOneMoreOutputTape
variable {G : Type} [DecidableEq G]

structure Valid (C : Codec G Word) (T : Table) (s : Cache Word G Word) (bank : List G) (l : Ledger G) : Prop where
  represents : Represents C.group T s
  covered : Covered s
  split : l.challenges=s.first.map Prod.snd ++ bank
  count : T.length=s.first.length

theorem initial (C : Codec G Word) (xs : List G) :
    Valid C [] {} xs ⟨xs,0⟩ := ⟨empty _,by simp [Covered],rfl,rfl⟩

theorem allocate (C : Codec G Word) (T : Table) (s : Cache Word G Word) (x : Word)
    (g : G) (xs : List G) (l : Ledger G) (v : Valid C T s (g::xs) l) :
    let r := next C s T x g xs
    Valid C r.table r.cache r.bank l ∧ x∈inputs r.cache ∧ xs.length≤r.bank.length := by
  intro r
  cases h : s.first.lookup x with
  | none =>
    simp only [r,next,h]
    refine ⟨⟨extend _ _ _ _ _ v.represents h,?_,?_,?_⟩,by simp [inputs,putFirst],le_rfl⟩
    · intro t ht
      simpa [inputs,putFirst] using Or.inl (b:=t.1.1=x) (v.covered t ht)
    · simpa [putFirst] using v.split
    · simp [putFirst,v.count]
  | some y =>
    simp only [r,next,h]
    obtain ⟨pre,post,eq,_⟩ := List.lookup_eq_some_iff.mp h
    exact ⟨v,by simp [inputs,eq],by simp⟩

section
local instance : BEq Word := instBEqOfDecidableEq
theorem digest (C : Codec G Word) (T : Table) (s : Cache Word G Word) (xs : List G)
    (l : Ledger G) (v : Valid C T s xs l) (x : Word) (g : G) (V : PMF Word)
    (hx : x∈inputs s) (r : Word × Cache Word G Word) (hr : r∈(secondLaw V s x g).support) :
    Valid C T r.2 xs l := by
  unfold secondLaw at hr
  cases h : s.second.lookup (x,g) with
  | none =>
    rw [h] at hr
    obtain ⟨y,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    refine ⟨v.represents,?_,v.split,v.count⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|old
    · exact hx
    · exact v.covered _ old
  | some y =>
    rw [h,PMF.mem_support_pure_iff] at hr
    exact hr ▸ v

end

noncomputable def bit (C : Codec G Word) (power : G → G) (w : Word) (l : Ledger G) :=
  (readOutput C w).elim false fun a => targetWin power (a,l)

theorem terminal (C : Codec G Word) (power : G → G) (T : Table) (s : Cache Word G Word)
    (xs : List G) (l : Ledger G) (v : Valid C T s xs l) :
    bit C power (output C s) l = sourceWin power (s,l.solves) := by
  classical
  rw [bit,reads]
  change targetWin power (pairs s,l)=_
  rw [←score power s l.solves]
  have eq : (pairs s).filter (rightDH power l) =
      (pairs s).filter (rightDH power ⟨s.first.map Prod.snd,l.solves⟩) := by
    apply Finset.filter_congr
    intro z hz
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    change rightDH power l (assign s t.1) ↔ rightDH power ⟨s.first.map Prod.snd,l.solves⟩ (assign s t.1)
    have h : (assign s t.1).1 < (s.first.map Prod.snd).length := by
      change (@List.idxOf _ (instBEqOfDecidableEq) t.1.1 (inputs s)) < _
      simpa only [inputs,List.length_map] using (@List.idxOf_lt_length_of_mem _ t.1.1 (instBEqOfDecidableEq) _ _ (v.covered t ht))
    simp only [rightDH,v.split,List.getElem?_append_left h]
  simp only [targetWin,view,eq]
  rfl

end Foundations.OPRFOneMoreSerialInvariant
