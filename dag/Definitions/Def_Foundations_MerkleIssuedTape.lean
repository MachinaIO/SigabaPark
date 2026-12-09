import Definitions.Def_Foundations_MerkleSlotRequests
import Definitions.Def_Foundations_Cascade_RedLookup

/-! # Tape lookup for certificates issued during adaptive Merkle signing
Each row records the complete node address, index and signed word. The same
table represents both internal certificates and final message signatures. -/
namespace Foundations.MerkleIssuedTape
open SigabaNeo IndexedSignatureTree MerkleSlotRequests
open Cascade.RedLookup GGM GGMHM
abbrev W := List Bool

theorem entry {I K : Type} (pk : Node I → K) (serial : K → W) (m : W) :
    ∀ (pre base : List I) (i : I) (tail : List I),
      (base++pre,i,if tail=[] then m else serial (pk ((base++pre)++[i]))) ∈
        entries pk serial m base (pre++i::tail)
  | [],base,i,[] => by simp [entries]
  | [],base,i,j::r => by simp [entries]
  | a::pre,base,i,tail => by
    have ih := entry pk serial m pre (base++[a]) i tail
    cases pre with
    | nil => simpa [entries] using ih
    | cons b pre => simpa [entries,List.append_assoc] using ih

def rows (pk : Node W → W) (log : List (Node W × W)) :=
  log.flatMap fun e => entries pk id e.2 [] e.1

theorem contains (pk : Node W → W) (log : List (Node W × W)) (v : Node W) (i w : W) :
    (v,i,w) ∈ rows pk log ↔ issued (fun u => (pk u,())) id log v i w := by
  constructor
  · intro h
    obtain ⟨e,he,hh⟩:=List.mem_flatMap.mp h
    refine ⟨e,he,?_⟩
    rcases member pk id e.2 [] e.1 v i w hh with ⟨p,hp,ht,hw⟩|⟨p,t,hp,ht,hn,hw⟩
    · simpa using Or.inl (b:=∃ t : List W,t≠[] ∧ e.1=v++i::t ∧ w=pk (v++[i])) (And.intro (by simpa [hp] using ht : e.1=v++[i]) hw.symm)
    · exact Or.inr ⟨t,hn,by simpa [hp] using ht,hw⟩
  · rintro ⟨e,he,h⟩
    apply List.mem_flatMap.mpr
    refine ⟨e,he,?_⟩
    rcases h with ⟨ht,hw⟩|⟨t,hn,ht,hw⟩
    · rw [ht,←hw];simpa using entry pk id e.2 v [] i []
    · rw [ht,hw];simpa [hn] using entry pk id e.2 v [] i t

def addr (e : Node W × W × W) := encodeTuple [encodeTuple e.1,e.2.1,e.2.2]

theorem unique : Function.Injective addr := by
  rintro ⟨v,i,w⟩ ⟨v',i',w'⟩ eq
  have hh:=encodeTuple_injective eq
  simpa [encodeTuple_injective.eq_iff] using hh

def table (rs : List (Node W × W × W)) : VTable := rs.map fun z => (addr z,true,[])

theorem lookup (rs : List (Node W × W × W)) (z : Node W × W × W) :
    lookV (table rs) (addr z) = if z∈rs then some (true,[]) else none := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    by_cases eq : a=z
    · subst a;simp [lookV,table]
    · simpa [lookV,table,unique.eq_iff,eq,Ne.symm eq] using ih

theorem issuedLookup (Be n B : ℕ) (pk : Node W → W) (log : List (Node W × W)) (v : Node W) (i w : W)
    (hc : (table (rows pk log)).length≤n) (he : ∀ e∈table (rows pk log),EntOK Be e)
    (hB : (encodeTuple [addr (v,i,w),tableWord (table (rows pk log))]).length≤B) :
    (lookupM Be n B).run (encodeTuple [addr (v,i,w),tableWord (table (rows pk log))]) =
      PMF.pure (resultWord (if (v,i,w)∈rows pk log then some (true,[]) else none)) := by
  rw [run_lookupM _ _ _ _ _ hc he hB,lookup]

end Foundations.MerkleIssuedTape
