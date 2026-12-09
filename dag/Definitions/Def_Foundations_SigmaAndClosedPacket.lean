import Definitions.Def_Foundations_SigmaAndClosedCost
import Definitions.Def_Foundations_SigmaClosedGuard

/-! Exact nested framing for AND. On canonical inputs the verifier executes
both component verifiers. It rejects every other word, including extra suffixes. -/
namespace Foundations.SigmaAndClosedPacket
open SigabaNeo Cslib SigmaAndABI LamportCanonU SigmaPacket MerkleBounds
abbrev Word := List Bool
def wildPat (n : ℕ) : Pattern := List.replicate n none
def pat : Field → Pattern
  | .shared n => wildPat n
  | .paired a b => layout [wildPat a,wildPat b]

theorem layouts (ps : List Pattern) (ws : List Word) :
    FitsWord (layout ps) (encodeTuple ws) ↔ List.Forall₂ FitsWord ps ws := by
  rw [layout_iff]
  constructor
  · rintro ⟨v,eq,hv⟩
    rwa [←encodeTuple_injective eq] at hv
  · intro h;exact ⟨ws,rfl,h⟩

theorem cell (f : Field) (w : Word) : FitsWord (pat f) w ↔ ∃ c : Cell,c.layout=f ∧ c.encode=w := by
  cases f with
  | shared n =>
    rw [pat,wildPat,wild]
    constructor
    · intro h;exact ⟨.shared w,congrArg Field.shared h,rfl⟩
    · rintro ⟨c,h,rfl⟩;cases c <;> cases h;rfl
  | paired a b =>
    rw [pat,layout_iff]
    constructor
    · rintro ⟨ws,rfl,hs⟩
      cases hs with
      | cons ha tail =>
        cases tail with
        | cons hb tail =>
          cases tail
          exact ⟨.paired _ _,congrArg₂ Field.paired ((wild ..).mp ha) ((wild ..).mp hb),rfl⟩
    · rintro ⟨c,h,rfl⟩;cases c with
      | shared => cases h
      | paired x y =>
        cases h
        exact ⟨[x,y],rfl,.cons ((wild ..).mpr rfl) (.cons ((wild ..).mpr rfl) .nil)⟩

theorem fields (fs : List Field) (ws : List Word) :
    List.Forall₂ FitsWord (fs.map pat) ws ↔ ∃ cs : List Cell,cs.map Cell.layout=fs ∧ cs.map Cell.encode=ws := by
  induction fs generalizing ws with
  | nil =>
    constructor
    · intro h;cases h;exact ⟨[],rfl,rfl⟩
    · rintro ⟨cs,h,rfl⟩;cases cs <;> cases h;exact .nil
  | cons f fs ih =>
    constructor
    · intro h
      cases h with
      | cons head tail =>
        obtain ⟨c,hf,hw⟩ := (cell ..).mp head
        obtain ⟨cs,hfs,hws⟩ := (ih _).mp tail
        exact ⟨c::cs,by simp [hf,hfs],by simp [hw,hws]⟩
    · rintro ⟨cs,h,rfl⟩;cases cs with
      | nil => cases h
      | cons c cs =>
        simp only [List.map_cons,List.cons.injEq] at h
        exact .cons ((cell ..).mpr ⟨c,h.1,rfl⟩) ((ih _).mpr ⟨cs,h.2,rfl⟩)

def packet (A B : Interface) (pw : Word) (h : ℕ) :=
  layout (pw.map some :: (spec A B h SigmaProtocol.Alg.verify).map pat)

theorem packet_iff (A B : Interface) (pw : Word) (h : ℕ) (w : Word) :
    FitsWord (packet A B pw h) w ↔ ∃ cs : List Cell,cs.map Cell.layout=spec A B h SigmaProtocol.Alg.verify ∧ outer cs pw=w := by
  rw [packet,layout_iff]
  constructor
  · rintro ⟨ws,rfl,hs⟩
    cases hs with
    | cons head tail =>
      obtain rfl := (literal ..).mp head
      obtain ⟨cs,eq,rfl⟩ := (fields ..).mp tail
      exact ⟨cs,eq,rfl⟩
  · rintro ⟨cs,hl,rfl⟩
    exact ⟨_,rfl,.cons ((literal ..).mpr rfl) ((fields ..).mpr ⟨cs,hl,rfl⟩)⟩

theorem pos (A B : Interface) (pw : Word) (h : ℕ) : 0<(packet A B pw h).length := by
  simp only [packet,layout,List.length_append,frame_length];omega

noncomputable def checked (A B : Interface) (pw : Word) (h : ℕ) : Impl SigmaProtocol.sig where
  machine j := if j=SigmaProtocol.Alg.verify then SigmaClosedGuard.machine (packet A B pw h) ((implementation A B pw.length h).machine j)
               else (implementation A B pw.length h).machine j
  deterministic j d := by
    split
    · exact SigmaClosedGuard.deterministic _ _ ((implementation A B pw.length h).deterministic j d)
    · exact (implementation A B pw.length h).deterministic j d

theorem canonical (A B : Interface) (pw : Word) (h : ℕ) (cs : List Cell) (j : SigmaProtocol.Alg)
    (hj : cs.map Cell.layout=spec A B h j) :
    ((checked A B pw h).machine j).run (outer cs pw)=((implementation A B pw.length h).machine j).run (outer cs pw) := by
  by_cases eq : j=SigmaProtocol.Alg.verify
  · subst j
    have fit := (packet_iff A B pw h (outer cs pw)).mpr ⟨cs,hj,rfl⟩
    simp [checked,SigmaClosedGuard.run _ _ (pos ..),fit]
  · simp [checked,eq]

theorem reject (A B : Interface) (pw : Word) (h : ℕ) (w : Word)
    (bad : ¬ ∃ cs : List Cell,cs.map Cell.layout=spec A B h SigmaProtocol.Alg.verify ∧ outer cs pw=w) :
    ((checked A B pw h).machine SigmaProtocol.Alg.verify).run w=PMF.pure [] := by
  have nf := mt (packet_iff A B pw h w).mp bad
  simp [checked,SigmaClosedGuard.run _ _ (pos ..),nf]

def input (A B : Interface) (pw : Word) (h : ℕ) : SigmaAndClosedCost.Input := ⟨A,B,pw.length,h⟩

theorem pattern_len (A B : Interface) (pw : Word) (h : ℕ) :
    (packet A B pw h).length ≤ 32*(SigmaAndClosedCost.size (input A B pw h)+1) := by
  change (layout [pw.map some,pat (.paired A.statement B.statement),pat (.paired A.commit B.commit),
    pat (.shared h),pat (.paired A.response B.response)]).length ≤ _
  simp only [layout,List.length_append,frame_length,List.length_map,pat,wildPat,List.length_replicate,List.length_nil]
  unfold SigmaAndClosedCost.size input SigmaAndClosedCost.localSize
  dsimp only
  omega

theorem uniform : ∃ C d : ℕ,∀ (A B : Interface) (pw : Word) (h : ℕ),
    SigmaProtocol.cost (checked A B pw h) ≤ C*(SigmaAndClosedCost.size (input A B pw h)+1)^d := by
  obtain ⟨C,d,cost⟩ := SigmaAndClosedCost.uniform
  obtain ⟨K,e,gate⟩ := SigmaClosedGuard.uniform
  let bound (i : SigmaAndClosedCost.Input) := C*(SigmaAndClosedCost.size i+1)^d
  have hb : SigmaAndClosedCost.P bound := ⟨C,d,fun _ => le_rfl⟩
  have hs : SigmaAndClosedCost.P SigmaAndClosedCost.size := linear (fun _ => Nat.le_succ _)
  have hp := (MerkleBounds.const 32).mul (hs.add (MerkleBounds.const 1))
  have hg := (MerkleBounds.const K).mul (((hp.add hb).add (MerkleBounds.const 1)).pow e)
  obtain ⟨U,v,H⟩ := hb.add hg
  refine ⟨U,v,fun A B pw h => ?_⟩
  let i := input A B pw h
  have orig := cost i
  have vcost := SigmaAndClosedCost.each
    (⟨[],0,0,0,0,0,implementation A B pw.length h⟩ : Interface) SigmaProtocol.Alg.verify
  change ((implementation A B pw.length h).machine _).cost ≤ SigmaProtocol.cost (implementation A B pw.length h) at vcost
  change SigmaProtocol.cost (implementation A B pw.length h) ≤ bound i at orig
  have guarded := gate (packet A B pw h) ((implementation A B pw.length h).machine SigmaProtocol.Alg.verify)
  have le := Nat.mul_le_mul_left K (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add (pattern_len A B pw h) (vcost.trans orig)) 1) e)
  have gateLe := guarded.trans le
  apply le_trans _ (H i)
  change _ ≤ bound i + K*(32*(SigmaAndClosedCost.size i+1)+bound i+1)^e
  apply le_trans _ (Nat.add_le_add orig gateLe)
  unfold SigmaProtocol.cost
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,Nat.add_zero]
  change _ ≤ _ + (_+_)
  simp only [checked]
  norm_num [SigmaProtocol.Alg.verify,Machine.cost] <;> omega

end Foundations.SigmaAndClosedPacket
