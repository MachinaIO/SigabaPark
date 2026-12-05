import Definitions.Def_Foundations_RejectionCPACost
import Definitions.Def_Foundations_NonceSealReduction

/-! In the CPA query the first two frames have the same admitted length.
In the integrity query there is just one plaintext frame. The AD and nonce
fields use the same grammar for both interfaces. -/
namespace Foundations.NonceRouteGrammar
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog RejectionAdmission
abbrev W := List Bool

def pattern : List ℕ → Pattern
  | [] => []
  | n::ns => cells n ++ some false :: pattern ns

theorem match_frames (ns : List ℕ) (q : W) :
    acceptsPattern (pattern ns) q = true ↔
      ∃ xs : List W, xs.map List.length = ns ∧ q = encodeTuple xs := by
  induction ns generalizing q with
  | nil =>
    constructor
    · intro h; exact ⟨[],rfl,by simpa [acceptsPattern,pattern,encodeTuple_nil] using h⟩
    · rintro ⟨xs,h,rfl⟩; have e : xs = [] := by simpa using h
      subst xs; rfl
  | cons n ns ih =>
    simp only [pattern,cells_spec]
    constructor
    · rintro ⟨w,rest,hw,rfl,hr⟩
      cases rest with
      | nil => simp [acceptsPattern] at hr
      | cons b rest =>
        cases b <;> simp [acceptsPattern] at hr
        obtain ⟨ws,hs,rfl⟩ := (ih _).mp hr
        exact ⟨w::ws,by simp [hw,hs],by simp [encodeTuple_cons,NumberKit.frame_eq,List.append_assoc]⟩
    · rintro ⟨xs,h,rfl⟩
      cases xs with
      | nil => simp at h
      | cons w ws =>
        simp only [List.map_cons,List.cons.injEq] at h
        exact ⟨w,false::encodeTuple ws,h.1,by simp [encodeTuple_cons,NumberKit.frame_eq,List.append_assoc],
          by simpa [acceptsPattern] using (ih _).mpr ⟨ws,h.2,rfl⟩⟩

def lengths (privacy : Bool) (m d iv : ℕ) := if privacy then [m,m,d,iv] else [m,d,iv]

def shapes (p : AEAD.Params) (privacy : Bool) :=
  (p.msgLens.sort (· ≤ ·)).flatMap fun m => (p.adLens.sort (· ≤ ·)).map fun d => lengths privacy m d p.nonceLen

def valid (p : AEAD.Params) (privacy : Bool) (q : W) :=
  (shapes p privacy).any fun ns => acceptsPattern (pattern ns) q

theorem admitted (p : AEAD.Params) (privacy : Bool) (q : W) :
    valid p privacy q = true ↔ ∃ m ∈ p.msgLens, ∃ d ∈ p.adLens,
      ∃ xs : List W, xs.map List.length = lengths privacy m d p.nonceLen ∧ q = encodeTuple xs := by
  simp [valid,shapes,List.any_eq_true,match_frames]

def scan : List (List ℕ) → Prog 6
  | [] => .prim (.clear 4)
  | ns::rest => .prim (.copy 3 0) ⨾ test (pattern ns) ⨾ .ifBit 4 (Prog.nop 4) (scan rest)

theorem scan_run (ss : List (List ℕ)) (s : Store 6) :
    (scan ss).run s 4 = if ss.any (fun ns => acceptsPattern (pattern ns) (s 0)) then [true] else [] := by
  induction ss generalizing s with
  | nil => simp [scan,run_prim,Prim.apply]
  | cons ns ss ih =>
    let v := (Prim.copy 3 0).apply s
    let z := (test (pattern ns)).run v
    have h0 : z 0 = s 0 := (run_eq_of_preserves _ (test_cf _) (test_pres _ _ (by decide) (by decide)) v).trans
      (by simp [v,Prim.apply])
    have h4 : z 4 = if acceptsPattern (pattern ns) (s 0) then [true] else [] := by
      simpa [z,v,Prim.apply] using test_result (pattern ns) v
    change (if hd (z 4) then (Prog.nop 4).run z else (scan ss).run z) 4 = _
    cases hh : acceptsPattern (pattern ns) (s 0) <;> simp [h4,hh,hd,run_nop,ih,h0]

theorem scan_lf (ss : List (List ℕ)) : (scan ss).LoopFree := by
  induction ss with
  | nil => trivial
  | cons ns ss ih => exact ⟨trivial,test_lf _,trivial,ih⟩
theorem scan_cf (ss : List (List ℕ)) : (scan ss).CoinFree := by
  induction ss with
  | nil => rfl
  | cons ns ss ih => simpa [scan,CoinFree,coinFreeB,Prog.nop] using And.intro (test_cf (pattern ns)) ih
theorem scan_pres (ss : List (List ℕ)) (i : Fin 6) (h3 : i ≠ 3) (h4 : i ≠ 4) : (scan ss).Preserves i := by
  induction ss with
  | nil => simp [scan,Preserves,Prim.writes,h4]
  | cons ns ss ih => simp [scan,Preserves,Prim.writes,h3,h4,test_pres _ _ h3 h4,Prog.nop,ih]

theorem pattern_length (ns : List ℕ) : (pattern ns).length = 2*ns.sum + ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp [pattern,RejectionCPA.cell_length,ih]; omega

def weight (ss : List (List ℕ)) := (ss.map fun ns => 6*(2*ns.sum+ns.length)+9).sum
theorem scan_count (ss : List (List ℕ)) : (scan ss).pcount ≤ weight ss+1 := by
  induction ss with
  | nil => decide
  | cons ns ss ih =>
    have h := RejectionCPA.test_count (pattern ns)
    rw [pattern_length] at h
    simp [scan,pcount,Prog.nop,weight] at ih ⊢
    omega

end Foundations.NonceRouteGrammar
