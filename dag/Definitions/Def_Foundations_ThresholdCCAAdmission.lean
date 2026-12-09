import Definitions.Def_Foundations_NonceRouteGrammar
import Definitions.Def_Foundations_ThresholdCCAOpenPort

/-! # Bounded canonical request admission for the encryption and opening channels -/
namespace Foundations.ThresholdCCAAdmission
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM
open GenericThresholdSig (Word)
open NonceRouteGrammar (pattern scan weight)
open RejectionAdmission (acceptsPattern)

def lengths (enc : Bool) (m d : ℕ) := if enc then [m,m,d] else [m,d]
def choices (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) :=
  (List.range (T+1)).filter (fun n => !enc || n∈p.msgLens)
def tags (p : ThresholdDec.Params) (T : ℕ) := (List.range (T+1)).filter (·∈p.adLens)
def shapes (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) :=
  (choices p enc T).flatMap fun n => (tags p T).map (lengths enc n)

def admitted (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) (q : Word) : Bool :=
  (shapes p enc T).any fun ns => acceptsPattern (pattern ns) q

theorem grammar (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) (q : Word) :
    admitted p enc T q=true ↔ ∃ n≤T, (enc=true → n∈p.msgLens) ∧
      ∃ d≤T,d∈p.adLens ∧ ∃ xs : List Word,xs.map List.length=lengths enc n d ∧ q=encodeTuple xs := by
  cases enc <;> simp [admitted,shapes,choices,tags,List.any_eq_true,NonceRouteGrammar.match_frames,Nat.lt_succ_iff]
  all_goals aesop

def emb (i : Fin 6) : Fin 42 := if i=4 then 41 else ⟨i.val,by omega⟩
private theorem inj : Function.Injective emb := by decide
def code (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) : Prog 42 := (scan (shapes p enc T)).map emb
noncomputable def machine (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) := boundedM (code p enc T) T

private theorem mapping (P : Prog 6) : ((P.map emb).LoopFree ↔ P.LoopFree) ∧
    (P.map emb).coinFreeB=P.coinFreeB ∧ (P.map emb).pcount=P.pcount := by
  induction P <;> simp_all [Prog.map,LoopFree,coinFreeB,pcount]

theorem law (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) (q : Word) (hq : q.length≤T) :
    (machine p enc T).run q = PMF.pure (if admitted p enc T q then [true] else []) := by
  let P := scan (shapes p enc T)
  have lf := (mapping P).1.mpr (NonceRouteGrammar.scan_lf _)
  have cf : (P.map emb).CoinFree := (mapping P).2.1.trans (NonceRouteGrammar.scan_cf _)
  change (boundedM (P.map emb) T).run q=_
  rw [run_boundedM _ lf cf,List.take_of_length_le (hq.trans (Nat.le_succ T))]
  change PMF.pure ((P.map emb).run (inputStore 0 q) (emb 4))=_
  rw [run_map inj,Function.Injective.extend_apply inj,NonceRouteGrammar.scan_run]
  rfl

private theorem sum_bound (xs : List ℕ) (U : ℕ) (h : ∀ x∈xs,x≤U) : xs.sum≤xs.length*U := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have z := h x (by simp)
    have t := ih (fun v hv => h v (by simp [hv]))
    simp [Nat.succ_mul];omega

theorem weight_bound (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) :
    weight (shapes p enc T)≤(T+1)^2*(36*T+27) := by
  let ss := shapes p enc T
  have bound : ∀ ns∈ss,6*(2*ns.sum+ns.length)+9≤36*T+27 := by
    intro ns h
    obtain ⟨m,hm,ds⟩ := List.mem_flatMap.mp h
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ds
    have mlt := List.mem_range.mp (List.mem_filter.mp hm).1
    have dlt := List.mem_range.mp (List.mem_filter.mp hd).1
    cases enc <;> simp [lengths] <;> omega
  have len : ∀ xs : List ℕ,(xs.flatMap fun n => (tags p T).map (lengths enc n)).length=xs.length*(tags p T).length := by
    intro xs;induction xs with
    | nil => simp
    | cons x xs ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]
  have cm : (choices p enc T).length≤T+1 := (List.length_filter_le ..).trans_eq (List.length_range ..)
  have cd : (tags p T).length≤T+1 := (List.length_filter_le ..).trans_eq (List.length_range ..)
  have card : ss.length≤(T+1)^2 := by simpa [ss,shapes,len,pow_two] using Nat.mul_le_mul cm cd
  apply (sum_bound _ _ (by intro x hx;obtain ⟨ns,h,rfl⟩ := List.mem_map.mp hx;exact bound ns h)).trans
  simp only [List.length_map]
  exact Nat.mul_le_mul_right _ card

theorem cost (p : ThresholdDec.Params) (enc : Bool) (T : ℕ) :
    (machine p enc T).cost≤(KM+6*3^42*65*241)*(100*(T+1)+(T+1)^2*(36*T+27))^2 := by
  let P := scan (shapes p enc T)
  apply (cost_boundedM_le _ ((mapping P).1.mpr (NonceRouteGrammar.scan_lf _)) _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have z := NonceRouteGrammar.scan_count (shapes p enc T)
  have w := weight_bound p enc T
  rw [(mapping P).2.2]
  dsimp only [P]
  omega

end Foundations.ThresholdCCAAdmission
