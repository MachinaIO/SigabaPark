import Definitions.Def_Foundations_BonehFranklinLookupPort

/-! Public sizing and native response law for the two stopped IBE lookup
ports. The key and hash ports share the same tape and updated cache. The
marker distinguishes extraction abort from a legitimate empty response. -/
namespace Foundations.BonehFranklin.NativeLookup
open SigabaNeo SigabaNeo.Tape.Prog Cslib IndexedSimulator IndexedCacheTape
open ROM (Word)
open scoped ENNReal
def entryBound (P : CP) (L : ℕ) := 8*(L+P.val.q.log2+2)
def budget (P : CP) (N L : ℕ) := (N+1)*(2*entryBound P L+1)+L+2*(P.val.q.log2+1)+1+2*P.val.curve.width+1
noncomputable def machine (P : CP) (N L idx t : ℕ) :=
  LookupPort.stage P (entryBound P L) N idx (budget P N L) t
def marked (d : Ticket) (pub : Bool) : Word := if pub then d.specialBase else []
def base (P : CP) (d : Ticket) (pub : Bool) := if pub then P.val.g1 1 else d.masterBase
def result (P : CP) (d : Ticket) (pub : Bool) (r : Option (Fin P.val.q)) :=
  if pub then point P d r else r.elim [] (extraction P d)
def snapshot (P : CP) (d : Ticket) (pub : Bool) (r : Option (Fin P.val.q)) (s : State P) :=
  encodeTuple [result P d pub r,[(entry P r).1],wire P s.cache]

private theorem entry_ok (P : CP) (L : ℕ) (q : Word) (r : Option (Fin P.val.q)) (hq : q.length≤L) :
    GGMHM.EntOK (entryBound P L) (q,entry P r) := by
  cases r <;> simp [GGMHM.EntOK,entryBound,GGM.encE,GGM.length_encodeTuple',entry,
    BLSBoundedSampler.word] <;> omega
private theorem size (P : CP) (N L : ℕ) (s : Cache P) (n : s.length≤N) (w : ∀ z∈s,z.1.length≤L) :
    (wire P s).length≤N*(2*entryBound P L+1) := by
  have ok : ∀ e∈repr P s,GGMHM.EntOK (entryBound P L) e := by
    intro e he;obtain ⟨z,hz,rfl⟩ := List.mem_map.mp he;exact entry_ok P L _ _ (w z hz)
  exact (Cascade.RedLookup.length_tableWord _ _ ok).trans (Nat.mul_le_mul_right _ (by simpa [IndexedCacheTape.repr] using n))

theorem output_eq (P : CP) (a β ρ z : Fin P.val.q) (pub : Bool) (r : Option (Fin P.val.q)) :
    CacheResponse.reply P (if pub then 1 else a.val) (marked (ticket P a β ρ z) pub) r =
      result P (ticket P a β ρ z) pub r := by
  cases r with
  | none => cases pub <;> rfl
  | some r =>
    cases pub with
    | true => simp [result,point,CacheResponse.reply,Nat.mod_eq_of_lt r.isLt]
    | false =>
      change P.val.g1 (r.val*a.val%P.val.q)=P.val.curve.encPoint (P.val.curve.smul r.val (readPoint P.val (P.val.g1 a.val)))
      rw [Extraction.read_eq,show P.val.g1 a.val=P.val.curve.encPoint (BLSArithmetic.point P a.val) from rfl,BLSExtraction.read_encoded P _ (BLSArithmetic.point_reduced P _),BLSArithmetic.scalar_point]
      exact (CurveOrder.encoded_eq P.val.curve (BLSArithmetic.valid P) _ _).mpr (Nat.mod_mod ..)

theorem native (P : CP) (N L idx t : ℕ) (a β ρ z : Fin P.val.q) (pub : Bool) (q : Word) (s : State P)
    (len : q.length≤L) (n : s.cache.length≤N) (w : ∀ v∈s.cache,v.1.length≤L) :
    let d := ticket P a β ρ z
    BLSOnlineLoss.Dominates (BLSBoundedReduction.keep t)
      ((IndexedSimulator.get P idx q s).map fun v => snapshot P d pub v.1 v.2)
      ((machine P N L idx t).M.run (LookupPort.encoded P q s.cache (base P d pub) (marked d pub))) := by
  let d := ticket P a β ρ z
  let E := entryBound P L
  let B := budget P N L
  have old := size P N L s.cache n w
  have new (r : Option (Fin P.val.q)) : (wire P ((q,r)::s.cache)).length≤B := by
    apply (size P (N+1) L _ (by simp;omega) (by intro v hv;rcases List.mem_cons.mp hv with rfl|hh;exact len;exact w _ hh)).trans
    dsimp [B,budget];omega
  have cap : q.length+(wire P s.cache).length+(2*(P.val.q.log2+1)+1)≤B := by
    dsimp [B,budget];rw [Nat.add_mul,Nat.one_mul];omega
  have ml : (marked d pub).length≤B := by
    have mp : (P.val.g1 β.val).length=2*P.val.curve.width+1 := CurvePoint.point_len ..
    cases pub <;> simp [marked,d,ticket,B,budget,mp]
  have oldOK : ∀ e∈repr P s.cache,GGMHM.EntOK E e := by
    intro e he;obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he;exact entry_ok P L _ _ (w _ hv)
  have h := LookupPort.native P E N idx B t (if pub then 1 else a.val) q (marked d pub) s n oldOK
    (fun r => entry_ok P L _ r len) cap ml new
  have sameBase : base P d pub=P.val.g1 (if pub then 1 else a.val) := by cases pub <;> rfl
  dsimp only
  rw [show base P (ticket P a β ρ z) pub=_ from sameBase]
  simpa only [machine,CacheResponse.packet,snapshot,d,output_eq] using h
end Foundations.BonehFranklin.NativeLookup
