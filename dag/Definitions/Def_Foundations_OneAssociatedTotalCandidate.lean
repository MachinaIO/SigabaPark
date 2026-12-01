import Definitions.Def_Foundations_OneAssociatedWire
import Definitions.Def_Foundations_SigmaPacket
import Definitions.Def_Foundations_EtM_RedCost

/-! Decode a stopped decryption request on every bit string in the adversary
clock. Match the entire nested framing before emitting the reframed one-time
MAC candidate; malformed inputs emit the empty failure word. -/
set_option maxRecDepth 8192
namespace Foundations.OneAssociatedTotalCandidate
open SigabaNeo Tape Tape.Prog Cslib Turing GlueP GGMHM ElGamalM EtMR LamportCanonU
open OneAssociatedCandidate (Entry W cipher signed word)
def pairPat (x y : Pattern) := framePat x ++ framePat y
theorem pair_law (x y : Pattern) (q : W) :
    FitsWord (pairPat x y) q ↔ ∃ a b,q=encodeTuple [a,b] ∧ FitsWord x a ∧ FitsWord y b := by
  rw [pairPat,match_append]
  constructor
  · rintro ⟨u,v,rfl,hu,hv⟩
    obtain ⟨a,rfl,ha⟩ := (match_frame ..).mp hu
    obtain ⟨b,rfl,hb⟩ := (match_frame ..).mp hv
    exact ⟨a,b,by simp [encodeTuple_cons,encodeTuple_nil],ha,hb⟩
  · rintro ⟨a,b,rfl,ha,hb⟩
    exact ⟨_,_,by simp [encodeTuple_cons,encodeTuple_nil],(match_frame ..).mpr ⟨a,rfl,ha⟩,(match_frame ..).mpr ⟨b,rfl,hb⟩⟩

def pat (c t d : ℕ) := pairPat (pairPat (List.replicate c none) (List.replicate t none)) (List.replicate d none)
theorem fit (c t d : ℕ) (q : W) :
    FitsWord (pat c t d) q ↔ ∃ r : Entry,q=cipher r ∧ r.c.length=c ∧ r.t.length=t ∧ r.d.length=d := by
  simp only [pat,pair_law,wild]
  constructor
  · rintro ⟨_,a,rfl,⟨l,r,rfl,hl,hr⟩,ha⟩
    exact ⟨⟨l,r,a⟩,rfl,hl,hr,ha⟩
  · rintro ⟨⟨l,r,a⟩,rfl,hl,hr,ha⟩
    exact ⟨_,_,rfl,⟨_,_,rfl,hl,hr⟩,ha⟩

def forms (N : ℕ) := (List.range (N+1)).flatMap fun c => (List.range (N+1)).flatMap fun t =>
  (List.range (N+1)).map (pat c t)
theorem decode (N : ℕ) (q : W) (hq : q.length≤N) :
    (∃ p∈forms N,FitsWord p q) ↔ (OneAssociatedWire.parse q).isSome := by
  simp only [forms,List.mem_flatMap,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,⟨c,hc,t,ht,d,hd,rfl⟩,h⟩
    obtain ⟨r,rfl,_⟩ := (fit c t d q).mp h
    simp [OneAssociatedWire.parse,OneAssociatedWire.pair,cipher,EtM.decodeArgs_pair]
  · intro h
    obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp h
    have eq := OneAssociatedWire.parse_some hr
    rw [← eq] at hq
    simp [cipher,GGM.length_encodeTuple'] at hq
    exact ⟨_,⟨r.c.length,by omega,r.t.length,by omega,r.d.length,by omega,rfl⟩,(fit ..).mpr ⟨r,eq.symm,rfl,rfl,rfl⟩⟩

def select (N : ℕ) : List Pattern → Prog 42
  | [] => .prim (.clear 41)
  | p::ps => .prim (.copy 30 0) ⨾ test p ⨾ .ifBit 41 (keepP [0] ⨾ OneAssociatedCandidate.program N) (select N ps)
theorem shape (N : ℕ) (ps : List Pattern) : (select N ps).LoopFree ∧ (select N ps).CoinFree := by
  induction ps with
  | nil => exact ⟨trivial,rfl⟩
  | cons p ps ih =>
    exact ⟨⟨trivial,lf_test p,⟨lf_keepP _,(OneAssociatedCandidate.shape N).1⟩,ih.1⟩,by
      simp only [select,CoinFree,coinFreeB,Bool.and_eq_true_iff];exact ⟨trivial,cf_test _,⟨cf_keepP _,(OneAssociatedCandidate.shape N).2⟩,ih.2⟩⟩

open Classical in
theorem select_law (N : ℕ) (ps : List Pattern) (s : Store 42) :
    (select N ps).run s 41 =
      if ∃ p∈ps,FitsWord p (s 0) then (OneAssociatedCandidate.program N).run (inputStore 0 (s 0)) 41 else [] := by
  induction ps generalizing s with
  | nil => simp [select,run_prim,Prim.apply]
  | cons p ps ih =>
    let tmp := (Prim.copy 30 0).apply s
    let z := (test p).run tmp
    have zero : z 0=s 0 := (SigmaPacket.test_other p tmp).trans (by simp [tmp,Prim.apply])
    have got := test_correct p tmp
    change (z 41=[true] ↔ FitsWord p (s 0)) ∧ (z 41=[] ↔ ¬FitsWord p (s 0)) at got
    have clean : (keepP [0]).run z=inputStore 0 (s 0) := by funext i;by_cases e : i=0 <;> simp [run_keepP,inputStore,e,zero]
    change (if hd (z 41) then (OneAssociatedCandidate.program N).run ((keepP [0]).run z) else (select N ps).run z) 41=_
    by_cases yes : FitsWord p (s 0)
    · simp [got.1.mpr yes,hd,clean,yes]
    · simp [got.2.mpr yes,hd,ih,zero,yes]
noncomputable def machine (N : ℕ) := boundedM (select N (forms N)) N
theorem law (N : ℕ) (q : W) (hq : q.length≤N) :
    (machine N).run q=PMF.pure (OneAssociatedWire.candidate q) := by
  classical
  rw [machine,run_boundedM _ (shape ..).1 (shape ..).2,List.take_of_length_le (by omega),select_law]
  simp only [show inputStore (0:Fin 42) q 0=q by simp [inputStore],decode N q hq]
  cases e : OneAssociatedWire.parse q with
  | none => simp [OneAssociatedWire.candidate,e]
  | some r =>
    have eq := OneAssociatedWire.parse_some e
    have size := hq
    rw [← eq] at size
    simp [cipher,GGM.length_encodeTuple'] at size
    have he := OneAssociatedCandidate.law N r (by omega) (by omega) (by omega)
    rw [OneAssociatedCandidate.machine,run_boundedM _ (OneAssociatedCandidate.shape N).1 (OneAssociatedCandidate.shape N).2,eq,List.take_of_length_le (by omega)] at he
    simpa [OneAssociatedWire.candidate,e] using he

def weight (N : ℕ) (p : Pattern) := 55+5*p.length+(OneAssociatedCandidate.program N).pcount
theorem size (N : ℕ) (ps : List Pattern) : (select N ps).pcount≤1+(ps.map (weight N)).sum := by
  induction ps with
  | nil => change 1≤1;decide
  | cons p ps ih =>
    have := count_test p
    have := pcount_keepP [0]
    simp only [select,pcount,List.map_cons,List.sum_cons,weight];omega

theorem cost (N : ℕ) : (machine N).cost ≤ (KM+6*3^42*65*241)*(N+1+((forms N).map (weight N)).sum+2)^2 := by
  apply (cost_boundedM_le _ (shape ..).1 _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  have := size N (forms N);omega
theorem polynomial :
    ∃ K : ℕ,K=(KM+6*3^42*65*241)*1024^2 ∧ ∀ N,(machine N).cost≤K*(N+1)^8 := by
  refine ⟨_,rfl,?_⟩
  intro N
  have length : (forms N).length=(N+1)^3 := by
    simp [forms,List.length_flatMap,List.map_map,Function.comp_def,pow_succ,mul_assoc]
  have point (p : Pattern) (hp : p∈forms N) : weight N p≤512*(N+1) := by
    simp only [forms,List.mem_flatMap,List.mem_map,List.mem_range] at hp
    obtain ⟨c,hc,t,ht,d,hd,rfl⟩ := hp
    simp [weight,pat,pairPat,LamportCanonU.frame_length,OneAssociatedCandidate.program,pcount,pcount_rdL,pcount_frmL];omega
  have count (ps : List Pattern) (b : ∀ p∈ps,weight N p≤512*(N+1)) :
      (ps.map (weight N)).sum≤ps.length*(512*(N+1)) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.succ_mul]
      have H := ih (fun p h => b p (List.mem_cons_of_mem _ h))
      have H' := b p (List.mem_cons_self ..)
      omega
  have h := count _ point
  rw [length] at h
  have lower : N+1≤(N+1)^4 := Nat.le_self_pow (by decide) _
  apply (cost N).trans
  have cap : N+1+((forms N).map (weight N)).sum+2≤1024*(N+1)^4 := by nlinarith [Nat.one_le_pow 4 (N+1) (by omega)]
  calc
    _ ≤ (KM+6*3^42*65*241)*(1024*(N+1)^4)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 2)
    _ = _ := by ring
end Foundations.OneAssociatedTotalCandidate
