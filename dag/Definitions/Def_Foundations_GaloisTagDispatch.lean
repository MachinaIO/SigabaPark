import Definitions.Def_Foundations_GaloisIVLookup
import Definitions.Def_Foundations_GaloisShortTape

/-! Authenticate variable-length associated data and ciphertext with one
bounded program, then return the configured prefix on its output tape. -/
set_option maxRecDepth 4096
namespace Foundations.GaloisTagDispatch
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM EtMR SchnorrIDR ElGamalM
open GaloisBlockQueries GaloisSerializedDigest GaloisConcreteField GaloisPolynomial GaloisPrefixBound GaloisLengths GaloisConcreteEncoding
abbrev W := List Bool
def select (src : Fin 42) (branch : ℕ → Prog 42) : List ℕ → Prog 42
  | [] => .prim (.clear 41)
  | n::ns => .prim (.copy 30 src) ⨾ LamportCanonU.test (List.replicate (8*n) none) ⨾ .ifBit 41 (branch n) (select src branch ns)
def view (s : Store 42) (k : Bits) (x : Input) (mask : Bits) :=
  ∀ i∈([8,9,10,11] : List (Fin 42)),s i=ld [8,9,10,11] [PRF.funWord k,bytes x.ad,bytes x.ct,PRF.funWord mask] i
theorem select_law (src : Fin 42) (br : ℕ → Prog 42) (ns : List ℕ) (s : Store 42) (n : ℕ) (hn : n∈ns)
    (S : Store 42 → Prop) (start : S s) (hlen : ∀ y,S y → (y src).length=8*n)
    (stable : ∀ y z,S y → (∀ i : Fin 42,i≠30 → i≠41 → z i=y i) → S z)
    (v : W) (h : ∀ y,S y → (br n).run y 41=v) : (select src br ns).run s 41=v := by
  induction ns generalizing s with
  | nil => simp at hn
  | cons m ns ih =>
    let p := List.replicate (8*m) (none : Option Bool)
    let y := (Prim.copy (30:Fin 42) src).apply s
    let z := (LamportCanonU.test p).run y
    have ok : S z := stable s z start (fun i a b => (OneAssociatedHostGate.other p y i a b).trans (by simp [y,Prim.apply,a]))
    have flag : LamportCanonU.FitsWord p (y 30) ↔ n=m := by simp [p,y,Prim.apply,LamportCanonU.wild,hlen s start]
    have g := LamportCanonU.test_correct p y
    change (if hd (z 41) then (br m).run z else (select src br ns).run z) 41=_
    by_cases e : n=m
    · rw [show z 41=[true] from g.1.mpr (flag.mpr e)];simp only [hd,List.headD_cons,ite_true]
      exact e ▸ h z ok
    · rw [show z 41=[] from g.2.mpr (fun bad => e (flag.mp bad))];simp only [hd,List.headD_nil,Bool.false_eq_true,ite_false]
      exact ih z ((List.mem_cons.mp hn).resolve_left e) ok
theorem select_shape (src : Fin 42) (br : ℕ → Prog 42) (ns : List ℕ) (ok : ∀ n,(br n).LoopFree ∧ (br n).CoinFree) :
    (select src br ns).LoopFree ∧ (select src br ns).CoinFree := by
  induction ns with
  | nil => exact ⟨trivial,rfl⟩
  | cons n ns ih =>
    exact ⟨⟨trivial,LamportCanonU.lf_test _,(ok n).1,ih.1⟩,Bool.and_eq_true_iff.mpr ⟨rfl,
      Bool.and_eq_true_iff.mpr ⟨LamportCanonU.cf_test _,Bool.and_eq_true_iff.mpr ⟨(ok n).2,ih.2⟩⟩⟩⟩
theorem select_count (B C : ℕ) (src : Fin 42) (br : ℕ → Prog 42) (ns : List ℕ)
    (ok : ∀ i∈ns,i≤B ∧ (br i).pcount≤C) : (select src br ns).pcount≤1+ns.length*(40*B+10+C) := by
  induction ns with
  | nil => simp [select,pcount]
  | cons n ns ih =>
    obtain ⟨h,c⟩ := ok n (by simp)
    have g := LamportCanonU.count_test (List.replicate (8*n) none)
    have tail := ih (fun i hi => ok i (by simp [hi]))
    simp only [List.length_replicate] at g
    simp only [select,pcount,List.length_cons];rw [Nat.succ_mul ns.length];omega
def branch (a c : ℕ) : Prog 42 := keepP [8,9,10,11] ⨾ GaloisAuthTape.program a c
def program (B : ℕ) := select 9 (fun a => select 10 (branch a) (List.range (B+1))) (List.range (B+1))
def cap (B : ℕ) := 1024+64*B
noncomputable def full (B : ℕ) := parseM [8,9,10,11] (program B) (cap B) (cap B)
noncomputable def machine (B t : ℕ) := (full B).andThenLin (ChainReplay.takeM t)
theorem shapes (B : ℕ) : (program B).LoopFree ∧ (program B).CoinFree := by
  apply select_shape;intro a;apply select_shape;intro c
  exact ⟨⟨lf_keepP _,(GaloisAuthTape.shape ..).1⟩,Bool.and_eq_true_iff.mpr ⟨cf_keepP _,(GaloisAuthTape.shape ..).2⟩⟩
theorem full_law (B : ℕ) (key mask : Bits) (x : Input) (ha : x.ad.length≤B) (hc : x.ct.length≤B) :
    (full B).run (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask])=
      (GaloisAuthTape.machine x.ad.length x.ct.length).run (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask]) := by
  let s := ld ([8,9,10,11] : List (Fin 42)) [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask]
  rw [full,run_parseM _ (by unfold Reserved;decide) _ (shapes ..).1 (shapes ..).2 _ _ _ rfl
    (by simp [cap,PRF.funWord_length,bytes_len];omega) (by simp [cap,GGM.length_encodeTuple',PRF.funWord_length,bytes_len];omega),
    GaloisAuthTape.machine,run_parseM _ (by unfold Reserved;decide) _ (GaloisAuthTape.shape ..).1 (GaloisAuthTape.shape ..).2 _ _ _ rfl
    (by intro a h;simp at h;rcases h with rfl|rfl|rfl|rfl <;> simp [GaloisAuthTape.cap,GaloisHornerTape.wireBound,GaloisByteTape.total,GaloisByteTape.count,PRF.funWord_length,bytes_len] <;> omega)
    (by simp [GaloisAuthTape.cap,GaloisHornerTape.wireBound,GaloisByteTape.total,GaloisByteTape.count,PRF.funWord_length,bytes_len,GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  let S := fun y => view y key x mask
  have stable (y z : Store 42) (h : S y) (e : ∀ i : Fin 42,i≠30 → i≠41 → z i=y i) : S z := by
    intro i hi
    exact (e i (by simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> decide) (by simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> decide)).trans (h i hi)
  apply select_law 9 _ _ s x.ad.length (by simp;omega) S (fun i h => rfl) _ stable
  · intro y h
    apply select_law 10 _ _ y x.ct.length (by simp;omega) S h _ stable
    · intro z h
      have eq : (keepP [8,9,10,11]).run z=s := by
        funext i
        by_cases hz : i∈([8,9,10,11]:List (Fin 42))
        · simpa [run_keepP,hz] using h i hz
        · simp at hz
          simp [s,run_keepP,ld,updApp,hz.1,hz.2.1,hz.2.2.1,hz.2.2.2,Function.update_apply]
      rw [branch,run_seq,eq]
    · intro z h;simpa [ld,updApp,bytes_len] using congrArg List.length (h 10 (by decide))
  · intro y h;simpa [ld,updApp,bytes_len] using congrArg List.length (h 9 (by decide))
theorem compiled (B t u : ℕ) (hw : t+u=128) (key mask : Bits) (x : Input) (ha : x.ad.length≤B) (hc : x.ct.length≤B) :
    let tag := digest block.toEmbedding lengthBlock.toEmbedding (bits.symm key) x + bits.symm mask
    (machine B t).run (encodeTuple [PRF.funWord key,bytes x.ad,bytes x.ct,PRF.funWord mask])=
    PMF.pure (PRF.funWord (tagPrefix t u hw tag)) := by
  rw [machine,Machine.run_andThenLin,full_law B key mask x ha hc,←Machine.run_andThenLin]
  exact GaloisShortTape.correct t u hw key mask x
theorem branch_count (a c : ℕ) : (branch a c).pcount≤100000*(a+c+1) := by
  have h := pcount_keepP [8,9,10,11]
  simp [branch,GaloisAuthTape.program,GaloisByteTape.program,GaloisByteTape.load,GaloisHornerTape.program,GaloisHornerTape.round,
    GaloisMultiplyTape.program,GaloisMultiplyTape.step,GaloisMultiplyTape.advance,pcount,pcount_putW,pcount_rep,
    pcount_mvL,GaloisBinary.mask,Prog.nop,DHM.pcount_emitW,GaloisByteTape.padding,GaloisByteTape.suffix,
    GaloisByteTape.len64,GaloisByteTape.total,GaloisByteTape.count];omega
theorem resource : ∃ K : ℕ,K=500000*(KM*300000^2)*((KM+6*3^42*65*241)*16) ∧
    ∀ B t,(machine B t).cost≤K*(B+1)^6*(t+1)^2 := by
  refine ⟨_,rfl,fun B t => ?_⟩
  let C := 1+(B+1)*(40*B+10+200000*(B+1))
  have inner (a : ℕ) (ha : a≤B) : (select 10 (branch a) (List.range (B+1))).pcount≤C := by
    apply (select_count B (200000*(B+1)) _ _ _ ?_).trans_eq (by simp [C])
    intro i hi
    have h : i≤B := Nat.le_of_lt_succ (List.mem_range.mp hi)
    exact ⟨h,(branch_count a i).trans (by omega)⟩
  have outer := select_count B C 9 (fun a => select 10 (branch a) (List.range (B+1))) (List.range (B+1))
    (fun a ha => And.intro (Nat.le_of_lt_succ (List.mem_range.mp ha)) (inner a (Nat.le_of_lt_succ (List.mem_range.mp ha))))
  change (program B).pcount≤_ at outer
  simp only [List.length_range,C] at outer
  have f : (full B).cost≤KM*300000^2*(B+1)^6 := by
    apply (cost_parseM_le _ (shapes ..).1 _ _).trans
    have h : cap B+[8,9,10,11].length*(8*cap B+2)+(program B).pcount+2≤300000*(B+1)^3 := by
      simp only [cap,List.length_cons,List.length_nil];nlinarith [Nat.zero_le (B^3),Nat.zero_le (B^2)]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans_eq (by ring)
  have tz := cost_boundedM_le (mvL (41:Fin 42) 0 t) (lf_mvL ..) t
  have g : (ChainReplay.takeM t).cost≤(KM+6*3^42*65*241)*(4*(t+1))^2 := by
    apply tz.trans;apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left;simp [pcount_mvL];omega
  exact (Machine.cost_andThenLin_le_mul ..).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left 500000 f) g).trans_eq (by ring))
end Foundations.GaloisTagDispatch
