import Definitions.Def_Foundations_GaloisOffsetTape
import Definitions.Def_Foundations_OneAssociatedHostGate

/-! One word machine derives J0 from the runtime key and IV, for every
byte length up to a public cap. The fast branch includes the zero IV. -/
namespace Foundations.GaloisIVScheduleTape
open SigabaNeo Cslib Turing Tape Tape.Prog GlueP GGMHM EtMR SchnorrIDR ElGamalM
open GaloisBlockQueries GaloisHashedIV GaloisLaneCoupling GaloisSerializedDigest GaloisConcreteField GaloisPolynomial
abbrev W := List Bool
noncomputable def branch (n : ℕ) : Prog 42 :=
  if n=12 then .prim (.copy 41 10) ⨾ NumberKit.emitW 41 (PRF.funWord (bigEndian 32 1))
  else keepP [8,10] ⨾ putW 11 (PRF.funWord (bits 0)) ⨾ GaloisAuthTape.program 0 n
theorem act (v : NonceBytes) (key : Bits) (s : Store 42) (k : s 8=PRF.funWord key) (w : s 10=bytes v.val) :
    (branch v.val.length).run s 41=PRF.funWord (initial (bits.symm key) v) := by
  by_cases h : v.val.length=12
  · rw [branch,if_pos h,run_seq,NumberKit.run_emitW,GaloisOffsetTape.splitWord]
    simp only [Function.update_self,run_prim,Prim.apply,w,GaloisShortLane.raw v h (bits.symm key),
      show hi (initial (bits.symm key) v)=PRF.wordFun 96 (bytes v.val) from GaloisShortLane.raw v h _,
      initial,if_pos h,GaloisReservedAddress.lower,GaloisCounter.mask]
    have len : (bytes v.val).length=96 := by rw [bytes_len,h]
    rw [GaloisShortLane.upper]
    simp only [short,Equiv.apply_symm_apply]
    have eq := PRF.funWord_wordFun (bytes v.val)
    rw [len] at eq;rw [eq]
  · have g := nonce_machine key v h
    let mask := PRF.funWord (bits (0:R))
    let s₀ := ld ([8,9,10,11]:List (Fin 42)) [PRF.funWord key,[],bytes v.val,mask]
    change (GaloisAuthTape.machine 0 v.val.length).run (encodeTuple [PRF.funWord key,[],bytes v.val,mask])=_ at g
    rw [GaloisAuthTape.machine,run_parseM _ (by unfold Reserved;decide) _ (GaloisAuthTape.shape ..).1 (GaloisAuthTape.shape ..).2 _ _ _ rfl
      (by intro x hx;simp at hx;rcases hx with rfl|rfl|rfl|rfl <;>
          simp [mask,PRF.funWord_length,bytes_len,GaloisAuthTape.cap,GaloisHornerTape.wireBound,GaloisByteTape.total,GaloisByteTape.count] <;> omega)
      (by simp [mask,GGM.length_encodeTuple',PRF.funWord_length,bytes_len,GaloisAuthTape.cap,GaloisHornerTape.wireBound,GaloisByteTape.total,GaloisByteTape.count];omega)] at g
    have eq : Function.update ((keepP [8,10]).run s) 11 mask=s₀ := by
      funext i;by_cases a : i=8 <;> by_cases b : i=10 <;> by_cases c : i=11 <;>
        simp_all [s₀,ld,updApp,run_keepP,Function.update_apply]
    rw [branch,if_neg h,run_seq,run_seq,run_putW,show PRF.funWord (bits (0:R))=mask from rfl,eq]
    have hh := congrArg PMF.support g
    simpa [s₀] using hh
noncomputable def dispatch : List ℕ → Prog 42
  | [] => .prim (.clear 41)
  | n::ns => .prim (.copy 30 10) ⨾ LamportCanonU.test (List.replicate (8*n) none) ⨾ .ifBit 41 (branch n) (dispatch ns)
theorem law (ns : List ℕ) (v : NonceBytes) (key : Bits) (s : Store 42) (k : s 8=PRF.funWord key) (w : s 10=bytes v.val)
    (hn : v.val.length∈ns) : (dispatch ns).run s 41=PRF.funWord (initial (bits.symm key) v) := by
  induction ns generalizing s with
  | nil => simp at hn
  | cons n ns ih =>
    let p := List.replicate (8*n) (none : Option Bool)
    let t := (Prim.copy (30:Fin 42) 10).apply s
    let z := (LamportCanonU.test p).run t
    have zk : z 8=PRF.funWord key := (OneAssociatedHostGate.other p t 8 (by decide) (by decide)).trans (by simp [t,Prim.apply,k])
    have zw : z 10=bytes v.val := (OneAssociatedHostGate.other p t 10 (by decide) (by decide)).trans (by simp [t,Prim.apply,w])
    have g := LamportCanonU.test_correct p t
    have flag : LamportCanonU.FitsWord p (t 30) ↔ v.val.length=n := by simp [p,t,Prim.apply,LamportCanonU.wild,w,bytes_len]
    change (if hd (z 41) then (branch n).run z else (dispatch ns).run z) 41=_
    by_cases e : v.val.length=n
    · rw [show z 41=[true] from g.1.mpr (flag.mpr e)];simp only [hd,List.headD_cons,ite_true]
      exact e ▸ act v key z zk zw
    · rw [show z 41=[] from g.2.mpr (fun bad => e (flag.mp bad))];simp only [hd,List.headD_nil,Bool.false_eq_true,ite_false]
      exact ih z zk zw ((List.mem_cons.mp hn).resolve_left e)
theorem shapes (ns : List ℕ) : (dispatch ns).LoopFree ∧ (dispatch ns).CoinFree := by
  induction ns with
  | nil => exact ⟨trivial,rfl⟩
  | cons n ns ih =>
    have br : (branch n).LoopFree ∧ (branch n).CoinFree := by
      unfold branch;split
      · exact ⟨⟨trivial,DHM.lf_emitW ..⟩,Bool.and_eq_true_iff.mpr ⟨rfl,NumberKit.coinFree_emitW ..⟩⟩
      · exact ⟨⟨lf_keepP _,loopFree_putW ..,(GaloisAuthTape.shape ..).1⟩,Bool.and_eq_true_iff.mpr ⟨cf_keepP _,
          Bool.and_eq_true_iff.mpr ⟨coinFree_putW ..,(GaloisAuthTape.shape ..).2⟩⟩⟩
    exact ⟨⟨trivial,LamportCanonU.lf_test _,br.1,ih.1⟩,Bool.and_eq_true_iff.mpr ⟨rfl,
      Bool.and_eq_true_iff.mpr ⟨LamportCanonU.cf_test _,Bool.and_eq_true_iff.mpr ⟨br.2,ih.2⟩⟩⟩⟩
noncomputable def machine (B : ℕ) := parseM [8,10] (dispatch (List.range (B+1))) (129+8*B) (260+16*B)
theorem compiled (B : ℕ) (key : Bits) (v : NonceBytes) (hv : v.val.length≤B) :
    (machine B).run (encodeTuple [PRF.funWord key,bytes v.val])=PMF.pure (PRF.funWord (initial (bits.symm key) v)) := by
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shapes ..).1 (shapes ..).2 _ _ _ rfl
    (by simp [PRF.funWord_length,bytes_len];omega) (by simp [GGM.length_encodeTuple',PRF.funWord_length,bytes_len];omega)]
  apply congrArg PMF.pure
  exact law _ v key _ (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp;omega)
end Foundations.GaloisIVScheduleTape
