import Definitions.Def_Foundations_GaloisIVScheduleTape
import Definitions.Def_Foundations_ThresholdOracleClock
import Definitions.Def_Foundations_OutQuery

/-! A stateful primitive lookup driven by a runtime hash key and IV.
The fixed public cap is shared by all IVs in the adaptive schedule. -/
set_option maxRecDepth 12000
namespace Foundations.GaloisIVLookup
open Cslib Turing SigabaNeo Tape Tape.Prog GlueP GGMHM EtMR SchnorrIDR ElGamalM
open GaloisHashedIV GaloisBlockQueries GaloisSerializedDigest GaloisConcreteField GaloisPolynomial
open GaloisIVScheduleTape (W dispatch branch)
theorem branch_size (n : ℕ) : (branch n).pcount≤100000*(n+1) := by
  unfold branch;split
  · simp [pcount,DHM.pcount_emitW,PRF.funWord_length];omega
  · have k := pcount_keepP [8,10]
    simp [GaloisAuthTape.program,GaloisByteTape.program,GaloisByteTape.load,GaloisHornerTape.program,GaloisHornerTape.round,
      GaloisMultiplyTape.program,GaloisMultiplyTape.step,GaloisMultiplyTape.advance,pcount,pcount_putW,pcount_rep,
      pcount_mvL,GaloisBinary.mask,Prog.nop,DHM.pcount_emitW,GaloisByteTape.padding,GaloisByteTape.suffix,
      GaloisByteTape.len64,GaloisByteTape.total,GaloisByteTape.count,PRF.funWord_length];omega
theorem size (B : ℕ) (ns : List ℕ) (cap : ∀ n∈ns,n≤B) :
    (dispatch ns).pcount≤1+ns.length*(101000*(B+1)) := by
  induction ns with
  | nil => simp [dispatch,pcount]
  | cons n ns ih =>
    have ht := LamportCanonU.count_test (List.replicate (8*n) none)
    have hb := branch_size n
    have hx := cap n (by simp)
    have hs := ih (fun x h => cap x (by simp [h]))
    simp only [List.length_replicate] at ht
    simp only [dispatch,pcount,List.length_cons];rw [Nat.succ_mul ns.length];omega
theorem base_cost : ∃ K : ℕ,K=KM*110000^2 ∧ ∀ B,(GaloisIVScheduleTape.machine B).cost≤K*(B+1)^4 := by
  refine ⟨_,rfl,fun B => ?_⟩
  have s := size B (List.range (B+1)) (by simpa using fun x (hx : x<B+1) => Nat.le_of_lt_succ hx)
  simp only [List.length_range] at s
  apply (cost_parseM_le _ (GaloisIVScheduleTape.shapes ..).1 _ _).trans
  have h : 260+16*B+[8,10].length*(8*(129+8*B)+2)+(dispatch (List.range (B+1))).pcount+2 ≤ 110000*(B+1)^2 := by
    simp only [List.length_cons,List.length_nil];nlinarith
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans_eq (by ring)
noncomputable def address (B j : ℕ) := (GaloisIVScheduleTape.machine B).andThenLin (GaloisOffsetTape.machine j)
noncomputable def machine (B j : ℕ) : Machine 1 := OutQ.outQuery (ThresholdOracleClock.machine (address B j)) 128
theorem law {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (B j : ℕ) (key : Bits) (v : NonceBytes) (st : σ)
    (hv : v.val.length≤B) (limit : ∀ w s z,z∈(O (0,w) s).support → z.1.length≤128) :
    (machine B j).runWith O (encodeTuple [PRF.funWord key,bytes v.val]) st =
      O (0,PRF.funWord (GaloisVariableCounter.offset (initial (bits.symm key) v) j)) st := by
  rw [machine,OutQ.runWith_outQuery _ _ O _ _ (ThresholdOracleClock.halts _ _ _ _) limit,
    ThresholdOracleClock.law,LamportR.runWith_closed,address,Machine.run_andThenLin,GaloisIVScheduleTape.compiled B key v hv,
    PMF.pure_bind,GaloisOffsetTape.run,PMF.pure_map,PMF.pure_bind]
  rfl
def baseK := 500000*(KM*110000^2)*((KM+6*3^42*65*241)*1024^2)
theorem resource : ∃ K : ℕ,K=314*(baseK+2)^2*baseK ∧ ∀ B j,(machine B j).cost≤K*(B+1)^12 := by
  obtain ⟨k,rfl,hk⟩ := base_cost
  obtain ⟨g,rfl,hg⟩ := GaloisOffsetTape.resource
  refine ⟨_,rfl,fun B j => ?_⟩
  have c : (address B j).cost≤baseK*(B+1)^4 :=
    (Machine.cost_andThenLin_le_mul ..).trans ((Nat.mul_le_mul (Nat.mul_le_mul_left _ (hk B)) (hg j)).trans_eq (by unfold baseK;ring))
  have t := (address B j).time_le_cost.trans c
  have one : 1≤(B+1)^4 := by nlinarith [Nat.zero_le (B^2),Nat.zero_le (B^3),Nat.zero_le (B^4)]
  have t' : (address B j).time+2≤(baseK+2)*(B+1)^4 := by nlinarith
  have hh := (OutQ.cost_outQuery_le (ThresholdOracleClock.machine (address B j)) 128).trans
    (Nat.mul_le_mul_left _ (ThresholdOracleClock.cost (address B j)))
  apply hh.trans
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left t' 2)) c)).trans_eq (by ring)
end Foundations.GaloisIVLookup
