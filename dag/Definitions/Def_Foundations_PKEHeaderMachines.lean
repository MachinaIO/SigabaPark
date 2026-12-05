import Definitions.Def_Foundations_PKEHeaderRelay
import Definitions.Def_Foundations_Impl_GenericThresholdDec_Wires

/-! Tape algorithms for §12.7. Input fields are source parameter word, key,
fixed-width header, payload (message or ciphertext). The decryption wrapper
carries the supplied header across the source decryption call. Its returned
word has the PKE success/rejection tag; decoding enforces target message lengths. -/
set_option maxRecDepth 8000
namespace Foundations.PKE.HeaderMachines
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing MultiTapeTM ElGamalM GlueP GGMHM
open AuthenticatedHeader
open SchnorrM.SchnorrImpl (cf_seq)
abbrev W := List Bool

def route (N : ℕ) (decryption : Bool) : Prog 42 :=
  frmN 5 1 N ⨾ frmN 5 2 N ⨾
  (if decryption then frmN 5 4 N ⨾ frmN 41 5 (6*N+3) ⨾ frmN 41 3 N
   else mvL 3 4 N ⨾ frmN 5 3 (2*N) ⨾ .prim (.copy 41 5))

theorem route_shape (N : ℕ) (b : Bool) : (route N b).LoopFree ∧ (route N b).CoinFree := by
  cases b
  · exact ⟨⟨lf_frmN ..,lf_frmN ..,lf_mvL ..,lf_frmN ..,trivial⟩,
      cf_seq (cf_frmN ..) (cf_seq (cf_frmN ..) (cf_seq (cf_mvL ..) (cf_seq (cf_frmN ..) rfl)))⟩
  · exact ⟨⟨lf_frmN ..,lf_frmN ..,lf_frmN ..,lf_frmN ..,lf_frmN ..⟩,
      cf_seq (cf_frmN ..) (cf_seq (cf_frmN ..) (cf_seq (cf_frmN ..) (cf_seq (cf_frmN ..) (cf_frmN ..))))⟩

noncomputable def router (N : ℕ) (b : Bool) := parseM [1,2,3,4] (route N b) (N+1) (8*N+4)

theorem route_law (N : ℕ) (b : Bool) (pw k d m : W) (hw : pw.length≤N) (hk : k.length≤N)
    (hd : d.length≤N) (hm : m.length≤N) :
    (router N b).run (encodeTuple [pw,k,d,m]) = PMF.pure
    (if b then encodeTuple [encodeTuple [pw,k,m],d] else encodeTuple [pw,k,pack d m]) := by
  rw [router,run_parseM _ (by unfold Reserved;decide) _ (route_shape ..).1 (route_shape ..).2 _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro a (rfl|rfl|rfl|rfl) <;> omega)
    (by simp [ElGamalR.length_encodeTuple];omega)]
  have ready : ∀ i : Fin 42, ld [1,2,3,4] [pw,k,d,m] i =
      (if i=1 then pw else if i=2 then k else if i=3 then d else if i=4 then m else []) := by
    intro i; fin_cases i <;> rfl
  cases b <;> simp only [route,Bool.false_eq_true,ite_false,ite_true,run_seq]
  all_goals
    rw [run_frmN (o:=5) (a:=1) (by decide) N _ (by simpa [ready] using hw)]
    rw [run_frmN (o:=5) (a:=2) (by decide) N _ (by simpa [ready] using hk)]
  · rw [run_mvL (i:=3) (j:=4) (by decide)]
    rw [run_frmN (o:=5) (a:=3) (by decide) _ _ (by simp [ready,List.take_of_length_le hm];omega)]
    simp [run_prim,Prim.apply,ready,List.take_of_length_le hm,pack,encodeTuple_cons,encodeTuple_nil,List.append_assoc]
  · rw [run_frmN (o:=5) (a:=4) (by decide) N _ (by simpa [ready] using hm)]
    rw [run_frmN (o:=41) (a:=5) (by decide) _ _ (by simp [ready,Prog.length_frame];omega)]
    rw [run_frmN (o:=41) (a:=3) (by decide) N _ (by simpa [ready] using hd)]
    simp [ready,encodeTuple_cons,encodeTuple_nil,List.append_assoc]

def raw (d : W) : W → W
  | true::m => if m.take d.length=d then true::m.drop d.length else [false]
  | _ => [false]

theorem raw_law (p : Params) (d w : W) : encResult (decodeResult p (raw d w)) = unpack p d w := by
  cases w with
  | nil => rfl
  | cons b m => cases b <;> simp [raw,decodeResult,encResult,unpack] <;> split_ifs <;> simp_all [decodeResult,encResult]

def checkP (D : ℕ) : Prog 42 :=
  .ifBit 1 (.prim (.tail 1) ⨾ mvL 3 1 D ⨾ .prim (.eq 3 2 4) ⨾
    .ifBit 4 (.prim (.copy 41 1) ⨾ .prim (.cons 41 true)) (NumberKit.emitW 41 [false]))
    (NumberKit.emitW 41 [false])

theorem check_shape (D : ℕ) : (checkP D).LoopFree ∧ (checkP D).CoinFree := by
  refine ⟨⟨⟨trivial,lf_mvL ..,trivial,⟨trivial,trivial⟩,DHM.lf_emitW ..⟩,DHM.lf_emitW ..⟩,?_⟩
  have h := cf_mvL (3:Fin 42) 1 D
  simp only [Prog.CoinFree] at h ⊢
  simp [checkP,coinFreeB,h,NumberKit.emitW,Prog.nop]

noncomputable def checkM (N D : ℕ) := parseM [1,2] (checkP D) (N+1) (4*N+2)

theorem check_law (N D : ℕ) (w d : W) (hw : w.length≤N) (hd : d.length=D) (hD : D≤N) :
    (checkM N D).run (encodeTuple [w,d]) = PMF.pure (raw d w) := by
  rw [checkM,run_parseM _ (by unfold Reserved;decide) _ (check_shape ..).1 (check_shape ..).2 _ _ _ rfl
    (by simp only [List.mem_cons,List.not_mem_nil,or_false]; rintro a (rfl|rfl) <;> omega)
    (by simp [ElGamalR.length_encodeTuple];omega)]
  cases w with
  | nil => simp [checkP,run_ifBit,ld,updApp,NumberKit.run_emitW,raw]
  | cons b m =>
    cases b <;> simp [checkP,run_ifBit,ld,updApp,NumberKit.run_emitW,raw,run_seq,run_prim,
      Prim.apply,run_mvL (by decide : (3:Fin 42)≠1),hd]
    split_ifs <;> simp_all

noncomputable def encrypt (N : ℕ) (I : Impl sig) := (router N false).andThenLin (HybridRelay.localEnc I)
noncomputable def decrypt (N D : ℕ) (I : Impl sig) :=
  Carry.carry (router N true) (GenericThresholdDec.Wires.decoded (I.machine Alg.dec))
    (checkM (max N (I.machine Alg.dec).time) D) (14*N+8)

theorem encryption (p : Params) (N : ℕ) (I : Impl sig) (k d m : W)
    (hp : (paramsWord p).length≤N) (hk : k.length≤N) (hd : d.length≤N) (hm : m.length≤N) :
    (encrypt N I).run (encodeTuple [paramsWord p,k,d,m]) = enc p I k (pack d m) := by
  rw [encrypt,Machine.run_andThenLin,route_law _ _ _ _ _ _ hp hk hd hm,PMF.pure_bind]
  exact HybridRelay.run_localEnc ..

theorem decryption (p src : Params) (N D : ℕ) (I : Impl sig) (k d c : W)
    (hp : (paramsWord src).length≤N) (hk : k.length≤N) (hd : d.length=D) (hD : D≤N) (hc : c.length≤N) :
    ((decrypt N D I).run (encodeTuple [paramsWord src,k,d,c])).map (fun w => encResult (decodeResult p w)) =
      AuthenticatedHeader.decrypt p src I d k c := by
  let M := I.machine Alg.dec
  have hnorm : (GenericThresholdDec.Wires.decoded M).run (encodeTuple [paramsWord src,k,c]) = dec src I k c := by
    rw [GenericThresholdDec.Wires.decoded_run,dec,Glue.out1_eq_map _ _ rfl]
  rw [decrypt,Carry.run_carry_tuple _ _ _ _ _ _ [d] (route_law N true _ _ _ _ hp hk (hd.trans_le hD) hc)
    (by simp [ElGamalR.length_encodeTuple];omega),hnorm,PMF.map_bind,AuthenticatedHeader.decrypt,← PMF.bind_pure_comp]
  apply Cslib.Probability.PMF.bind_congr_on_support
  intro w hw
  rw [check_law _ _ _ d ((ElGamalR.length_out1_le I Alg.dec _ _ _ hw).trans (Nat.le_max_right ..))
    hd (hD.trans (Nat.le_max_left ..)),PMF.pure_map]
  simp [raw_law]


def parseBudget (N : ℕ) := KM*(200*(N+1))^2
theorem router_cost (N : ℕ) (b : Bool) : (router N b).cost ≤ parseBudget N := by
  apply (cost_parseM_le _ (route_shape N b).1 _ _).trans
  unfold parseBudget
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  cases b <;> simp [route,pcount,pcount_frmN,pcount_mvL] <;> omega
theorem check_cost (N D : ℕ) (h : D≤N) : (checkM N D).cost ≤ parseBudget N := by
  apply (cost_parseM_le _ (check_shape D).1 _ _).trans
  unfold parseBudget
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  simp [checkP,pcount,pcount_mvL,DHM.pcount_emitW] <;> omega

def jointBudget (N S : ℕ) :=
  500000*parseBudget N*(500000*S*(KM*(16*(S+1))^2)) +
  250000000000*parseBudget N*parseBudget (max N S)*Carry.onFirstFactor (14*N+8)*
    (500000*S*((KM+6*3^42*65*241)*(20*(S+1))^2))

theorem joint_cost (N D : ℕ) (I : Impl sig) (hd : D≤N) :
    (encrypt N I).cost+(decrypt N D I).cost ≤ jointBudget N (cost I) := by
  let M := I.machine Alg.dec
  have hm : M.cost ≤ cost I := by unfold M cost Machine.cost;omega
  have ht : M.time ≤ cost I := (show M.time ≤ M.cost by unfold Machine.cost;omega).trans hm
  have hdec := (Machine.cost_andThenLin_le_mul M (GenericThresholdDec.Wires.decodeM M.time)).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (GenericThresholdDec.Wires.decode_cost M.time))
  apply Nat.add_le_add
  · exact (Machine.cost_andThenLin_le_mul ..).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (router_cost N false)) (HybridRelay.localEnc_cost I))
  · apply (Carry.cost_carry_le ..).trans
    unfold Carry.carryFactor
    have hq := check_cost (max N M.time) D (hd.trans (Nat.le_max_left ..))
    apply Nat.mul_le_mul
    · gcongr
      · exact router_cost .. 
      · apply hq.trans
        unfold parseBudget
        gcongr
    · apply hdec.trans
      gcongr

end Foundations.PKE.HeaderMachines
