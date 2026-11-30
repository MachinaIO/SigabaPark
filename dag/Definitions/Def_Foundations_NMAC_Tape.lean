import Definitions.Def_Foundations_Cascade_Prep
import Definitions.Def_Foundations_Impl_HMAC

/-! # Tape programs for the inner and outer keyed cascades

In NMAC the key determines the initial state. In the nest the initial state
is the IV and the corresponding key block is prepended to the message. -/

namespace Foundations.NMAC.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.GlueP Foundations.ElGamalM Foundations.GGMHM Foundations.Cascade.Tape

def keyW (nested : Bool) (iv k : List Bool) := if nested then iv else k
def blocksW (nested : Bool) (k : List Bool) (xs : List (List Bool)) :=
  if nested then k :: xs else xs
def call (nested : Bool) (iv k : List Bool) (xs : List (List Bool)) :=
  encodeTuple [[], keyW nested iv k, encodeTuple (blocksW nested k xs)]

/-- Writes the call to tape 5 from the key on tape 4 and an encoded message on tape 3. -/
def callP (nested : Bool) (iv : List Bool) (L : ℕ) : Prog 42 :=
  NumberKit.emitW 5 (if nested then encodeTuple [[],iv] else encodeTuple [[]]) ⨾
  frmN (if nested then 7 else 5) 4 L ⨾ mvL 7 3 L ⨾ frmN 5 7 L

theorem run_callP (nested : Bool) (iv k : List Bool) (xs : List (List Bool)) (L : ℕ)
    (s : Store 42) (h3 : s 3 = encodeTuple xs) (h4 : s 4 = k) (h5 : s 5 = [])
    (h7 : s 7 = []) (hk : k.length ≤ L)
    (hm : (MultiTapeTM.frame k ++ encodeTuple xs).length ≤ L) :
    let v := run (callP nested iv L) s
    v 5 = call nested iv k xs ∧ v 2 = s 2 ∧ v 41 = s 41 := by
  have hx : (encodeTuple xs).length ≤ L := by simp only [List.length_append] at hm; omega
  have ht := List.take_of_length_le hx
  cases nested <;> simp only [callP, run_seq, Bool.false_eq_true, if_false, if_true, run_mvL,
    keyW, blocksW, call] at *
  all_goals
    rw [NumberKit.run_emitW, run_frmN (a := 4) (by decide) _ _ (by simpa [h4] using hk),
      run_mvL (by decide), run_frmN (a := 7) (by decide) _ _ (by
        simp [Function.update_apply, h3, h4, h5, h7, ht] at hm ⊢ <;> omega)]
    simp [Function.update_apply, h3, h4, h5, h7, ht, encodeTuple_cons,
      encodeTuple_nil, call, keyW, blocksW, List.append_assoc]

def preP (nested : Bool) (iv : List Bool) (width L : ℕ) : Prog 42 :=
  mvL 4 2 width ⨾ callP nested iv L ⨾ frmN 41 5 L ⨾ frmN 41 2 L

def postP (nested : Bool) (iv pad : List Bool) (L : ℕ) : Prog 42 :=
  rdN 6 1 39 (L+1) ⨾ NumberKit.emitW 6 pad ⨾ frmN 3 6 L ⨾
  .prim (.copy 4 2) ⨾ callP nested iv L ⨾ .prim (.copy 41 5)

def regs2 : List (Fin 42) := [1,2]

noncomputable def preM (nested : Bool) (iv : List Bool) (width L : ℕ) : Machine :=
  parseM loadRegs (preP nested iv width L) (L+1) L

noncomputable def postM (nested : Bool) (iv pad : List Bool) (L : ℕ) : Machine :=
  parseM regs2 (postP nested iv pad L) (L+1) L

theorem lf_callP (nested : Bool) (iv : List Bool) (L : ℕ) : (callP nested iv L).LoopFree :=
  ⟨DHM.lf_emitW .., lf_frmN .., lf_mvL .., lf_frmN ..⟩

theorem cf_callP (nested : Bool) (iv : List Bool) (L : ℕ) : (callP nested iv L).CoinFree :=
  EtMR.cf_seq2 (NumberKit.coinFree_emitW ..) (EtMR.cf_seq2 (cf_frmN ..) (EtMR.cf_seq2 (cf_mvL ..) (cf_frmN ..)))

theorem lf_preP (nested : Bool) (iv : List Bool) (width L : ℕ) : (preP nested iv width L).LoopFree :=
  ⟨lf_mvL .., lf_callP .., lf_frmN .., lf_frmN ..⟩

theorem cf_preP (nested : Bool) (iv : List Bool) (width L : ℕ) : (preP nested iv width L).CoinFree :=
  EtMR.cf_seq2 (cf_mvL ..) (EtMR.cf_seq2 (cf_callP ..) (EtMR.cf_seq2 (cf_frmN ..) (cf_frmN ..)))

theorem det_preM (nested : Bool) (iv : List Bool) (width L : ℕ) : (preM nested iv width L).Deterministic :=
  Kit.deterministic_machineC (.prog (parseP loadRegs (preP nested iv width L) (L+1)))
    (EtMR.cf_seq2 (cf_rdL 0 39 (L+1) loadRegs) (cf_preP nested iv width L)) _ _ _

theorem lf_postP (nested : Bool) (iv pad : List Bool) (L : ℕ) : (postP nested iv pad L).LoopFree :=
  ⟨lf_rdN .., DHM.lf_emitW .., lf_frmN .., trivial, lf_callP .., trivial⟩

theorem cf_postP (nested : Bool) (iv pad : List Bool) (L : ℕ) : (postP nested iv pad L).CoinFree :=
  EtMR.cf_seq2 (cf_rdN ..) (EtMR.cf_seq2 (NumberKit.coinFree_emitW ..) (EtMR.cf_seq2 (cf_frmN ..) (EtMR.cf_seq2 (by rfl) (EtMR.cf_seq2 (cf_callP ..) (by rfl)))))

theorem det_postM (nested : Bool) (iv pad : List Bool) (L : ℕ) : (postM nested iv pad L).Deterministic :=
  Kit.deterministic_machineC (.prog (parseP regs2 (postP nested iv pad L) (L+1)))
    (EtMR.cf_seq2 (cf_rdL 0 39 (L+1) regs2) (cf_postP nested iv pad L)) _ _ _

theorem run_preM (b : Bool) (iv tag k : List Bool) (xs : List (List Bool)) (w L : ℕ)
    (hin : (encodeTuple [tag,k,encodeTuple xs]).length ≤ L) (hkey : k.length ≤ L)
    (hm : (MultiTapeTM.frame (k.take w) ++ encodeTuple xs).length ≤ L)
    (hc : (call b iv (k.take w) xs).length ≤ L) :
    (preM b iv w L).run (encodeTuple [tag,k,encodeTuple xs]) =
      PMF.pure (encodeTuple [call b iv (k.take w) xs, k.drop w]) := by
  have hl := hin
  rw [PRFMAC.length_three] at hl
  rw [preM, run_parseM _ (by unfold Reserved loadRegs; decide) _ (lf_preP ..) (cf_preP ..) _ _ _ rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl|rfl|rfl) <;> omega) hin]
  simp only [preP, run_seq]
  rw [run_mvL (by decide)]
  let s := Function.update (Function.update (ld loadRegs [tag,k,encodeTuple xs]) 4 (k.take w)) 2 (k.drop w)
  change PMF.pure (run (frmN 41 2 L) (run (frmN 41 5 L) (run (callP b iv L) s)) 41) = _
  obtain ⟨h5,h2,h41⟩ := run_callP b iv (k.take w) xs L s rfl rfl rfl rfl
    (by simp; omega) hm
  change (run (callP b iv L) s) 2 = k.drop w at h2
  change (run (callP b iv L) s) 41 = [] at h41
  rw [run_frmN (a := 5) (by decide) _ _ (h5 ▸ hc),
    run_frmN (a := 2) (by decide) _ _ (by simp [Function.update_apply,h2]; omega)]
  simp [Function.update_apply,h2,h5,h41,encodeTuple_cons,encodeTuple_nil]

theorem run_postM (b : Bool) (iv pad k t : List Bool) (L : ℕ)
    (hin : (encodeTuple [MultiTapeTM.frame t,k]).length ≤ L)
    (hk : k.length ≤ L) (hp : (t++pad).length ≤ L)
    (hm : (MultiTapeTM.frame k ++ encodeTuple [t++pad]).length ≤ L) :
    (postM b iv pad L).run (encodeTuple [MultiTapeTM.frame t,k]) =
      PMF.pure (call b iv k [t++pad]) := by
  have hl := hin
  rw [PRFMAC.length_two, length_frame] at hl
  rw [postM, run_parseM _ (by unfold Reserved regs2; decide) _ (lf_postP ..) (cf_postP ..) _ _ _ rfl
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro x (rfl|rfl) <;> (try simp only [length_frame]) <;> omega) hin]
  simp only [postP, run_seq, run_prim, Prim.apply]
  rw [run_rdN (by decide) (by decide) (by decide) t [] _ _ (by change MultiTapeTM.frame t = _; simp) rfl (by omega),
    NumberKit.run_emitW, run_frmN (by decide) _ _ (by exact hp)]
  rw [Function.update_self]
  exact congrArg PMF.pure (run_callP b iv k [t++pad] L _ (by change [] ++ MultiTapeTM.frame (t++pad) = _; simp [encodeTuple_single])
    rfl rfl rfl hk hm).1

theorem count_callP (b : Bool) (iv : List Bool) (L : ℕ) : pcount (callP b iv L) ≤
    2*iv.length+12*L+8 := by
  cases b <;> simp [callP,pcount,DHM.pcount_emitW,pcount_frmN,pcount_mvL,encodeTuple_cons,encodeTuple_nil] <;> omega

theorem cost_preM (b : Bool) (iv : List Bool) (w L : ℕ) :
    (preM b iv w L).cost ≤ KM*(50*L+2*iv.length+2*w+60)^2 := by
  apply (cost_parseM_le _ (lf_preP b iv w L) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  have := count_callP b iv L
  simp [loadRegs,preP,pcount,pcount_mvL,pcount_frmN]; omega

theorem cost_postM (b : Bool) (iv pad : List Bool) (L : ℕ) :
    (postM b iv pad L).cost ≤ KM*(50*L+2*iv.length+pad.length+50)^2 := by
  apply (cost_parseM_le _ (lf_postP b iv pad L) _ _).trans
  apply Nat.mul_le_mul_left; apply Nat.pow_le_pow_left
  have := count_callP b iv L
  simp [regs2,postP,pcount,pcount_rdN,DHM.pcount_emitW,pcount_frmN]; omega

end Foundations.NMAC.Tape
