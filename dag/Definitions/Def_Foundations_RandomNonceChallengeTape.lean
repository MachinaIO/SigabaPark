import Definitions.Def_Foundations_RandomNonceChallenge
import Definitions.Def_Foundations_MultiKeyExchangeTape
import Definitions.Def_Foundations_RandomNonceExchange

/-! Random nonce preparation on the actual challenger wire. The selected
message, admission flag and nonce are kept private until the PRF answers. -/
namespace Foundations.RandomNonceChallengeTape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GGMHM GlueP ElGamalM NonceSealTape

noncomputable def readM (N : ℕ) := parseM [9,10] (.prim (.copy 41 10)) (width N) (width N)
theorem read_law (N : ℕ) (q : W) (hq : q.length≤N) :
    (readM N).run (encodeTuple [[],q])=PMF.pure q := by
  rw [readM,run_parseM _ (by unfold Reserved;decide) _ (by trivial) (by rfl) _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> simp [width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  simp [run_prim,Prim.apply,ld,updApp,Function.update_apply]

def drawP (N : ℕ) : Prog 42 :=
  rdN 11 9 39 (width N) ⨾ .prim (.copy 12 38) ⨾ frmL 7 (width N) [10,11,12] ⨾ frmL 41 (width N) [38,7]
theorem flags (N : ℕ) : (drawP N).LoopFree ∧ (drawP N).CoinFree :=
  ⟨⟨lf_rdN ..,trivial,lf_frmL ..,lf_frmL ..⟩,
   Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_frmL ..,cf_frmL ..⟩⟩⟩⟩
noncomputable def drawM (N v : ℕ) := parseCM [9,10] v (drawP N) (width N) (width N)

def fields (o : Option W) (z : W) := (z,encodeTuple [EtMM.flagW o.isSome,o.getD [],z])
def pack (x : W × W) := encodeTuple [x.1,x.2]

theorem draw_law (N v : ℕ) (o : Option W) (hm : (o.getD []).length≤N) (hv : v≤N) :
    (drawM N v).run (MultiKeyQueryTape.packet o) = (uniformWord v).map (fun z => pack (fields o z)) := by
  have hf : (EtMM.flagW o.isSome).length≤1 := by cases o <;> simp [EtMM.flagW]
  rw [drawM,MultiKeyQueryTape.packet,run_parseCM _ (by unfold Reserved;decide) _ _ (flags N).1 (flags N).2 _ _ _ rfl
    (by intro w hw;simp at hw;rcases hw with rfl|rfl <;> simp [GGM.length_encodeTuple',width] <;> omega)
    (by simp [GGM.length_encodeTuple',width];omega)]
  apply Probability.PMF.map_congr_on_support
  intro z hz
  have hl := BitString.length_of_mem_support_uniformList hz
  simp only [drawP,run_seq]
  rw [run_rdN (o:=11) (x:=9) (d:=39) (by decide) (by decide) (by decide) (o.getD []) [] _ _
    (by simp [ld,updApp,Function.update_apply,encodeTuple_cons,encodeTuple_nil])
    (by simp [ld,updApp,Function.update_apply]) (by unfold width;omega),run_prim]
  rw [run_frmL_full 7 (width N) [10,11,12] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [Prim.apply,Function.update_apply,ld,updApp,width] <;> omega)]
  rw [run_frmL_full 41 (width N) [38,7] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [Prim.apply,Function.update_apply,ld,updApp,clrL,GGM.length_encodeTuple',width] <;> omega)]
  simp [Prim.apply,Function.update_apply,ld,updApp,clrL,fields,pack]

def span (E : Cipher.Params) (T v : ℕ) := T+v+EtMR.maxL E.msgLens+1
noncomputable def pre (E : Cipher.Params) (T v : ℕ) (b : Bool) :=
  let N := span E T v
  (readM N).andThenLin ((MultiKeyQueryTape.machine E b T).andThenLin (drawM N v))

theorem law (E : Cipher.Params) (T v : ℕ) (b : Bool) (q : W) (hq : q.length≤T) :
    (pre E T v b).run (encodeTuple [[],q]) =
      ((uniformWord v).map (fields (CPACipher.lorPair E b q))).map pack := by
  let o := CPACipher.lorPair E b q
  have hm : (o.getD []).length≤EtMR.maxL E.msgLens := by
    cases h : CPACipher.lorPair E b q with
    | none => simp [o,h]
    | some m =>
      obtain ⟨x,y,_,hx,hy,hmsg⟩ := CTRR.lorPair_some E h
      simp only [o,h,Option.getD_some,hmsg]
      split
      · exact EtMR.le_maxL _ hy
      · exact EtMR.le_maxL _ hx
  rw [pre,Machine.run_andThenLin,read_law _ _ (by unfold span;omega),PMF.pure_bind,Machine.run_andThenLin,
    MultiKeyQueryTape.law _ _ _ _ hq,PMF.pure_bind,PMF.map_comp]
  exact draw_law _ _ o (by unfold span;omega) (by unfold span;omega)

def budget (E : Cipher.Params) (T v : ℕ) :=
  let N := span E T v
  500000*glueBudget N*(500000*MultiKeyQueryTape.bound E T*(KM*(256*(width N+1)+5*v)^2))

theorem cost (E : Cipher.Params) (T v : ℕ) (b : Bool) : (pre E T v b).cost≤budget E T v := by
  let N := span E T v
  apply MultiKeyExchangeTape.chain
  · apply (cost_parseM_le [9,10] (Q:=.prim (.copy 41 10)) (by trivial) _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [pcount];omega
  · apply MultiKeyExchangeTape.chain _ _ (MultiKeyQueryTape.cost ..)
    apply (cost_parseCM_le [9,10] _ (flags N).1 _ _).trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    simp [drawP,pcount,pcount_rdN,pcount_frmL,N];omega

end Foundations.RandomNonceChallengeTape
