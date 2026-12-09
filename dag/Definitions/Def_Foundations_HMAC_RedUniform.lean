import Definitions.Def_Foundations_HMAC_RedOuter

/-! Uniform cost bounds shared by both HMAC reduction theorems. -/
set_option maxHeartbeats 4000000
namespace Foundations.HMAC.RedUniform
open SigabaNeo Cslib Turing
open Foundations.HashSignU Foundations.Cascade.Tape Foundations.GlueP Foundations.MerkleDamgard.MDL

theorem wrappers (c d : ℕ) : ∃ C e : ℕ, ∀ (s : Setting) (b g Z : ℕ) (pw : List Bool)
    (hb : Impl PRF.sig) (A : Machine 1) (M : Machine),
    1 ≤ Z → pw.length ≤ Z → s.iv.length ≤ Z → s.chainLen ≤ Z → s.blockLen ≤ Z →
    (baseW b s.chainLen s.blockLen).length ≤ Z → (PRG.paramsWord (kdParams s g)).length ≤ Z →
    PRF.cost hb ≤ Z → A.cost ≤ Z → M.cost ≤ c*Z^d →
    (RedOuter.top1 s b hb M).cost+(RedPrefixes.top2 s M).cost+
      (RedPrefixes.kd s g M).cost+(A.fixInput pw).cost ≤ C*Z^e := by
  apply Exists.intro; apply Exists.intro
  intro s b g Z pw hb A M hZ hp hi hc hn hw hg hb' ha hM
  let w := baseW b s.chainLen s.blockLen
  let L := RedOuter.cap s b
  have h1 := QFetchU.machine_cost s.iv s.chainLen (RedOuter.core s b hb M)
  change (RedOuter.top1 s b hb M).cost ≤ _ at h1
  have h2 := RedPrefixes.top2_cost s M
  have h3 := RedPrefixes.kd_cost s g M
  dsimp only at h3
  have h4 := RedInput.nmacRed_cost pw A
  have hh : (RedOuter.compression s hb).cost ≤
      (GGMHM.KM+6*3^42*65*241)*16 + PRF.cost hb := by
    unfold RedOuter.compression
    split
    · exact (cost_wordMP _).trans (Nat.le_add_right ..)
    · exact Nat.le_add_left ..
  have hcore : (RedOuter.core s b hb M).cost ≤
      500000*(RedOuter.start (encodeTuple [w,s.iv]) s.blockLen L).cost*
      (500000*(Carry.onFirstFactor L*(RedOuter.compression s hb).cost)*
        (500000*(RedOuter.joinM L).cost*M.cost)) := by
    apply (Machine.cost_andThenLin_le_mul ..).trans
    apply Nat.mul_le_mul_left
    exact (Machine.cost_andThenLin_le_mul ..).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Carry.cost_onFirst_le ..)) (Machine.cost_andThenLin_le_mul ..))
  have hp' := hp.trans (pv (Z := Z))
  have hi' := hi.trans (pv (Z := Z))
  have hc' := hc.trans (pv (Z := Z))
  have hn' := hn.trans (pv (Z := Z))
  have hw' := hw.trans (pv (Z := Z))
  have hg' := hg.trans (pv (Z := Z))
  have hb'' := hb'.trans (pv (Z := Z))
  have ha' := ha.trans (pv (Z := Z))
  have hstart := RedOuter.start_cost (encodeTuple [w,s.iv]) s.blockLen L
  rw [PRFMAC.length_two] at hstart
  have hjoin := RedOuter.join_cost L
  unfold Carry.onFirstFactor at hcore
  unfold QFetchU.factor at h1 h2
  unfold RedPrefixes.kdLength at h3
  dsimp only [L,w,RedOuter.cap] at hcore hstart hjoin
  repeat' first
    | with_reducible assumption
    | with_reducible apply h1.trans
    | with_reducible apply h2.trans
    | with_reducible apply h3.trans
    | with_reducible apply h4.trans
    | with_reducible apply hcore.trans
    | with_reducible apply hstart.trans
    | with_reducible apply hjoin.trans
    | with_reducible apply hh.trans
    | with_reducible apply pb_pow
    | with_reducible apply pb_mul
    | with_reducible apply pb_add hZ
    | exact pc _

def pw (nest : Bool) (s : Setting) (a : ℕ) :=
  PrefixFreePRF.paramsWord (if nest then nestParams s a else hmacParams s a)

theorem machines : ∃ C e : ℕ, ∀ (nest : Bool) (s : Setting) (a b t n : ℕ)
    (hf : List Bool → List Bool → List Bool) (hb : Impl PRF.sig) (A : Machine 1),
    s.iv.length=s.chainLen → s.chainLen+s.fpad.length=s.blockLen →
    IsBot s b hf hb → PRF.WellFormed (botParams s b) hb →
    ∃ M : Machine, (∀ k : List Bool, k.length=RedStep.wordLen s → M.run k = keyGame s (pw nest s a) hf A k) ∧
      (RedOuter.top1 s b hb M).cost+(RedPrefixes.top2 s M).cost+
        (RedPrefixes.kd s t M).cost+(A.fixInput (pw nest s a)).cost ≤
        C*((b+t+n+a+s.chainLen+s.blockLen+s.maxBlocks+1)*PRF.cost hb*A.cost)^e := by
  obtain ⟨c,d,hr⟩ := RedFamily.family
  obtain ⟨C,e,hc⟩ := wrappers c d
  refine ⟨C*16^e,e,?_⟩
  intro nest s a b t n hf hb A hiv hp hB hF
  let P := b+t+n+a+s.chainLen+s.blockLen+s.maxBlocks+1
  let U := P*PRF.cost hb*A.cost
  let Z := 16*U
  have h1 : 1 ≤ PRF.cost hb := (hb.machine PRF.Alg.eval).one_le_cost
  have h2 := A.one_le_cost
  have hP : 1 ≤ P := by dsimp [P];omega
  have hPU : P ≤ U := (Nat.le_mul_of_pos_right P h1).trans (Nat.le_mul_of_pos_right _ h2)
  have hAU : A.cost ≤ U := Nat.le_mul_of_pos_left _ (Nat.mul_pos hP h1)
  have hBU : PRF.cost hb ≤ U := (Nat.le_mul_of_pos_left _ hP).trans (Nat.le_mul_of_pos_right _ h2)
  have h16 : 16*P ≤ Z := Nat.mul_le_mul_left _ hPU
  dsimp only [P] at h16
  have hUZ : U ≤ Z := Nat.le_mul_of_pos_left _ (by decide)
  have hz : 1 ≤ Z := by omega
  have hw : (baseW b s.chainLen s.blockLen).length ≤ Z := by
    simp [baseW,baseP,NMAC.prfP,PRF.paramsWord,length_encodeTuple,unary];omega
  have hg : (PRG.paramsWord (kdParams s t)).length ≤ Z := by
    simp [PRG.paramsWord,kdParams,length_encodeTuple,unary];omega
  have hpw : (pw nest s a).length ≤ Z := by
    cases nest <;> simp [pw,nestParams,hmacParams,PrefixFreePRF.paramsWord,length_encodeTuple,unary] <;> omega
  obtain ⟨M,hM,hm⟩ := hr s b Z hb hf _ A hz hw (by omega) (by omega) hpw (by omega) hp hB hF
  refine ⟨M,hM,(hc s b t Z _ hb A M hz hpw (by omega) (by omega) (by omega) hw hg
    (by omega) (by omega) hm).trans (le_of_eq ?_)⟩
  change C*(16*U)^e = C*16^e*U^e
  rw [mul_pow,Nat.mul_assoc]

end Foundations.HMAC.RedUniform
