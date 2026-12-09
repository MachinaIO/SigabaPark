import Definitions.Def_Foundations_CW_TapeRed

/-! # A length polynomial for the whole Carter–Wegman adversary

Bounds on explicitly compiled signing and key-fetch programs, the router, and both
forwarding layers. Input sizes include the lengths of the encoded parameter words
and the sum of the unary message-length tests.
-/
namespace Foundations.CWR.Tape
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing Foundations.MRoutine
open Foundations.ElGamalM Foundations.ElGamalM.ElG Foundations.EtMM Foundations.EtMR
open Foundations.Relay
set_option maxHeartbeats 2000000

/-- Size, scratch-word length and worst-case time on words of at most B bits. -/
def Fits (p : Prog 42) (B v : ℕ) : Prop :=
  p.size ≤ v ∧ ∀ l ≤ B, p.lenBound l ≤ v ∧ p.timeBound l ≤ v

def stage (B c : ℕ) := 60 * (B + c + 1) * (2 * (B + c) + 5)
def coinStage (B : ℕ) := 1000 * (B + 1)^2

theorem fit_lf {p : Prog 42} (hp : p.LoopFree) {c : ℕ} (hc : p.pcount ≤ c) (B : ℕ) :
    Fits p B (stage B c) := by
  have h := size_le_pcount p hp
  constructor
  · unfold stage; nlinarith
  · intro l hl
    have h1 := lenBound_le_pcount p hp l
    have h2 := timeBound_le_pcount p hp l
    have h3 : p.pcount * (2*(l+p.pcount)+5) ≤ c * (2*(B+c)+5) := by gcongr
    unfold stage; constructor <;> nlinarith

theorem fit_coins (B : ℕ) : Fits (coinsAt 3 4 5 6) B (coinStage B) := by
  have h : (coinsAt (3 : Fin 42) 4 5 6).size ≤ 1000 := by decide
  constructor
  · exact h.trans (Nat.le_mul_of_pos_right _ (by positivity))
  · intro l hl
    have h1 := lenBound_coinsAt_le (3 : Fin 42) 4 5 6 l
    have h2 := timeBound_coinsAt_le (3 : Fin 42) 4 5 6 l
    have h3 : (l+1)^2 ≤ (B+1)^2 := by gcongr
    unfold coinStage; constructor <;> nlinarith

theorem fit_seq {p q : Prog 42} {B a b : ℕ} (hp : Fits p B a) (hq : Fits q a b) :
    Fits (p ⨾ q) B (a+b) := by
  constructor
  · exact Nat.add_le_add hp.1 hq.1
  · intro l hl
    obtain ⟨h1,h2⟩ := hp.2 l hl
    obtain ⟨h3,h4⟩ := hq.2 _ h1
    exact ⟨h3.trans (by omega),Nat.add_le_add h2 h4⟩

theorem fit_blank {p q : Prog 42} (i : Fin 42) {B a b : ℕ} (hp : Fits p B a) (hq : Fits q B b) :
    Fits (.ifBlank i p q) B (a+b+1) := by
  constructor
  · exact Nat.add_le_add_right (Nat.add_le_add hp.1 hq.1) 1
  · intro l hl
    obtain ⟨h1,h2⟩ := hp.2 l hl
    obtain ⟨h3,h4⟩ := hq.2 l hl
    simp only [lenBound,timeBound]; constructor <;> omega

theorem fits_time {p : Prog 42} {B v : ℕ} {ℓ : Fin 42 → ℕ} (h : Fits p B v) (hb : ∀ i, ℓ i ≤ B) :
    timeBoundT p ℓ ≤ v :=
  (timeBoundT_le_timeBound _ _).trans (h.2 _ (Finset.sup_le fun i _ => hb i)).2

/-- Polynomial bound for the three successive signing stages. -/
def signBound (B c : ℕ) :=
  let a := stage B c
  let b := coinStage a
  a + (b + stage b c)

theorem signFits (N n lim : ℕ) (ls : List ℕ) (B c : ℕ)
    (h1 : (ls.map (· + 11)).sum + n + 12 ≤ c) (h2 : 10*N + lim + 65 ≤ c) :
    Fits (sA N n lim ls) B (signBound B c) := by
  apply fit_seq (fit_lf (p := sA1 n ls) ⟨trivial, lf_msgChk _, ⟨trivial, lf_nop' _⟩, DHM.lf_emitW _ _⟩ _ B)
  · apply fit_seq (fit_coins _)
    apply fit_lf (p := sA2 N lim) ⟨trivial,trivial,lf_moveN _ _ _,lf_frmN _ _ _,DHM.lf_emitW _ _,lf_keepP _⟩
    have := pcount_keepP [1,2,3,29,36,39]
    simp only [sA2,pcount,pcount_moveN,pcount_frmN,DHM.pcount_emitW,List.length_replicate]; omega
  · simp only [sA1,pcount,pcount_msgChk,pcount_nop42,DHM.pcount_emitW,List.length_replicate]; omega

def fetchBound (B c : ℕ) :=
  let a := stage B c
  let b := stage a c
  let d := coinStage b
  let e := a + (b + (d + stage d c)) + stage B c + 1
  e + stage e c

theorem fetchFits (n B c : ℕ) (hc : 2*n+5 ≤ c) :
    Fits (fetchP n []) B (fetchBound B c) := by
  unfold fetchP fetchBound
  apply fit_seq (fit_blank 2 (fit_seq (fit_lf (DHM.lf_emitW _ _) _ B)
    (fit_seq (fit_lf (DHM.lf_emitW _ _) _ _) (fit_seq (fit_coins _)
    (fit_lf (p := fetchRest n) ⟨lf_moveN _ _ _, trivial,trivial⟩ _ _))))
    (fit_lf (lf_nop' _) _ B)) (fit_lf (DHM.lf_emitW _ _) _ _)
  all_goals simp only [fetchRest,pcount,pcount_moveN,pcount_nop42,DHM.pcount_emitW,
    List.length_cons,List.length_nil,List.length_replicate]; omega

variable (pM : MAC.Params) (pF : PRF.Params) (k : ℕ) (eps : ℚ)

/-- All lengths used by the reduction, including the encoded hash parameters. -/
noncomputable def inputSize :=
  (MAC.paramsWord pM).length + (pwH pM pF k eps).length + ((lsM pM).map (· + 11)).sum +
    LcM pM + pF.inLen + pF.outLen + k + 1

/-- Common bound on program counts and on the initial scratch lengths. -/
def budget (s : ℕ) := 400 * (s+1)

/-- Polynomial bounds for the number of signing states and the signing clock. -/
def signWork (s : ℕ) :=
  let b := budget s
  10*b + signBound b b + 2*stage b b + 50

theorem signWork_le :
    let s := inputSize pM pF k eps
    Fintype.card (HfS pM pF 0).State ≤ signWork s ∧ tsgMain pM pF ≤ signWork s := by
  let s := inputSize pM pF k eps
  let b := budget s
  have hs : Ns pM pF ≤ s + 3 := by unfold Ns s inputSize; omega
  have h1 : ((lsM pM).map (· + 11)).sum + pF.inLen + 12 ≤ b := by unfold b budget s inputSize; omega
  have h2 : 10*Ns pM pF + pF.outLen + 65 ≤ b := by unfold b budget s inputSize Ns; omega
  have hf := signFits (Ns pM pF) pF.inLen pF.outLen (lsM pM) b b h1 h2
  have hc := fit_lf (lf_sC (Ns pM pF)) (c := b) (by
    have := pcount_keepP [1,2]
    simp only [sC,pcount,pcount_moveN]
    unfold b budget s inputSize Ns; omega) b
  have hz := fit_lf (lf_keepP [1,2]) ((pcount_keepP [1,2]).trans (show 43 ≤ b by unfold b budget; omega)) b
  have hl : ∀ i, ℓs pM pF i ≤ b := by intro i; unfold ℓs b budget; omega
  have hsz : Fintype.card (HfS pM pF 0).State ≤ 2*LcM pM + 40 +
      (sA (Ns pM pF) pF.inLen pF.outLen (lsM pM)).size + (sC (Ns pM pF)).size +
      (keepP [1,2]).size := by
    unfold HfS
    rw [states_fwdF]
    simp only [Nat.card_sum, natCard_option', natCard_prog, natCard_QTS]
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_prod, Fintype.card_option,
      Fintype.card_sum]
    have : Fintype.card MultiTapeTM.MarkWorkState = 2 := rfl
    have : Fintype.card MultiTapeTM.RewindWorkState = 2 := rfl
    have : Fintype.card MultiTapeTM.RewindState = 2 := rfl
    omega
  have hLc : LcM pM ≤ b := by unfold b budget s inputSize; omega
  have hn : Ns pM pF ≤ b := by unfold b budget; omega
  have ho : pF.outLen ≤ b := by unfold b budget s inputSize; omega
  have hsf := hf.1
  have hsc := hc.1
  have hsz' := hz.1
  have ha := fits_time hf hl
  have hb := fits_time hc hl
  have hd := fits_time hz hl
  change _ ≤ 10*b + signBound b b + 2*stage b b + 50 ∧ _ ≤ _
  constructor
  · omega
  · unfold tsgMain thY takeTime queryTime signWork; change _ ≤ 10*b + signBound b b + 2*stage b b + 50; omega

/-- The tape count of the fixed, unused block in the original signing routine is a constant. -/
noncomputable def fixedTapes := 42 + mTapes layoutMachine

noncomputable def signFactor (s : ℕ) :=
  let z := 11 + signWork s
  let t := 4 + fixedTapes
  (18 * (360 * 3^t * (z+4) * (4*t+14+z) + (signWork s + 2*(s+1) + 26)) + 1)*6

theorem signArithmetic (t c u q v l s : ℕ) (hc : c ≤ u) (hq : q ≤ u) (hl : l ≤ s+1)
    (ht : v = 4*t+14) :
    (18 * (360*3^t*((1+(9+(c+1)))+4)*(v+Nat.size (1+(9+(c+1)))) + (q+2*l+4*1+22)) + 1)*6 ≤
    (18 * (360*3^t*(11+u+4)*(4*t+14+(11+u)) + (u+2*(s+1)+26)) + 1)*6 := by
  have hs := SigabaNeo.size_le_self' (1+(9+(c+1)))
  have h1 : 1+(9+(c+1))+4 ≤ 11+u+4 := by omega
  have h2 : v+Nat.size (1+(9+(c+1))) ≤ 4*t+14+(11+u) := by omega
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul_left (360*3^t) h1) h2
  have h4 : q+2*l+4*1+22 ≤ u+2*(s+1)+26 := by omega
  omega

theorem signFactor_le :
    InlineFwd.fwdFactor0 (HfS pM pF) (tsgMain pM pF) (LS pF) 0 * InlineFwd.wsFactor 0 ≤
      signFactor (inputSize pM pF k eps) := by
  let s := inputSize pM pF k eps
  obtain ⟨hc,ht⟩ := signWork_le pM pF k eps
  have hls : LS pF ≤ s+1 := by unfold LS s inputSize; omega
  have hst : (InlineFwd.H₀ (HfS pM pF) 0).states = Fintype.card (HfS pM pF 0).State + 1 :=
    Fintype.card_option
  unfold InlineFwd.fwdFactor0 linFactor linDescFactor signFactor
  simp only [Fin.sum_univ_one, hst, show InlineFwd.chanFactor 1 = 18 by rfl,
    show InlineFwd.wsFactor 0 = 6 by rfl]
  exact signArithmetic (4+fixedTapes) _ _ _ _ _ s hc ht hls rfl
/-- Polynomial for the hash evaluation and key-fetch layer. -/
def outerFactor (s : ℕ) :=
  let b := budget s
  let f := fetchBound b b
  let z := 500*b + f + 100
  let q := 100*(b+1)^2 + f + 100
  (18 * (360 * 3^51 * (z+4) * (z+226) + q) + 1)*6

noncomputable def polyFactor (s : ℕ) :=
  outerFactor s * (111 * (2^40 * (3*s+1)^6) * signFactor s)

/-- The complete factor is bounded by a single polynomial fixed before the lengths. -/
theorem KB_le : KB pM pF k eps ≤ polyFactor (inputSize pM pF k eps) := by
  let s := inputSize pM pF k eps
  let b := budget s
  have hq : LqE pM pF ≤ s := by unfold LqE s inputSize LcM; omega
  have hn : PnE pM pF k eps ≤ s+4 := by unfold PnE; unfold s inputSize LqE LcM; omega
  have ho : pF.outLen ≤ s := by unfold s inputSize; omega
  have hi : pF.inLen ≤ s := by unfold s inputSize; omega
  have hw : (pwH pM pF k eps).length ≤ s := by unfold s inputSize; omega
  have hk : k ≤ s := by unfold s inputSize; omega
  have hb : s+4 ≤ b := by unfold b budget; omega
  have hA : iA pM pF k eps ≤ b := by unfold iA b budget; omega
  have hB : iB pM pF k eps ≤ b := by unfold iB b budget; omega
  have hC : iC pF ≤ b := by unfold iC b budget; omega
  have hF : iF pM pF k eps ≤ b := by unfold iF b budget; omega
  have hf := fetchFits k b b (by unfold b budget; omega)
  have hfs := hf.1
  have hft : tF k [] ≤ fetchBound b b := fits_time hf (by intro i; change 0+k+2 ≤ b; omega)
  have hnop : (Prog.nop (2 : Fin 42)).size ≤ 60 := by decide
  have hz : PZE pM pF k eps ≤ 500*b + fetchBound b b + 100 := by unfold PZE; omega
  have hquad (u : ℕ) (hu : u ≤ b) :
      u*(2*iF pM pF k eps + 2*u+5) ≤ b*(2*b+2*b+5) := by gcongr
  have hQA := hquad _ hA
  have hQB := hquad _ hB
  have hQC := hquad _ hC
  have hQ : PQE pM pF k eps ≤ 100*(b+1)^2 + fetchBound b b + 100 := by
    unfold PQE
    nlinarith
  have hrelay := factor_le pM pF (w0M pM).length
  have hxs : (w0M pM).length + 0 + (pF.inLen+N pM) + L pF + 1 ≤ 3*s+1 := by
    unfold w0M N L s inputSize LcM; omega
  have hs := signFactor_le pM pF k eps
  unfold KB KL polyFactor outerFactor
  change _ ≤ (18*(360*3^51*((500*b+fetchBound b b+100)+4)*((500*b+fetchBound b b+100)+226) +
    (100*(b+1)^2 + fetchBound b b + 100))+1)*6 * (111*(2^40*(3*s+1)^6)*signFactor s)
  gcongr <;> first | exact hz | exact hQ | exact hs | exact hrelay.trans (by gcongr)

/-- A polynomial upper bound whose coefficient and degree precede its argument. -/
structure GrowthAt (f : ℕ → ℕ) (d : ℕ) : Prop where
  bound : ∀ s, f s ≤ f 1 * (s+1)^d

theorem gConst (c : ℕ) : GrowthAt (fun _ => c) 0 := ⟨by intro s; simp⟩
theorem gId : GrowthAt (fun s => s) 1 := ⟨by intro s; simp⟩

theorem gAdd {f g : ℕ → ℕ} {d e : ℕ} (hf : GrowthAt f d) (hg : GrowthAt g e) :
    GrowthAt (fun s => f s + g s) (max d e) := by
  constructor
  intro s
  simp only [Nat.add_mul]
  apply Nat.add_le_add ((hf.bound s).trans _) ((hg.bound s).trans _)
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

theorem gMul {f g : ℕ → ℕ} {d e : ℕ} (hf : GrowthAt f d) (hg : GrowthAt g e) :
    GrowthAt (fun s => f s * g s) (d+e) := by
  constructor
  intro s
  apply (Nat.mul_le_mul (hf.bound s) (hg.bound s)).trans_eq
  rw [pow_add]; ring

theorem gPow {f : ℕ → ℕ} {d : ℕ} (hf : GrowthAt f d) (n : ℕ) :
    GrowthAt (fun s => f s ^ n) (d*n) := by
  constructor
  intro s
  exact (Nat.pow_le_pow_left (hf.bound s) n).trans_eq (by rw [mul_pow,pow_mul])

theorem gStage {f g : ℕ → ℕ} {d e : ℕ} (hf : GrowthAt f d) (hg : GrowthAt g e) :
    GrowthAt (fun s => stage (f s) (g s)) (max d e + max d e) := by
  have h := gAdd hf hg
  have h1 := gMul (gConst 60) (gAdd h (gConst 1))
  have h2 := gAdd (gMul (gConst 2) h) (gConst 5)
  simpa only [stage,Nat.zero_add,Nat.max_zero] using gMul h1 h2

theorem gCoin {f : ℕ → ℕ} {d : ℕ} (hf : GrowthAt f d) : GrowthAt (fun s => coinStage (f s)) (d*2) := by
  unfold coinStage
  simpa only [Nat.max_zero, Nat.zero_add] using gMul (gConst 1000) (gPow (gAdd hf (gConst 1)) 2)

theorem gBudget : GrowthAt budget 1 := gMul (gConst _) (gAdd gId (gConst 1))

theorem gSign : GrowthAt signWork 8 := by
  have ha : GrowthAt _ 2 := gStage gBudget gBudget
  have hb : GrowthAt _ 4 := gCoin ha
  have hd : GrowthAt _ 8 := gAdd ha (gAdd hb (gStage hb gBudget))
  exact gAdd (gAdd (gAdd (gMul (gConst 10) gBudget) hd)
    (gMul (gConst 2) ha)) (gConst 50)

theorem gFetch : GrowthAt (fun s => fetchBound (budget s) (budget s)) 32 := by
  have ha : GrowthAt _ 2 := gStage gBudget gBudget
  have hb : GrowthAt _ 4 := gStage ha gBudget
  have hd : GrowthAt _ 8 := gCoin hb
  have he : GrowthAt _ 16 := gAdd (gAdd (gAdd ha (gAdd hb (gAdd hd (gStage hd gBudget)))) ha) (gConst 1)
  exact gAdd he (gStage he gBudget)

theorem gOuter : GrowthAt outerFactor 64 := by
  have hz : GrowthAt _ 32 := gAdd (gAdd (gMul (gConst 500) gBudget) gFetch) (gConst 100)
  have hq : GrowthAt _ 32 := gAdd (gAdd (gMul (gConst 100) (gPow (gAdd gBudget (gConst 1)) 2)) gFetch) (gConst 100)
  have hm : GrowthAt _ 64 := gMul (gMul (gConst (360*3^51)) (gAdd hz (gConst 4))) (gAdd hz (gConst 226))
  exact gMul (gAdd (gMul (gConst 18) (gAdd hm hq)) (gConst 1)) (gConst 6)

theorem gSignFactor : GrowthAt signFactor 16 := by
  let t := 4+fixedTapes
  have hz : GrowthAt _ 8 := gAdd (gConst 11) gSign
  have hq : GrowthAt _ 8 := gAdd (gAdd gSign (gMul (gConst 2) (gAdd gId (gConst 1)))) (gConst 26)
  have hm : GrowthAt _ 16 := gMul (gMul (gConst (360*3^t)) (gAdd hz (gConst 4))) (gAdd (gConst (4*t+14)) hz)
  exact gMul (gAdd (gMul (gConst 18) (gAdd hm hq)) (gConst 1)) (gConst 6)

theorem growth : GrowthAt polyFactor 86 :=
  gMul gOuter (gMul (gMul (gConst 111) (gMul (gConst (2^40))
    (gPow (gAdd (gMul (gConst 3) gId) (gConst 1)) 6))) gSignFactor)

end Foundations.CWR.Tape
