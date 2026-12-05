import Definitions.Def_Foundations_MACChallengeIDOraclePackets

/-! # Two primitive-facing ports with a private MAC signing history -/
namespace Foundations.MACChallengeIDCachedOracle
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM MRoutine
open SigChallengeIDControlPorts (W)
open MACChallengeIDLocalJournalTape (Log)
open VerificationDenyTape (history pair)
open MACChallengeIDOraclePackets

def finish : Prog 24 := .ifBlank 19 (Prog.nop 1) (.prim (.copy 1 20) ⨾ .prim (.clear 20) ⨾ .prim (.clear 19) ⨾ .prim (.clear 21))
def cap (Q L B : ℕ) := 4*(Q+L+B+2)
noncomputable def signing (Q L B : ℕ) := SigChallengeIDOptionalQuery.routine (0:Fin 2) (wire Q L) (recordP Q L B) Q L (cap Q L B)
noncomputable def verifying (Q R T cut B : ℕ) := SigChallengeIDOptionalQuery.routine (1:Fin 2) (checked Q R T cut) finish Q 1 (cap Q 1 B)

theorem flags (Q L B R T cut : ℕ) :
    ((wire Q L).LoopFree ∧ (wire Q L).CoinFree) ∧
    ((recordP Q L B).LoopFree ∧ (recordP Q L B).CoinFree) ∧
    ((checked Q R T cut).LoopFree ∧ (checked Q R T cut).CoinFree) ∧ (finish.LoopFree ∧ finish.CoinFree) := by
  have w (l : ℕ) : (wire Q l).LoopFree ∧ (wire Q l).CoinFree := by
    have f := cf_frmN (21:Fin 24) 3 Q
    have g := NumberKit.coinFree_emitW (21:Fin 24) (unary l)
    exact ⟨by simp [wire,LoopFree,lf_frmN,DHM.lf_emitW],by simp only [CoinFree] at *;simp [wire,coinFreeB, *]⟩
  have lf {a b : ℕ} (f : Fin a → Fin b) (P : Prog a) : ((P.map f).LoopFree ↔ P.LoopFree) := by induction P <;> simp_all [Prog.map,LoopFree]
  have cf {a b : ℕ} (f : Fin a → Fin b) (P : Prog a) : (P.map f).coinFreeB=P.coinFreeB := by induction P <;> simp_all [Prog.map,coinFreeB]
  have r₁ := cf_frmN (3:Fin 24) 4 Q
  have r₂ := cf_frmN (3:Fin 24) 20 L
  have r₃ := cf_frmN (2:Fin 24) 3 (2*Q+2*L+2)
  have r₄ := coinFree_appendP (2:Fin 24) 5 B
  have v := cf_dropL (3:Fin 24) cut
  have d := RejectionTape.coinFree R T
  have w₁ := (w 1).2
  refine ⟨w L,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,rfl⟩⟩
  · simp [recordP,LoopFree,lf_frmN,loopFree_appendP]
  · simp only [CoinFree] at *;simp [recordP,coinFreeB, *]
  · simp [checked,LoopFree,lf_dropL,lf,RejectionTape.loopFree,(w 1).1]
  · simp only [CoinFree] at *;simp [checked,coinFreeB,cf, *]
  · simp [finish,Prog.nop,LoopFree]

theorem sign_run {U : Type} (O : Fin 2 × W → StateT U PMF W) (Q L B : ℕ) (q : W) (s : Log)
    (hq : q.length≤Q) (hs : (history s).length≤B) (hz : ∀ u,∀ r∈(O (0,q) u).support,r.1.length≤L) :
    Relay.FwdRuns O (signing Q L B) (bank q [] (history s)) (fun u =>
      (O (0,q) u).map (fun r => (bank q r.1 (history ((q,r.1)::s)),r.2))) := by
  let x := bank q [] (history s)
  let z := sent q (history s) L
  let V := cap Q L B
  have a := flags Q L B 0 0 0
  have prep : (wire Q L).run x=z := wire_run Q L q (history s) hq
  have initial : Fits x (fun _ => V) := by intro i;simp only [x,bank,Inline.layout];split_ifs <;> simp_all [V,cap] <;> omega
  have fit : Fits z (fun _ => V) := by intro i;fin_cases i <;> simp [z,sent,bank,Inline.layout,unary,V,cap] <;> omega
  have fr (r : W) (hr : r.length≤L) : Fits (Function.update z (SigChallengeIDOptionalQuery.pins tOut) r) (fun _ => V) := by
    intro j;by_cases hj : j=SigChallengeIDOptionalQuery.pins tOut
    · simp [hj,V,cap];omega
    · simpa [Function.update_of_ne hj] using fit j
  have enabled : z 19≠[] → SigChallengeIDOptionalQuery.Enabled z q Q L := fun _ => ⟨rfl,hq,rfl,rfl⟩
  have law := SigChallengeIDOptionalQuery.runs O 0 _ _ Q L V x q a.1 a.2.1 initial (prep ▸ fit) (prep ▸ enabled) (prep ▸ fr)
  dsimp only at law;rw [prep] at law
  simp only [if_neg (show z 19≠[] from by change [true]≠[];simp)] at law
  convert law using 1 <;> try rfl
  funext u;apply Probability.PMF.map_congr_on_support;intro r hr
  rw [List.take_of_length_le (hz u r hr),show SigChallengeIDOptionalQuery.pins tOut=(20:Fin 24) from rfl,
    record_run Q L B q (history s) r.1 hq (hz u r hr) hs]
  rfl

theorem verify_run {U : Type} (O : Fin 2 × W → StateT U PMF W) (Q R T cut B : ℕ) (q : W) (s : Log)
    (hq : q.length≤Q) (hs : (history s).length≤B) (ht : s.length≤T) (hr : ∀ v∈s,(pair v).length<R) :
    Relay.FwdRuns O (verifying Q R T cut B) (bank q [] (history s)) (fun u =>
      match mode cut q s with
      | some ok => PMF.pure (bank q [ok] (history s),u)
      | none => (O (1,q) u).map (fun r => (bank q (r.1.take 1) (history s),r.2))) := by
  let x := bank q [] (history s)
  let z := middle q (history s) (mode cut q s)
  let V := cap Q 1 B
  have a := flags Q 1 B R T cut
  have prep : (checked Q R T cut).run x=z := check_run Q R T cut q s hq ht hr
  have initial : Fits x (fun _ => V) := by intro i;simp only [x,bank,Inline.layout];split_ifs <;> simp_all [V,cap] <;> omega
  have fit : Fits z (fun _ => V) := by
    intro i;dsimp only [z];cases e : mode cut q s <;> fin_cases i <;> simp [middle,sent,bank,Inline.layout,unary,V,cap] <;> omega
  have fr (r : W) (hw : r.length≤1) : Fits (Function.update z (SigChallengeIDOptionalQuery.pins tOut) r) (fun _ => V) := by
    intro j;by_cases hj : j=SigChallengeIDOptionalQuery.pins tOut
    · simp [hj,V,cap];omega
    · simpa [Function.update_of_ne hj] using fit j
  have en : z 19≠[] → SigChallengeIDOptionalQuery.Enabled z q Q 1 := by
    unfold z;cases mode cut q s
    · exact fun _ => ⟨rfl,hq,rfl,rfl⟩
    · exact fun h => False.elim (h rfl)
  have law := SigChallengeIDOptionalQuery.runs O 1 _ _ Q 1 V x q a.2.2.1 a.2.2.2 initial (prep ▸ fit) (prep ▸ en) (prep ▸ fr)
  dsimp only at law;rw [prep] at law
  convert law using 1 <;> try rfl
  funext u;unfold z
  cases mode cut q s with
  | none =>
    rw [if_neg (by change ¬[true]=[];simp)]
    apply congrArg (fun f => (O (1,q) u).map f)
    funext r;congr 1
    rw [finish,run_ifBlank,if_neg (by change ¬[true]=[];simp)]
    funext i;fin_cases i <;> rfl
  | some ok =>
    rw [if_pos (by rfl),finish,run_ifBlank,if_pos (by rfl),run_nop];rfl

end Foundations.MACChallengeIDCachedOracle
