import Definitions.Def_Foundations_SealedTagPrivateTerminal
import Definitions.Def_Foundations_OneAssociatedSigningCost
import Definitions.Def_Foundations_NoncePadAdmission

/-! Total terminal extraction on the raw machine output, the private records,
and the public ciphertext list. Replay is checked on the entire wire word. -/
namespace Foundations.SealedTagReplayTerminal
open SigabaNeo Cslib Turing Tape Tape.Prog ElGamalM GlueP GGMHM EtMR HashSignS SealedTagOneSignature
open SealedTagRecordTape (privateWord)
open SealedTagHistorySearch (packed)
def forms (B n t : ℕ) := (List.range (B+1)).flatMap fun i =>
  ((List.range (n+1)).filter (fun m => t ≤ m)).map (OneAssociatedDenial.pat i)
def accepts (B n t : ℕ) (w : W) := (forms B n t).any fun p => RejectionAdmission.acceptsPattern p w
theorem parse (B n t : ℕ) (w : W) (hw : w.length≤B) :
    accepts B n t w=true ↔ ∃ iv u,decodeArgs 2 w=some [iv,u] ∧ t≤u.length ∧ u.length≤n := by
  simp only [accepts,forms,List.any_eq_true,List.mem_flatMap,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨_,⟨i,hi,m,⟨hm,ht⟩,rfl⟩,h⟩
    obtain ⟨iv,u,_,rfl,rfl⟩ := (OneAssociatedDenial.grammar ..).mp h
    exact ⟨iv,u,EtM.decodeArgs_pair ..,ht,by omega⟩
  · rintro ⟨iv,u,h,ht,hn⟩
    have e := (EtM.decodeArgs_some h).2
    have hl : iv.length<B+1 := by rw [←e] at hw;simp [GGM.length_encodeTuple'] at hw;omega
    exact ⟨_,⟨_,hl,_,⟨by omega,ht⟩,rfl⟩,(OneAssociatedDenial.grammar ..).mpr ⟨iv,u,rfl,rfl,e.symm⟩⟩
def route (B j n t : ℕ) : Prog 42 := keepP [3,9] ⨾ rdL 9 8 (B+1) [1,25] ⨾ SealedTagPrivateTerminal.run B j n t
def admitted (B j n t : ℕ) : Prog 42 := .prim (.clear 39) ⨾ NonceHistoryTape.scan (B+1) j ⨾
  .ifBit 41 (.prim (.clear 41)) (route B j n t)
def program (B j n t : ℕ) : Prog 42 := .prim (.copy 39 9) ⨾ OneAssociatedHostGate.scan (forms B n t) ⨾
  .ifBit 41 (admitted B j n t) (.prim (.clear 41))
def space (B j : ℕ) := 8*(B+1)*(j+1)+8
noncomputable def machine (B j n t : ℕ) := parseM [9,3,10] (program B j n t) (space B j) (space B j)
theorem replay_keep (B T : ℕ) (s : Store 42) (i : Fin 42) (ok : i∈([3,9] : List (Fin 42))) :
    (NonceHistoryTape.scan B T).run s i=s i := by
  have a : i≠11 := by simp at ok;rcases ok with rfl|rfl <;> decide
  have b : i≠10 := by simp at ok;rcases ok with rfl|rfl <;> decide
  have c : i≠39 := by simp at ok;rcases ok with rfl|rfl <;> decide
  have d : i≠12 := by simp at ok;rcases ok with rfl|rfl <;> decide
  have e : i≠41 := by simp at ok;rcases ok with rfl|rfl <;> decide
  induction T generalizing s with
  | zero => simp [NonceHistoryTape.scan,run_putW,e]
  | succ T ih =>
    simp only [NonceHistoryTape.scan,run_ifBlank]
    split
    · simp [run_putW,e]
    · simp only [run_seq,run_prim,run_ifBit]
      split <;> simp [run_putW,ih,Prim.apply,a,b,c,d,e,run_of_preserves _ (lf_rdN ..) (rdN_preserves a b c B)]
theorem shape (B j n t : ℕ) : (program B j n t).LoopFree ∧ (program B j n t).CoinFree := by
  have g := OneAssociatedHostGate.shape (forms B n t)
  have r := NonceHistoryTape.flags (B+1) j
  have p := SealedTagPrivateTerminal.shape B j n t
  refine ⟨⟨trivial,g.1,⟨trivial,r.1,trivial,lf_keepP _,lf_rdL ..,p.1⟩,trivial⟩,?_⟩
  simpa [program,admitted,route,CoinFree,coinFreeB] using And.intro g.2 (And.intro r.2 (And.intro (cf_keepP [3,9]) (And.intro (cf_rdL (9:Fin 42) 8 (B+1) [1,25]) p.2)))
theorem valid (B j n t : ℕ) (w : W) (rs : History) (s : Store 42)
    (q : s 9=w) (h : s 3=packed rs) (pub : s 10=encodeTuple (rs.map wire)) (hw : w.length≤B)
    (sz : rs.length≤j) (fit : ∀ r∈rs,(privateWord r).length≤B) (wireFit : ∀ r∈rs,(wire r).length≤B)
    (hp : ∀ r∈rs,∀ v∈r.kept,v.2.length≤n) :
    (program B j n t).run s 41=candidate n t w rs := by
  let a := (Prim.copy (39:Fin 42) 9).apply s
  let b := (OneAssociatedHostGate.scan (forms B n t)).run a
  have f := OneAssociatedHostGate.law (forms B n t) a
  have g : b 41=EtMM.flagW (accepts B n t w) := by simpa [b,a,Prim.apply,q,accepts] using f.1
  change (.ifBit 41 (admitted B j n t) (.prim (.clear 41)) : Prog 42).run b 41=_
  rw [run_ifBit,g]
  by_cases yes : accepts B n t w=true
  · obtain ⟨iv,u,dec,ht,hn⟩ := (parse B n t w hw).mp yes
    simp only [yes,EtMM.flagW,ite_true,hd,if_true]
    let c := (Prim.clear (39:Fin 42)).apply b
    let d := (NonceHistoryTape.scan (B+1) j).run c
    have val (i : Fin 42) (hi : i≠30) (ho : i≠41) (hj : i≠39) : c i=s i := by
      change (Prim.clear (39:Fin 42)).apply b i=_
      simp only [Prim.apply,Function.update_of_ne hj]
      exact (f.2 i hi ho).trans (by simp [a,Prim.apply,hj])
    have flag := NonceHistoryTape.scan_run (B+1) j w (rs.map wire) c ((val 9 (by decide) (by decide) (by decide)).trans q)
      ((val 10 (by decide) (by decide) (by decide)).trans pub) (by simp [c,Prim.apply]) (by simpa using sz)
      (by intro x hx;obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx;exact Nat.lt_succ_of_le (wireFit r hr))
    change (.ifBit 41 (.prim (.clear 41)) (route B j n t) : Prog 42).run d 41=_
    rw [run_ifBit,show d 41=_ from flag]
    by_cases replay : w∈rs.map wire
    · simp [candidate,dec,replay,hd,run_prim,Prim.apply]
    · simp only [replay,decide_false,hd,List.headD_cons,Bool.false_eq_true,if_false]
      let a' := (keepP [3,9]).run d
      have kept (i : Fin 42) (hi : i∈([3,9] : List (Fin 42))) : a' i=s i := by
        simp only [a',run_keepP,hi,if_true]
        rw [show d i=c i from replay_keep _ _ _ i hi]
        apply val <;> simp at hi <;> rcases hi with rfl|rfl <;> decide
      have wq : encodeTuple [iv,u]=w := (EtM.decodeArgs_some dec).2
      have lim : iv.length≤B ∧ u.length≤B := by rw [←wq] at hw;simp [GGM.length_encodeTuple'] at hw;omega
      rw [route,run_seq,run_seq,run_rdL (by decide) (B+1) [1,25] [iv,u] [] a' rfl (by decide) (by decide)
        (by simp;omega) (by simpa [wq] using (kept 9 (by decide)).trans q) (by simp [a',run_keepP])]
      simp only [candidate,dec,replay,not_lt.mpr ht,not_lt.mpr hn,or_self,if_false]
      rw [SealedTagPrivateTerminal.valid B j n t iv u rs _ (by simp [updApp,a',run_keepP])
        (by simpa [updApp] using (kept 3 (by decide)).trans h) (by simp [updApp,a',run_keepP])
        (by simp [updApp,a',run_keepP]) sz fit lim.2 hn hp]
      unfold SealedTagPrivateTerminal.chosen SealedTagStoredPad.output
      cases rs.reverse.find? (fun r => r.iv==iv) with
      | none => rfl
      | some r => simp only [Option.bind_some];cases r.kept <;> rfl
  · simp [yes,EtMM.flagW,hd,run_prim,Prim.apply]
    unfold candidate
    split
    next iv u dec =>
      by_cases bad : w∈rs.map wire ∨ u.length<t ∨ n<u.length
      · rw [if_pos bad]
      · exact False.elim (yes ((parse B n t w hw).mpr ⟨iv,u,dec,by omega,by omega⟩))
    next => rfl
theorem public_room (B : ℕ) (rs : History) (fit : ∀ r∈rs,(wire r).length≤B) :
    (encodeTuple (rs.map wire)).length≤rs.length*(2*B+1) := by
  induction rs with
  | nil => simp [encodeTuple_nil]
  | cons r rs ih =>
    have h := ih (fun x hx => fit x (by simp [hx]))
    have f := fit r (by simp)
    simp only [List.map_cons,encodeTuple_cons,List.length_append,length_frame,List.length_cons,Nat.succ_mul rs.length]
    omega
theorem compiled (B j n t : ℕ) (w : W) (rs : History) (hw : w.length≤B)
    (sz : rs.length≤j) (fit : ∀ r∈rs,(privateWord r).length≤B) (wireFit : ∀ r∈rs,(wire r).length≤B)
    (hp : ∀ r∈rs,∀ v∈r.kept,v.2.length≤n) :
    (machine B j n t).run (encodeTuple [w,packed rs,encodeTuple (rs.map wire)])=PMF.pure (candidate n t w rs) := by
  have a := SealedTagHistorySearch.room B j rs sz fit
  have b := (public_room B rs wireFit).trans (Nat.mul_le_mul_right (2*B+1) sz)
  have b' := b
  rw [GGM.length_encodeTuple'] at b'
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (shape ..).1 (shape ..).2 _ _ _ rfl
    (by intro x hx;simp at hx;rcases hx with rfl|rfl|rfl <;> unfold space <;> nlinarith)
    (by simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil];unfold space;nlinarith)]
  apply congrArg PMF.pure
  exact valid B j n t w rs _ (by simp [ld,updApp]) (by simp [ld,updApp]) (by simp [ld,updApp]) hw sz fit wireFit hp
def workload (B j n t : ℕ) := 256*(space B j+n+t+1)+OneAssociatedSigningCost.tests (forms B n t)
theorem cost : ∃ K : ℕ,K=KM ∧ ∀ B j n t,(machine B j n t).cost≤K*(workload B j n t)^2 := by
  refine ⟨_,rfl,fun B j n t => ?_⟩
  have hr (u : ℕ) : (NonceHistoryTape.scan (B+1) u).pcount≤u*(10*B+35)+2 := by
    induction u with
    | zero => simp [NonceHistoryTape.scan,pcount_putW]
    | succ u ih =>
      simp only [NonceHistoryTape.scan,pcount,pcount_putW,pcount_rdN,List.length_cons,List.length_nil,Nat.succ_mul u];omega
  have hx := SealedTagHistorySearch.count B j
  have hg := OneAssociatedSigningCost.scan (forms B n t)
  have hk := pcount_keepP [3,9]
  have hk' := pcount_keepP [1,6]
  have hk'' := pcount_keepP [1,2]
  apply (cost_parseM_le _ (shape ..).1 _ _).trans
  apply Nat.mul_le_mul_left;apply Nat.pow_le_pow_left
  simp only [program,admitted,route,SealedTagPrivateTerminal.run,SealedTagStoredPad.body,SealedTagStoredPad.unmask,
    SealedTagExtraction.program,SealedTagExtraction.prepare,CWA.pcount_revN,pcount,pcount_rdL,pcount_mvL,pcount_frmL,workload,space,List.length_cons,List.length_nil]
  nlinarith [hr j]
end Foundations.SealedTagReplayTerminal
