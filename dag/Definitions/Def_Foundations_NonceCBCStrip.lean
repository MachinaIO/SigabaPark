import Definitions.Def_Foundations_EncodedPRFBudget

namespace Foundations.NonceCBCStrip
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
open RejectionForward (ports work)
open EncodedPRFForward (W initial prepare cap)
def copy : Prog 6 := .prim (.copy 5 0)

def post (n : ℕ) : Prog 6 :=
  .prim (.copy 1 3) ⨾ NumberKit.dropN 1 n ⨾ .prim (.clear 3) ⨾ .prim (.clear 4)

theorem flags (n : ℕ) : (post n).LoopFree ∧ (post n).CoinFree :=
  ⟨⟨trivial,DHM.lf_dropN ..,trivial,trivial⟩,
   Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨NumberKit.coinFree_dropN ..,rfl⟩⟩⟩

noncomputable def clock (n T L : ℕ) :=
  (prepare copy T L).timeBoundT (fun _ => cap T T L) + queryTime T L +
  (post n).timeBoundT (fun _ => cap T T L)

noncomputable def handler (n T L : ℕ) : Relay.FwdRoutine 6 1 :=
  seqQ (.prog (prepare copy T L)) 0 ports (.prog (post n)) (clock n T L)

theorem law {σ : Type} (O : Fin 1 × W → StateT σ PMF W) (n T L : ℕ)
    (q : W) (hq : q.length ≤ T)
    (ho : ∀ u, ∀ r ∈ (O (0,q) u).support, r.1.length ≤ L) :
    Relay.FwdRuns O (handler n T L) (initial q)
      (fun u => (O (0,q) u).map fun r => (Inline.layout q (r.1.drop n) [],r.2)) := by
  let z := RejectionForward.staged q [] q L
  obtain ⟨lf,cf⟩ := EncodedPRFForward.shape copy T L trivial rfl
  have hp : (XProg.prog (prepare copy T L)).law (initial q) = PMF.pure z := by
    simp only [XProg.law,XProg.denote,denote_eq_run_of_coinFree _ cf,ProbComp.eval_pure]
    rw [EncodedPRFForward.prepare,run_seq,run_seq]
    rw [run_frmN (by decide) _ _ (by simpa [copy,run_prim,Prim.apply,Inline.layout] using hq),NumberKit.run_emitW]
    congr 1
    funext i
    fin_cases i <;> simp [copy,run_prim,Prim.apply,z,RejectionForward.staged,Inline.layout]
  have hm (v : Store 6) (hv : v ∈ ((XProg.prog (prepare copy T L)).law (initial q)).support) :
      v = z := by simpa [hp] using hv
  have h := fwdRuns_seq_query O (.prog (prepare copy T L)) (wf_of_lf _ lf)
    (fun _ => cap T T L) 0 ports L T (fun _ => q) (.prog (post n))
    (wf_of_lf _ (flags n).1) (fun _ => cap T T L) (initial q)
    (by intro i; fin_cases i <;> simp [Inline.layout,cap] <;> omega)
    (by intro v hv; rw [hm v hv]; exact ⟨rfl,hq,rfl,rfl⟩)
    (by intro v hv w hw i; rw [hm v hv]; fin_cases i <;>
        simp [z,RejectionForward.staged,ports,tOut,Inline.layout,cap,MultiTapeTM.length_frame] <;> omega)
  convert h using 1 <;> try rfl
  funext u
  rw [hp,PMF.pure_bind,← PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro r hr
  have cf' := (flags n).2
  simp only [Function.comp_apply,XProg.law,XProg.denote,denote_eq_run_of_coinFree _ cf',
    ProbComp.eval_pure,PMF.pure_map,List.take_of_length_le (ho u r hr)]
  congr 2
  funext i
  fin_cases i <;> simp [post,NumberKit.run_dropN,run_seq,run_prim,Prim.apply,z,RejectionForward.staged,Inline.layout,ports,tOut]

noncomputable def machine (n L : ℕ) (A : Machine 1) :=
  InlineFwd.fwdMachine (fun _ : Fin 1 => handler n A.time L) A [] (clock n A.time L) L

noncomputable def oracle {σ : Type} (n : ℕ) (O : Fin 1 × W → StateT σ PMF W)
    (q : Fin 1 × W) (u : σ) := (O q u).map fun z => (z.1.drop n,z.2)

theorem run {σ : Type} (n L : ℕ) (A : Machine 1) (O : Fin 1 × W → StateT σ PMF W)
    (ho : ∀ q u, ∀ r ∈ (O q u).support,r.1.length≤L) (x : W) (u : σ) :
    (machine n L A).runWith O x u=A.runWith (oracle n O) x u := by
  let joined := fun (q : Fin 1 × W) (s : Unit × σ) =>
    (O q s.2).map fun z => (z.1.drop n,(),z.2)
  have eq : (machine n L A).runWith O x u =
      (A.runWith joined x ((),u)).map (fun z => (z.1,z.2.2)) := by
    apply InlineFwd.runWith_fwdMachine _ _ _ _ _ O (fun _ => []) (fun _ => True)
      joined (fun _ => le_rfl) _ _ () trivial rfl
    · intro o q _ hq _
      obtain rfl : o=0 := Subsingleton.elim ..
      simpa [joined,PMF.map_comp,Function.comp_def] using law O n A.time L q hq (ho _)
    · intro o q s t _ _ r hr
      obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
      exact ⟨trivial,by have h := ho _ _ _ hz; simp;omega⟩
  rw [eq]
  exact ProbOracleComp.runWith_map_state joined (oracle n O) Prod.snd
    (fun q s => by simp [joined,oracle,PMF.map_comp,Function.comp_def]) _ ((),u)

def count (n T L : ℕ) := n + 5*T + L + 12

def timeCap (n T L : ℕ) :=
  2 * work (count n T L) (cap T T L) + queryTime T L

def factor (n T L : ℕ) :=
  let Z := 120*count n T L+24
  (24*(360*3^7*(Z+4)*(42+Z)+(timeCap n T L+2*L+30))+1)*6

theorem cost_le (n L : ℕ) (A : Machine 1) :
    (machine n L A).cost ≤ factor n A.time L * A.cost := by
  let T := A.time
  let C := count n T L
  let H := fun _ : Fin 1 => handler n T L
  let Z := 120*C+24
  have h₁ : pcount (prepare copy T L) ≤ C := by
    simp [C,count,copy,prepare,pcount,pcount_frmN,DHM.pcount_emitW]; omega
  have h₂ : pcount (post n) ≤ C := by simp [C,post,count,pcount,DHM.pcount_dropN]; omega
  obtain ⟨hf,_⟩ := EncodedPRFForward.shape copy T L trivial rfl
  have hp := (flags n).1
  have ht (p : Prog 6) (h : p.LoopFree) (h' : pcount p ≤ C) :
      p.timeBoundT (fun _ => cap T T L) ≤ work C (cap T T L) :=
    (timeBoundT_le_pcount _ h _ (fun _ => le_refl _)).trans (Nat.mul_le_mul h' (by omega))
  have hT : clock n T L ≤ timeCap n T L := by
    have := ht _ hf h₁
    have := ht _ hp h₂
    unfold clock timeCap
    dsimp [C] at *; omega
  let z := 1 + ∑ o, (9 + (InlineFwd.H₀ H o).states)
  have hz : z ≤ Z := by
    have hs (o : Fin 1) : (InlineFwd.H₀ H o).states = Fintype.card (H o).State+1 :=
      Fintype.card_option
    simp only [z,Fin.sum_univ_one]
    rw [hs]
    have card : Fintype.card (H 0).State = (prepare copy T L).size+12+(post n).size :=
      states_seqQ (ops' := 1) (.prog (prepare copy T L)) 0 RejectionForward.ports (.prog (post n)) (clock n T L)
    rw [card]
    have := DHM.size_le_of_loopFree hf
    have := DHM.size_le_of_loopFree hp
    unfold Z; omega
  have hsz : Nat.size z ≤ Z := (Nat.size_le.mpr Nat.lt_two_pow_self).trans hz
  have hD : linDescFactor (InlineFwd.H₀ H) ≤ 360*3^7*(Z+4)*(42+Z) := by
    change 360*3^7*(z+4)*(42+Nat.size z) ≤ _
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  apply (InlineFwd.cost_fwdMachine_le H A [] (clock n T L) L).trans
  apply Nat.mul_le_mul_right
  change (InlineFwd.chanFactor 1 * (linDescFactor (InlineFwd.H₀ H) +
    (clock n T L+2*L+4*1+22)) + 1)*InlineFwd.wsFactor 0 ≤ _
  have hw : InlineFwd.wsFactor 0 = 6 := by decide
  rw [hw]
  change _ ≤ (24*(360*3^7*(Z+4)*(42+Z)+(timeCap n T L+2*L+30))+1)*6
  exact Nat.mul_le_mul_right 6 (Nat.add_le_add_right (Nat.mul_le_mul
    (by decide : InlineFwd.chanFactor 1 ≤ 24) (by omega)) 1)

end Foundations.NonceCBCStrip
