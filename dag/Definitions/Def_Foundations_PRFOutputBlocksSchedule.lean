import Definitions.Def_Foundations_PRFOutputBlocksTape
import Definitions.Def_Foundations_CTR_RedLaw
import Definitions.Def_Foundations_PRFOutputBlocksOracle

/-! # Forwarding handler for a public schedule of PRF queries
The answer accumulator is the inlining handler's answer tape. Each round
installs the next public question, reads at most one block, appends it to the
accumulator, and clears its temporary tapes. -/
namespace Foundations.PRFOutputBlocks.Schedule
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open MRoutine ElGamalM ElGamalM.ElG EtMM EtMR CTRR GlueP

abbrev H := Relay.FwdRoutine (42 + mTapes Mc0 + 3) 1
abbrev St := Store (nT Mc0)
abbrev F := St → ProbOracleComp (fun _ : Fin 1 × Word => Word) St
noncomputable def state (q a : Word) : St := G Mc0 q (lv a [])

noncomputable def seqH (a b : H) : H := fwdF (a.machine.seq b.machine) (a.time+b.time)
noncomputable def tapeH (P : Prog 42) (B : ℕ) : H :=
  fwdF (liftOps (viewPhase Mc0 P)) (P.timeBoundT (fun _ => B))

noncomputable def queryH (x : Word) (m : ℕ) : H :=
  fwdF mQ (queryTime x.length m)

def question (x : Word) (m : ℕ) := MultiTapeTM.frame x ++ List.replicate m true
def install (x : Word) (m : ℕ) := putW (36 : Fin 42) (question x m)
def appendReply (m : ℕ) : Prog 42 := mvL 1 37 m ⨾ .prim (.clear 36)

noncomputable def handler (B m : ℕ) : List Word → H
  | [] => tapeH (nop 1) B
  | x::xs => seqH (tapeH (install x m) B)
    (seqH (queryH x m) (seqH (tapeH (appendReply m) B) (handler B m xs)))

noncomputable def readReply (x : Word) (m : ℕ) : F := fun s =>
  (fun y => Function.update s (eQ Mc0 tOut) (y.take m)) <$> ProbOracleComp.query (0,x)

noncomputable def program (m : ℕ) : List Word → F
  | [] => vF (nop 1)
  | x::xs => fun s => vF (install x m) s >>= fun s₁ => readReply x m s₁ >>= fun s₂ =>
    vF (appendReply m) s₂ >>= program m xs

def prepared (a x : Word) (m : ℕ) := Function.update (lv a []) 36 (question x m)
def answered (a x y : Word) (m : ℕ) := Function.update (prepared a x m) 37 y

theorem fit_base (B : ℕ) (a : Word) (ha : a.length ≤ B) : Fits (lv a []) (fun _ => B) := by
  intro i
  simp [lv,apply_ite List.length] <;> split <;> simp_all

theorem fit_prepared (B m : ℕ) (a x : Word) (ha : a.length ≤ B) (hq : (question x m).length ≤ B) :
    Fits (prepared a x m) (fun _ => B) := fits_upd (fit_base B a ha) 36 hq

theorem append_flags (m : ℕ) : (appendReply m).LoopFree ∧ (appendReply m).CoinFree := by
  refine ⟨⟨lf_mvL ..,trivial⟩,?_⟩
  have h := cf_mvL (1 : Fin 42) 37 m
  simp only [CoinFree] at *
  simp [appendReply,coinFreeB,h]

theorem appended (a x y : Word) (m : ℕ) (hy : y.length ≤ m) :
    run (appendReply m) (answered a x y m) = lv (a++y) [] := by
  simp only [appendReply,run_seq,run_mvL (by decide : (1:Fin 42) ≠ 37),run_prim,Prim.apply]
  funext i
  simp [answered,prepared,lv,Function.update_apply,List.take_of_length_le hy,List.drop_eq_nil_of_le hy]
  split_ifs <;> simp_all

private theorem stage (P : Prog 42) (hl : P.LoopFree) (B : ℕ) {D : St → Prop}
    (hd : ∀ s, D s → Fits (fun i => s (eW Mc0 i)) (fun _ => B)) :
    SRuns (tapeH P B).machine (tapeH P B).time D (vF P) :=
  ((srunsView Mc0 P (wf_of_lf P hl) (fun _ => B)).lift).mono le_rfl hd

theorem runs (B m : ℕ) (xs : List Word) (hm : m ≤ B)
    (hqs : ∀ x ∈ xs, (question x m).length ≤ B) :
    SRuns (handler B m xs).machine (handler B m xs).time
      (fun s => ∃ q a, s = state q a ∧ a.length + xs.length*m ≤ B) (program m xs) := by
  induction xs with
  | nil =>
    apply stage _ (by trivial)
    intro s ⟨q,a,hs,ha⟩
    subst s
    rw [state,G_comp]
    exact fit_base _ _ (by simpa using ha)
  | cons x xs ih =>
    let P₁ (s : St) := ∃ q a, s = G Mc0 q (prepared a x m) ∧ a.length + (xs.length+1)*m ≤ B
    let P₂ (s : St) := ∃ q a y, s = G Mc0 q (answered a x y m) ∧
      a.length + (xs.length+1)*m ≤ B ∧ y.length ≤ m
    have hq := hqs x (.head ..)
    apply SRuns.seq (stage _ (loopFree_putW ..) B (fun s ⟨q,a,hs,ha⟩ => by
      subst s
      rw [state,G_comp];exact fit_base _ _ (by omega)))
    · apply SRuns.seq (P := P₁) ((srunsQuery (0:Fin 1) (eQ Mc0) m x.length (fun _ => x)).mono le_rfl
        (fun s ⟨q,a,hs,ha⟩ => by subst s; simp [prepared,question,eQ_in,eQ_out,eQ_2,lv]))
      · apply SRuns.seq (P := P₂) (stage _ (append_flags m).1 B (fun s ⟨q,a,y,hs,ha,hy⟩ => by
          subst s
          rw [G_comp];exact fits_upd (fit_prepared B m a x (by omega) hq) 37 (hy.trans hm)))
        · exact ih (fun z hz => hqs z (.tail _ hz))
        · intro s ⟨q,a,y,hs,ha,hy⟩ v hv
          subst s
          obtain ⟨τ,O,u,u',hv⟩ := hv
          rw [runWith_vF _ _ (append_flags m).2,appended _ _ _ _ hy,PMF.mem_support_pure_iff] at hv
          refine ⟨q,a++y,congrArg Prod.fst hv,?_⟩
          simp only [List.length_append,Nat.add_mul,Nat.one_mul] at *;omega
      · intro s ⟨q,a,hs,ha⟩ v hv
        subst s
        obtain ⟨y,_,rfl⟩ := supp_map hv
        exact ⟨q,a,y.take m,by rw [eQ_out,update_G];rfl,ha,List.length_take_le ..⟩
    · intro s ⟨q,a,hs,ha⟩ v hv
      subst s
      obtain ⟨τ,O,u,u',hv⟩ := hv
      rw [state,runWith_vF _ _ (coinFree_putW ..),run_putW,PMF.mem_support_pure_iff] at hv
      exact ⟨q,a,congrArg Prod.fst hv,ha⟩

theorem program_law (p : PRF.Params) (g : Word → PMF Word)
    (hg : ∀ x, x.length = p.inLen → ∀ y ∈ (g x).support, y.length ≤ p.outLen)
    (xs : List Word) (hx : ∀ x ∈ xs, x.length = p.inLen) (q a : Word) :
    ProbOracleComp.runWith (PRF.evalOracle p.inLen g) (program p.outLen xs (state q a)) () =
      (collect p g xs).map (fun z => (state q (a++z),())) := by
  induction xs generalizing a with
  | nil =>
    rw [program,state,runWith_vF _ _ (cf_nop' _),run_nop]
    simp [collect,state,PMF.pure_map]
  | cons x xs ih =>
    have hxl := hx x (.head ..)
    simp only [program,ProbOracleComp.runWith_bind,state,runWith_vF _ _ (coinFree_putW ..),
      install,run_putW,PMF.pure_bind,readReply,ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query,PRF.evalOracle,hxl,ite_true,PMF.map_comp,PMF.bind_map,
      collect,PMF.map_bind,Function.comp_def,Prod.map_fst,Prod.map_snd,id_eq]
    apply Probability.PMF.bind_congr_on_support
    intro y hy
    rw [List.take_of_length_le (hg x hxl y hy),eQ_out,update_G]
    change ((ProbOracleComp.runWith _ (vF _ (G Mc0 q (answered a x y p.outLen))) ()).bind _) = _
    rw [runWith_vF _ _ (append_flags _).2,appended _ _ _ _ (hg x hxl y hy),PMF.pure_bind]
    change ProbOracleComp.runWith _ (program _ xs (state q (a++y))) () = _
    rw [ih (fun z hz => hx z (.tail _ hz))]
    simp [Function.comp_def,List.append_assoc,state]

end Foundations.PRFOutputBlocks.Schedule
