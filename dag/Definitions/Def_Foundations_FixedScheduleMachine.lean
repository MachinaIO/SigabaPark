import Definitions.Def_Foundations_PRFOutputBlocksReduction

/-! # A clocked machine for a fixed sequence of queries to a stateful oracle
It concatenates up to n bits of each response and invokes a supplied closed
decision machine. The oracle state, including a prefix-free query log, is preserved. -/
namespace Foundations.FixedScheduleMachine
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine
open PRFOutputBlocks PRFOutputBlocks.Schedule ElGamalM ElGamalM.ElG EtMM EtMR CTRR GlueP

noncomputable def answers {σ : Type} (O : Fin 1 × Word → StateT σ PMF Word) (n : ℕ) :
    List Word → σ → PMF (Word × σ)
  | [],s => PMF.pure ([],s)
  | x::xs,s => (O (0,x) s).bind fun r => (answers O n xs r.2).map fun z => (r.1.take n ++ z.1,z.2)

theorem length_answers {σ : Type} (O : Fin 1 × Word → StateT σ PMF Word) (n : ℕ) (xs : List Word)
    (s : σ) (r : Word × σ) (hr : r ∈ (answers O n xs s).support) : r.1.length ≤ xs.length*n := by
  induction xs generalizing s r with
  | nil => simp [answers] at hr; subst r; simp
  | cons x xs ih =>
    obtain ⟨v,_,hz⟩ := (PMF.mem_support_bind_iff ..).mp hr
    obtain ⟨z,hmem,he⟩ := (PMF.mem_support_map_iff ..).mp hz
    subst r
    simpa [Nat.succ_mul,Nat.add_comm] using Nat.add_le_add (List.length_take_le n v.1) (ih _ _ hmem)

theorem program_law {σ : Type} (O : Fin 1 × Word → StateT σ PMF Word) (n : ℕ) (xs : List Word)
    (s : σ) (q a : Word) :
    ProbOracleComp.runWith O (program n xs (state q a)) s =
      (answers O n xs s).map (fun z => (state q (a++z.1),z.2)) := by
  induction xs generalizing s a with
  | nil =>
    rw [program,state,runWith_vF _ _ (cf_nop' _),run_nop]
    simp [answers,state,PMF.pure_map]
  | cons x xs ih =>
    simp only [program,ProbOracleComp.runWith_bind,state,runWith_vF _ _ (coinFree_putW ..),
      install,run_putW,PMF.pure_bind,readReply,ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query,PMF.map_comp,PMF.bind_map,answers,PMF.map_bind,Function.comp_def]
    apply Probability.PMF.bind_congr_on_support
    rintro ⟨y,u⟩ _
    simp only [Prod.map_apply,Prod.fst,Prod.snd,id_eq]
    rw [eQ_out,update_G]
    change ((ProbOracleComp.runWith _ (vF _ (G Mc0 q (answered a x (y.take n) n))) u).bind _) = _
    rw [runWith_vF _ _ (append_flags _).2,appended _ _ _ _ (List.length_take_le ..),PMF.pure_bind]
    change ProbOracleComp.runWith _ (program _ xs (state q (a++y.take n))) u = _
    rw [ih]
    simp [Function.comp_def,List.append_assoc,state,PMF.map_comp]

def capacity (xs : List Word) (n : ℕ) := xs.length*n + 2*(xs.map List.length).max?.getD 0 + n + 2

noncomputable def scan (xs : List Word) (n : ℕ) (C : Machine) : Machine 1 :=
  let R := handler (capacity xs n) n xs
  InlineFwd.fwdMachine (fun _ : Fin 1 => R) (QFetchU.machine [] (xs.length*n) C) [] R.time (xs.length*n)

theorem scan_cost (xs : List Word) (n : ℕ) (C : Machine) :
    let R := handler (capacity xs n) n xs
    (scan xs n C).cost ≤ (InlineFwd.fwdFactor0 (fun _ : Fin 1 => R) R.time (xs.length*n) 0 * InlineFwd.wsFactor 0) *
      (QFetchU.factor 0 0 (xs.length*n) * C.cost) := by
  apply (InlineFwd.cost_fwdMachine_le ..).trans
  exact Nat.mul_le_mul_left _ (QFetchU.machine_cost [] _ C)

theorem scan_run {σ : Type} (O : Fin 1 × Word → StateT σ PMF Word) (xs : List Word)
    (n : ℕ) (C : Machine) (x : Word) (s : σ) :
    (scan xs n C).runWith O x s = (answers O n xs s).bind fun r => (C.run r.1).map (·,r.2) := by
  let B := capacity xs n
  let R := handler B n xs
  let J : Fin 1 × Word → StateT (Unit × σ) PMF Word := fun _ st =>
    (answers O n xs st.2).map fun z => (z.1,(),z.2)
  have len (o : Fin 1) (q : Word) (st : Unit) (u : σ) (r : Word × Unit × σ)
      (hr : r ∈ (J (o,q) (st,u)).support) : True ∧ r.1.length ≤ xs.length*n := by
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).mp hr
    exact ⟨trivial,length_answers O n xs u z hz⟩
  have hh (q : Word) : Relay.FwdRuns O R (Inline.layout q [] []) (fun u =>
      (J (0,q) ((),u)).map fun r => (Inline.layout q r.1 [],r.2.2)) := by
    have hqs (z : Word) (hz : z ∈ xs) : (question z n).length ≤ B := by
      have hl : z.length ≤ (xs.map List.length).max?.getD 0 := by
        cases he : (xs.map List.length).max? with
        | none => simp_all
        | some w => exact (List.max?_eq_some_iff.mp he).2 _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
      simp [B,capacity,question,MultiTapeTM.length_frame]; omega
    have run := runs B n xs (by unfold B capacity;omega) hqs
    have hp := fwdRuns_of_sruns O R.machine R.time run (state q [])
      ⟨q,[],rfl,by simp [B,capacity];omega⟩
    rw [EtMR.layout_G]
    change Relay.FwdRuns O R (state q []) _
    have eta (v : H) : fwdF v.machine v.time = v := by cases v; unfold fwdF; congr <;> apply Subsingleton.elim
    rw [eta] at hp
    convert hp using 1
    funext u
    rw [program_law]
    simp [J,state,EtMR.layout_G,PMF.map_comp,Function.comp_def]
  rw [scan,InlineFwd.runWith_fwdMachine _ _ _ _ _ O (fun _ : Unit => []) (fun _ => True)
    J (fun _ => le_rfl) (fun _ q _ _ _ => hh q) (fun o q st u _ _ => len o q st u) () trivial rfl]
  rw [QFetchU.machine_law [] (xs.length*n) J C ((),s) (fun r hr => (len (Fin.last 0) [] () s r hr).2)]
  simp only [J,PMF.bind_map,PMF.map_bind,Function.comp_def,LamportR.runWith_closed,PMF.map_comp]

end Foundations.FixedScheduleMachine
