import Definitions.Def_Foundations_FSSharedRoutes

/-! Two local tape ports for the adaptive statement-only simulator. The relation
checker supplies the marked public statement on a valid request. Malformed or
invalid requests return the empty word and preserve the entire private state. -/
namespace Foundations.FSSharedDispatcher
open SigabaNeo Cslib ROM SigmaProtocol FiatShamirROMProgramming
open Cascade.PacketRoute Cascade.PacketChain ShamirRoot FSSharedRoutes
def box (M : Machine) : Stage := ⟨M,M.cost,le_rfl⟩
def view (r : Word × ROM.State) := encodeTuple [r.1,state r.2]
noncomputable def closeView (M : Stage) := chain M wrapOut
theorem close_law (M : Stage) (w : Word) (d : PMF (Word × ROM.State))
    (law : M.M.run w=d.map (fun r => FSLoggedHashPort.packet r.1 r.2)) :
    (closeView M).M.run w=d.map view := by
  rw [←PMF.bind_pure_comp]
  apply map_chain _ _ _ _ _ law
  intro v _ fit
  exact wrapOut_run _ _ _ _ _ fit
noncomputable def publicPort (h : ROM.Params) (m B : ℕ) := chain (hashArg B) fun n =>
  closeView (FSLoggedHashPort.machine true h m (n+h.outLen))
theorem public_law (h : ROM.Params) (m B : ℕ) (q : Word) (s : ROM.State)
    (fit : (encodeTuple [state s,q]).length≤B) (rows : s.table.length≤m) :
    (publicPort h m B).M.run (encodeTuple [state s,q]) = (ROM.hash h true q s).map view := by
  apply pure_chain _ _ _ _ (hashArg_run B (state s) q fit)
  intro fit'
  apply close_law
  exact FSLoggedHashPort.apply_hash true h m _ q s (by rw [flat];omega) rows (by omega)

noncomputable def choices (pw : Word) (M : Machine) (B : ℕ) := chain (admitArgs pw B) fun n =>
  Cascade.PacketBranch.stage n (box (GGMHM.idM n)) (closeView (box (FSSharedProofPort.host M n)))
noncomputable def proofPort (pw : Word) (C M : Machine) (B : ℕ) :=
  chain (exchange B) fun n => chain (first n (box C)) (choices pw M)
noncomputable def tag (R : Relation) (q : Word) :=
  ((request R q).map (fun xy => true::R.encY xy.2)).getD []
def Admission (R : Relation) (C : Machine) (T : ℕ) := ∀ q : Word,q.length≤T → C.run q=PMF.pure (tag R q)

theorem choices_law {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (n B : ℕ) (q : Word) (s : ROM.State) (pw : (SigmaProtocol.paramsWord R p).length≤n)
    (hh : p.chalLen≤n) (hy : ∀ x y,request R q=some (x,y) → (R.encY y).length≤n)
    (fit : (encodeTuple [tag R q,state s]).length≤B) :
    (choices (SigmaProtocol.paramsWord R p) (FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen) B).M.run
      (encodeTuple [tag R q,state s])=(handler R p I ⟨0,0⟩ true (0,q) s).map view := by
  apply pure_chain _ _ _ _ (admitArgs_run _ B (tag R q) (state s) fit)
  intro good
  rw [Cascade.PacketBranch.run_stage _ _ _ _ _ _ good]
  cases eq : request R q with
  | none =>
    simp only [tag,eq,Option.map_none,Option.getD_none,ite_true]
    rw [show (box (GGMHM.idM _)).M.run _=_ from GGMHM.run_idM _ _ ((field_len _ _ (List.Mem.head _)).trans good)]
    simp [handler,eq,view]
  | some xy =>
    rcases xy with ⟨x,y⟩
    simp only [tag,eq,Option.map_some,Option.getD_some,List.cons_ne_nil,ite_false,List.drop_succ_cons,List.drop_zero] at good ⊢
    simp only [handler,ite_true,eq,Bool.true_eq,↓reduceIte]
    have ein : encodeTuple [encodeTuple [SigmaProtocol.paramsWord R p,R.encY y],R.encY y]++state s = FSSharedProofPort.input (SigmaProtocol.paramsWord R p) (R.encY y) s := by
      simp [state,FSSharedProofPort.input,FSSharedProofPort.tail,SigabaNeo.Tape.Prog.encodeTuple_cons,SigabaNeo.Tape.Prog.encodeTuple_nil,List.append_assoc]
    rw [ein] at good ⊢
    apply close_law
    apply FSSharedProofPort.law p I n _ y pw (hy x y eq) hh
    exact (field_len _ _ (List.Mem.tail _ (List.Mem.head _))).trans good

theorem proof_law {R : Relation} (p : SigmaProtocol.Params) (I : SigabaNeo.Impl SigmaProtocol.sig)
    (C : Machine) (n B T : ℕ) (hc : Admission R C T) (q : Word) (s : ROM.State)
    (time : C.time≤n) (hq : q.length≤T) (pw : (SigmaProtocol.paramsWord R p).length≤n) (hh : p.chalLen≤n)
    (fit : (encodeTuple [state s,q]).length≤B) :
    (proofPort (SigmaProtocol.paramsWord R p) C (FSMixedWidthProof.sample (I.machine Alg.simulate) n p.chalLen) B).M.run
      (encodeTuple [state s,q])=(handler R p I ⟨0,0⟩ true (0,q) s).map view := by
  apply pure_chain _ _ _ _ (exchange_run _ _ _ fit)
  intro done
  apply pure_chain _ _ _ _ (ShamirRoot.carried _ (box C) q (tag R q) [state s] done (hc q hq))
  intro cap
  apply choices_law p I n _ q s pw hh _ cap
  intro x y eq
  have mem : true::R.encY y ∈ (C.run q).support := by simp [hc q hq,tag,eq]
  have hlen := (MLoop.length_le_time_of_mem_run _ _ _ mem).trans time
  simp at hlen;omega

end Foundations.FSSharedDispatcher
