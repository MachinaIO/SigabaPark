import Definitions.Def_Foundations_OPRFOneMoreTargetDriver

/-! # Transactions at the external two-channel one-more interface
The prefetch transaction appends exactly the ticket recorded by the host.
The solve transaction delegates malformed group encodings to the ordinary
host and preserves all five private fields. -/
namespace Foundations.OPRFOneMoreTargetTransactions
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM OPRFOneMoreTapeView OPRFOneMoreTargetDriver
open OPRFOneMoreClient OPRFOneMoreDriverLayout OPRFOneMoreDriverPorts
open OPRFOneMoreBankExecution OPRFOneMoreNativePorts Cascade.PacketChain
variable {G : Type} [DecidableEq G]

theorem pureRead (M : Machine) (x a s : Word) (h : M.run x=PMF.pure (encodeTuple [a,s])) :
    OPRFOneMorePairResult.effect M x=PMF.pure (a,s) := by
  simp only [OPRFOneMorePairResult.effect,h,PMF.pure_map,OPRFOneMorePairResult.reads]

private theorem exchangeStep {a e : ℕ} {τ : Type} (F : ROMStatefulDriver.Plan a e)
    (i : Fin a) (o : Fin e) (prep after : Machine) (port : F i=ROMStatefulDriver.exchange o prep after)
    (L : ℕ) (q st req keep : Word) (O : Fin e × Word → StateT τ PMF Word) (l : τ)
    (h : prep.run (encodeTuple [st,q])=PMF.pure (encodeTuple [req,keep]))
    (response newState : Word × τ → Word)
    (post : ∀ z∈(O (o,req) l).support,
      after.run (MultiTapeTM.frame (z.1.take L)++keep)=PMF.pure (encodeTuple [response z,newState z])) :
    ROMStatefulDriver.host F L O (i,q) (st,l)=(O (o,req) l).map (fun z => (response z,newState z,z.2)) := by
  simp only [ROMStatefulDriver.host,port,ROMStatefulDriver.exchange,pureRead _ _ _ _ h,PMF.pure_bind]
  rw [←PMF.bind_pure_comp]
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  rw [pureRead _ _ _ _ (post z hz),PMF.pure_map];rfl

theorem prefetchStep (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ)
    (U : PMF G) (power : G → G) (width : ∀ v,(C.group v).length ≤ w)
    (t i bank u j : Word) (l : Ledger G)
    (h : (encodeTuple [encodeTuple [t,i,bank,u,j],[]]).length ≤ B)
    (fits : ∀ v,(encodeTuple [C.group v,encodeTuple [t,i,bank,u,j]]).length ≤ B) :
    ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power) (4,[]) (encodeTuple [t,i,bank,u,j],l) =
      U.map (fun v => ([],encodeTuple [t,i,bank++MultiTapeTM.frame (C.group v),u,j],
        {l with challenges:=l.challenges++[v]})) := by
  let st := encodeTuple [t,i,bank,u,j]
  let O := oracle C U power
  let response := fun (_ : Word × Ledger G) => ([] : Word)
  let newState := fun z : Word × Ledger G => encodeTuple [t,i,bank++MultiTapeTM.frame z.1,u,j]
  have post (z : Word × Ledger G) (hz : z∈(O (0,[]) l).support) :
      (install B).M.run (MultiTapeTM.frame (z.1.take w)++encodeTuple [st]) =
        PMF.pure (encodeTuple [response z,newState z]) := by
    change z∈(U.map _).support at hz
    obtain ⟨v,_,rfl⟩ := (PMF.mem_support_map_iff ..).mp hz
    dsimp only
    rw [List.take_of_length_le (width v)]
    apply pure_chain _ _ _ _ (firstInput_run B (C.group v) st (fits v))
    exact fun cap => append_run _ _ _ _ _ _ _ cap
  have tx := exchangeStep (plan C R B m n w ell) 4 0 (prefetch B).M (install B).M rfl
    w [] st [] (encodeTuple [st]) O l (prefetch_run B st [] h) response newState post
  exact tx.trans (PMF.map_comp ..)

theorem bankPrefix (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ)
    (U : PMF G) (power : G → G) (width : ∀ v,(C.group v).length ≤ w) (t i u j : Word)
    (N : ℕ) (fits : ∀ (xs : List G),xs.length ≤ N →
      (encodeTuple [encodeTuple [t,i,words C xs,u,j],[]]).length ≤ B ∧
      ∀ v,(encodeTuple [C.group v,encodeTuple [t,i,words C xs,u,j]]).length ≤ B) :
    ∀ k (xs : List G) (l : Ledger G), xs.length+k ≤ N →
      OPRFOneMorePrefetchDriver.calls (ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power))
        k (encodeTuple [t,i,words C xs,u,j],l) =
        (OPRFOneMorePreload.bank U k).map fun ys =>
          (encodeTuple [t,i,words C (xs++ys),u,j],OPRFOneMorePreload.pad l ys) := by
  intro k
  induction k with
  | zero => intro xs l h;simp [OPRFOneMorePrefetchDriver.calls,OPRFOneMorePreload.bank,OPRFOneMorePreload.pad]
  | succ k ih =>
    intro xs l h
    have fit := fits xs (by omega)
    rw [OPRFOneMorePrefetchDriver.calls,show Fin.last 4=(4 : Fin 5) from rfl,
      prefetchStep C R B m n w ell U power width t i (words C xs) u j l fit.1 fit.2,
      PMF.bind_map,OPRFOneMorePreload.bank,PMF.map_bind]
    apply congrArg (PMF.bind U);funext v
    have add : words C (xs++[v])=words C xs++MultiTapeTM.frame (C.group v) := by
      simp [words,List.map_append,GGMHM.encodeTuple_append',encodeTuple_cons,encodeTuple_nil]
    simp only [Function.comp_apply,←add]
    rw [ih _ _ (by simp;omega),PMF.map_comp]
    exact congrArg (fun f => (OPRFOneMorePreload.bank U k).map f) (funext fun ys => by
      simp [Function.comp_def,OPRFOneMorePreload.pad,List.append_assoc])

theorem solveStep (C : Codec G Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ)
    (U : PMF G) (power : G → G) (width : ∀ v,(C.group v).length ≤ w)
    (q st : Word) (l : Ledger G) (h : (encodeTuple [st,q]).length ≤ B)
    (fits : ∀ a,a.length ≤ w → (encodeTuple [a,st]).length ≤ B) :
    ROMStatefulDriver.host (plan C R B m n w ell) w (oracle C U power) (2,q) (st,l) =
      (oracle C U power (1,q) l).map fun z => (z.1,st,z.2) := by
  apply exchangeStep (plan C R B m n w ell) 2 1 (solve B).M (GGMHM.idM B) rfl w q st q (encodeTuple [st])
    (oracle C U power) l (solve_run B st q h) Prod.fst (fun _ => st)
  intro z hz
  have hl : z.1.length ≤ w := by
    simp only [oracle,show (1:Fin 2)≠0 from by decide,ite_false] at hz
    split at hz
    · rw [(PMF.mem_support_pure_iff ..).mp hz];simp
    · rw [(PMF.mem_support_pure_iff ..).mp hz];apply width
  rw [List.take_of_length_le hl]
  exact GGMHM.run_idM B _ (fits z.1 hl)

end Foundations.OPRFOneMoreTargetTransactions
