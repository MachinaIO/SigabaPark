import Definitions.Def_Foundations_OPRFOneMoreDriverPorts
import Definitions.Def_Foundations_OPRFOneMorePrefetchDriver
import Definitions.Def_Foundations_ROMStatefulDriver

/-! # Five virtual receiver operations inlined into the two ordinary one-more ports
A counted prefix fills a persistent ticket bank. The receiver's three source
ports use the closed local hash processors and the ordinary solve channel.
Its final fourth query reads the indexed answer journal. -/
namespace Foundations.OPRFOneMoreTargetDriver
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing ROM Cascade.PacketRoute Cascade.PacketChain Yao.PrepWriter
open OPRFOneMoreTapeView OPRFOneMoreDriverLayout OPRFOneMoreDriverPorts
variable {G : Type} [DecidableEq G]

def swapW (B : ℕ) := let f:=field B; tuple [f 2,f 1]
noncomputable def swap (B : ℕ) := route B [1,2] (swapW B)
theorem swap_run (B : ℕ) (st q : ROM.Word) (h : (encodeTuple [st,q]).length≤B) :
    (swap B).M.run (encodeTuple [st,q])=PMF.pure (encodeTuple [q,st]) := by
  rw [swap,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[st,q]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [swapW,value_tuple,cat,framed,lit,field,slice,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le (l st (by simp)),List.take_of_length_le (l q (by simp))]

def extractW (B : ℕ) := let f:=field B; f 1
noncomputable def extract (B : ℕ) := route B [1,2] (extractW B)
theorem extract_run (B : ℕ) (st q : ROM.Word) (h : (encodeTuple [st,q]).length≤B) :
    (extract B).M.run (encodeTuple [st,q])=PMF.pure (st) := by
  rw [extract,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[st,q]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [extractW,value_tuple,cat,framed,lit,field,slice,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le (l st (by simp)),List.take_of_length_le (l q (by simp))]

def prefetchW (B : ℕ) := let f:=field B; tuple [lit [],tuple [f 1]]
noncomputable def prefetch (B : ℕ) := route B [1,2] (prefetchW B)
theorem prefetch_run (B : ℕ) (st q : ROM.Word) (h : (encodeTuple [st,q]).length≤B) :
    (prefetch B).M.run (encodeTuple [st,q])=PMF.pure (encodeTuple [[],encodeTuple [st]]) := by
  rw [prefetch,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[st,q]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [prefetchW,value_tuple,cat,framed,lit,field,slice,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le (l st (by simp)),List.take_of_length_le (l q (by simp))]

def solveW (B : ℕ) := let f:=field B; tuple [f 2,tuple [f 1]]
noncomputable def solve (B : ℕ) := route B [1,2] (solveW B)
theorem solve_run (B : ℕ) (st q : ROM.Word) (h : (encodeTuple [st,q]).length≤B) :
    (solve B).M.run (encodeTuple [st,q])=PMF.pure (encodeTuple [q,encodeTuple [st]]) := by
  rw [solve,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[st,q]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [solveW,value_tuple,cat,framed,lit,field,slice,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le (l st (by simp)),List.take_of_length_le (l q (by simp))]

def appendW (B : ℕ) := let f:=field B; tuple [lit [],tuple [f 2,f 3,cat (f 4) (framed (f 1)),f 5,f 6]]
noncomputable def append (B : ℕ) := route B [1,2,3,4,5,6] (appendW B)
theorem append_run (B : ℕ) (g t i bank u j : ROM.Word) (h : (encodeTuple [g,t,i,bank,u,j]).length≤B) :
    (append B).M.run (encodeTuple [g,t,i,bank,u,j])=PMF.pure (encodeTuple [[],encodeTuple [t,i,bank ++ MultiTapeTM.frame g,u,j]]) := by
  rw [append,route_run _ _ _ _ (by unfold GlueP.Reserved;decide) (by decide) (by decide) rfl h]
  have l (a) (ha : a∈[g,t,i,bank,u,j]) := (field_len _ _ ha).trans h
  simp (config:={decide:=true}) [appendW,value_tuple,cat,framed,lit,field,slice,env,Yao.PrepWriter.port,GlueP.ld,GlueP.updApp,Function.update_apply,
    List.take_of_length_le (l g (by simp)),List.take_of_length_le (l t (by simp)),List.take_of_length_le (l i (by simp)),List.take_of_length_le (l bank (by simp)),List.take_of_length_le (l u (by simp)),List.take_of_length_le (l j (by simp))]

noncomputable def install (B : ℕ) := chain (firstInput B) append
noncomputable def plan (C : Codec G ROM.Word) (R : BLSRecognition.Message C.group) (B m n w ell : ℕ) :
    ROMStatefulDriver.Plan 5 2 :=
  ![ROMStatefulDriver.localM (chain (swap B) (fun b => firstM b m n w)).M,
    ROMStatefulDriver.localM (chain (swap B) (fun b => OPRFOneMoreRequestGate.stage C R b (secondM b m n w ell).M)).M,
    ROMStatefulDriver.exchange 1 (solve B).M (GGMHM.idM B),
    ROMStatefulDriver.localM (chain (extract B) readJournal).M,
    ROMStatefulDriver.exchange 0 (prefetch B).M (install B).M]

noncomputable def source (A : Machine 3) (T : ℕ) := OPRFOneMorePrefetchDriver.machine (OPRFOneMoreTerminalTape.machine A T) A.time

noncomputable def target (C : Codec G ROM.Word) (R : BLSRecognition.Message C.group)
    (B m n w ell T : ℕ) (A : Machine 3) : Machine 2 :=
  ROMStatefulDriver.machine (plan C R B m n w ell) (source A T) w (store C [] {} [])

theorem clocked (C : Codec G ROM.Word) (R : BLSRecognition.Message C.group)
    (B m n w ell T : ℕ) (A : Machine 3) (x : ROM.Word) (U : PMF G) (power : G → G) :
    let O := ROMStatefulDriver.host (plan C R B m n w ell) w (OPRFOneMoreNativePorts.oracle C U power)
    (target C R B m n w ell T A).runWith (OPRFOneMoreNativePorts.oracle C U power) x {} =
      ((OPRFOneMorePrefetchDriver.calls O A.time (store C [] {} [],{})).bind (fun st =>
        (OPRFOneMoreTerminalTape.machine A T).runWith (fun q => O (q.1.castSucc,q.2)) x st)).map (fun r => (r.1,r.2.2)) := by
  intro O
  rw [target,ROMStatefulDriver.run,source,OPRFOneMorePrefetchDriver.run]

end Foundations.OPRFOneMoreTargetDriver
