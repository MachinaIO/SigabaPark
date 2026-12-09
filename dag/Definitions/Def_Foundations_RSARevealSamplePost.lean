import Definitions.Def_Foundations_RSARevealSampledDriver
/-! # Bounded RSA blinder sampler with a runtime continuation -/
namespace Foundations.RSARevealSamplePost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib Turing RSAHashStages RSAHashWires
open RSARevealSampledDriver (prep supportCalls valid accepted)
abbrev W := List Bool
noncomputable def sample (post : Machine) (w e b T : ℕ) (ms : List Bool) :=
  let M:=RSARevealRetryMachine.machine w e b T
  let F:=M.time+4*w+2
  (route [w,w] (RSARevealSampledDriver.prep w ms)).M.andThenLin (RevocationTree.Batch.machine M
    (RSARevealTimeoutDriver.gate w ms.length post) F ms.length 2)

attribute [local irreducible] RevocationTree.Batch.machine RevocationTree.Batch.allCalls RSARevealRetryMachine.machine RSARevealTimeoutDriver.gate Machine.run Machine.andThenLin RSAHashStages.route

theorem sampling (post : Machine) (w e b T n y : ℕ) (ms : List Bool)
    (hn : 1<n) (hw : n<2^w) (hy : y<n) (hb : b<n) :
    (sample post w e b T ms).run (RSABlinderTrial.input w n y)=
    (RevocationTree.Batch.allCalls (RSARevealRetryMachine.machine w e b T) (ms.map (RSARevealTableMachine.argWord w n y))).bind
      (fun rs => if []∈rs then PMF.pure [] else post.run (encodeTuple (toBits w n::toBits w y::rs))) := by
  let M:=RSARevealRetryMachine.machine w e b T
  let args:=ms.map (RSARevealTableMachine.argWord w n y)
  let tail:=[toBits w n,toBits w y]
  have lay : (route [w,w] (prep w ms)).M.run (RSABlinderTrial.input w n y)=PMF.pure (encodeTuple (args++tail)) := by
    unfold RSABlinderTrial.input;rw [route_run _ _ _ (by simp)]
    have same:=RSARevealTableMachine.prepare w n y ms
    unfold RSABlinderTrial.input at same
    rw [route_run _ _ _ (by simp)] at same
    simp only [RSARevealTableMachine.prep,eval_tuple] at same
    have eq:=encodeTuple_injective (by simpa using congrArg PMF.support same)
    simp [prep,eval_tuple,eq,tail,eval,args]
  have bat:=RevocationTree.Batch.run_machine M (RSARevealTimeoutDriver.gate w ms.length post)
    (M.time+4*w+2) args tail (by omega) (by
      intro v hv;rcases List.mem_append.mp hv with h|h
      · obtain ⟨m,_,rfl⟩:=List.mem_map.mp h
        simp [RSARevealTableMachine.argWord,RSABlinderTrial.input,encodeTuple_cons,encodeTuple_nil];omega
      · simp [tail] at h;rcases h with rfl|rfl <;> simp <;> omega)
  simp only [args,List.length_map,tail,List.length_cons,List.length_nil] at bat
  rw [sample,Machine.run_andThenLin,lay,PMF.pure_bind,bat]
  apply Probability.PMF.bind_congr_on_support;intro rs hrs
  obtain ⟨len,ok⟩:=supportCalls M args (valid w n) (by
    intro x hx;obtain ⟨m,hm,rfl⟩:=List.mem_map.mp hx
    exact accepted w e b T n _ hn hw (by cases m <;> simp <;> omega) hb) rs hrs
  rw [show args.length=ms.length by simp [args]] at len
  have gate:=RSARevealTimeoutDriver.gateLaw w post (toBits w n) (toBits w y) rs
    (length_toBits ..) (length_toBits ..) (fun v hv => (ok v hv).imp_right And.left)
  rw [len] at gate
  rw [show tail++rs=toBits w n::toBits w y::rs from rfl,gate]

end Foundations.RSARevealSamplePost
