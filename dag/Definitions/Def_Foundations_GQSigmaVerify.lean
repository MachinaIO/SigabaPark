import Definitions.Def_Foundations_GQSigmaTape
/-! # Acceptance characterizes the RSA unit equation on arbitrary Sigma input fields -/
namespace Foundations.GQSigmaTape
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Cslib
open GQTape GQIDVerifier GQChecked RSAHashStages RSAHashWires
private theorem routeV (P w h : ℕ) (pw vk t c z : Wd) (hp : pw.length=P) (hy : vk.length=w)
    (ht : t.length=w) (hc : c.length=h) (hz : z.length=w) :
    (route [P,w,w,h,w] (verArg w h)).M.run (encodeTuple [pw,vk,t,c,z])=
      PMF.pure (GQIDVerifier.packet vk t c z w h) := by
  simpa [verArg,eval,GQIDVerifier.packet,SigmaProverFork.extend] using
    route_run [P,w,w,h,w] (verArg w h) [pw,vk,t,c,z] (by simp [hp,hy,ht,hc,hz])
open Classical in
theorem verify_law (pw : Wd) (w h n e : ℕ) [NeZero n] (hn : 1<n) (hw : n<2^w) (he : e<2^w) (hh : h≤w)
    (y : U n) (t c z : Wd) (hc : c.length=h) :
    (verifier pw.length w h n e).run (encodeTuple [pw,word w y,t,c,z])=
      PMF.pure (encodeTuple [[decide (GQThreeChannel.Good w h e id y t c z)]]) := by
  rw [verifier,Machine.run_andThenLin,SigmaPacket.run_packet,PMF.pure_bind]
  by_cases shapes : t.length=w ∧ z.length=w
  · obtain ⟨ht,hz⟩ := shapes
    rw [dite_eq_left ((layout_match ..).mpr (by simp [word,ht,hc,hz])),Machine.run_andThenLin,
      routeV _ _ _ _ _ _ _ _ rfl (by simp [word]) ht hc hz,PMF.pure_bind,run_validator w n e hn hw he]
    have iff := (checked w h n e (word w y) t c z hh (by simp [word]) ht hc hz).trans (typed w h n e hw y t c z ht hc hz)
    simp only [iff]
  · have wrong : ¬ GQThreeChannel.Good w h e id y t c z := by
      rintro ⟨T,Z,d,ht,_,rfl,_⟩
      exact shapes ⟨by simpa [word] using congrArg List.length ht,by simp [word]⟩
    rw [dite_eq_right (fun ok => shapes (by simpa [word,hc] using (layout_match ..).mp ok)),Machine.run_andThenLin]
    unfold bad
    rw [routeV _ _ _ _ _ _ _ _ (by simp) (by simp) (by simp) (by simp) (by simp),PMF.pure_bind,run_validator w n e hn hw he]
    have no := checked w h n e (toBits w 0) (toBits w 0) (toBits h 0) (toBits w 0) hh (by simp) (by simp) (by simp) (by simp)
    have zero : val (toBits w 0)=0 := ModArith.toBits_lt_val (by positivity)
    have nu : ¬UnitRep 0 n := by simp [UnitRep];omega
    simp [no,wrong,Valid,zero,nu]
end Foundations.GQSigmaTape
