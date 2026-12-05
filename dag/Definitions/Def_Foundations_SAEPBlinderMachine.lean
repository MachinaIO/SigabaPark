import Definitions.Def_Foundations_SAEPDyadicBlinders
import Definitions.Def_Foundations_SealedTagFreshMachine

/-! A fixed-width machine samples both RSA blinders. Projection to the
modulus-dependent width is by truncation of the low-order bits. The
program can therefore be fixed before the RSA modulus is supplied. -/
namespace Foundations.SAEPBlinderMachine
open SigabaNeo Cslib ROM SigabaNeo.Lattices.Algo SealedTagFreshMachine
open SigabaNeo.Tape.Prog
open SAEPInstanceTransfer SAEPDyadicBlinders GGMHM GlueP ElGamalM

noncomputable def machine (rp : RSA.Params) := core (2*rp.primeBits) (2*rp.primeBits)

noncomputable def read (N : ℕ) (packed : Word) :=
  let rows := decodeTuple 2 packed
  (val ((rows.getD 0 []).take N.size), val ((rows.getD 1 []).take N.size))

theorem raw (rp : RSA.Params) (N : ℕ) (cap : N.size≤2*rp.primeBits) (input : Word) :
    ((machine rp).run input).map (read N) =
    (SAEPDyadicBlinders.coins N).bind fun u => (SAEPDyadicBlinders.coins N).map (u,·) := by
  have one : (uniformWord (2*rp.primeBits)).map (fun w => val (w.take N.size))=SAEPDyadicBlinders.coins N := by
    unfold SAEPDyadicBlinders.coins
    rw [←RSATDF.MachineLemmas.uniformBelow_two_pow,←BitString.uniformList_take cap,PMF.map_comp]
    rfl
  rw [machine,core_run,distribution,PMF.map_bind,←one,PMF.bind_map]
  apply Probability.PMF.bind_congr_on_support;intro u _
  dsimp only [Function.comp_apply]
  rw [PMF.map_comp,PMF.map_comp]
  apply Probability.PMF.map_congr_on_support;intro v _
  simp only [Function.comp_apply,read,show 2=[u,v].length from rfl,decodeTuple_encodeTuple]
  rfl

theorem finite_run (rp : RSA.Params) (p q b : ℕ)
    (key : (p,q)∈RSA.primePairs rp.primeBits rp.e) (P : Predictor) (y : ℕ) (input : Word)
    [NeZero (p*q)] :
    ((machine rp).run input).bind (fun packed =>
      let uv := read (p*q) packed
      round (p*q) rp.e ((p*q).size-1-b) (2*rp.primeBits) (P (p*q)) y uv.1 uv.2) =
      finiteRun rp b P (p*q) y := by
  have ⟨_,_,_,_,cap⟩ := RSATDF.MachAssembly.primePairs_facts key
  have eq := raw rp (p*q) (Nat.size_le.mpr cap) input
  rw [finiteRun,dif_neg (NeZero.ne _)]
  let K := fun uv : ℕ × ℕ => round (p*q) rp.e ((p*q).size-1-b) (2*rp.primeBits) (P (p*q)) y uv.1 uv.2
  simpa only [PMF.bind_map,PMF.bind_bind,Function.comp_def,K] using congrArg (fun μ => PMF.bind μ K) eq

theorem uniform : ∃ K d : ℕ,∀ rp,(machine rp).cost≤K*(rp.primeBits+1)^d := by
  refine ⟨(KM+6*3^42*65*241)*128^2,2,?_⟩
  intro rp
  have hc := cost_boundedM_le _ (shape (2*rp.primeBits) (2*rp.primeBits)) 0
  have hp : 0+pcount (SealedTagFreshMachine.program (2*rp.primeBits) (2*rp.primeBits))+2 ≤ 128*(rp.primeBits+1) := by
    simp [SealedTagFreshMachine.program,pcount,DHM.pcount_coinsP,pcount_frmL];omega
  exact (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _))).trans_eq (by ring)
end Foundations.SAEPBlinderMachine
