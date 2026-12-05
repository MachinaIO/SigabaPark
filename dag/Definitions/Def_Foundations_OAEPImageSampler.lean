import Definitions.Def_Foundations_TDFExchange_Cost
import Definitions.Def_Foundations_TDFExchange_Security
import Definitions.Def_Foundations_OAEPPlusFreshChallenge
import Definitions.Def_Foundations_ROMKDFSlotTape

/-! # Native independent image challenge for guarded OAEP and OAEP+
The tape machine samples under the runtime public key, evaluates that
sample, and erases the preimage by selecting the ciphertext frame. -/
namespace Foundations.OAEPImageSampler
open SigabaNeo SigabaNeo.Tape Cslib ROM OAEPGuardedGame
def header : KeyExchange.Params := ⟨0,0⟩
def packet (pk : Word) := encodeTuple [KeyExchange.paramsWord header,pk]
noncomputable def machine (D : Trapdoor) := ROMKDF.SlotTape.single (TDFExchange.bob D.t header D.impl) 0

private theorem first_law (B : Machine) (arg : Word) (μ : PMF Word) (F : Word → PMF Word)
    (raw : B.run arg=μ.bind fun x => (F x).map fun y => encodeTuple [y,x]) :
    (ROMKDF.SlotTape.single B 0).run arg=μ.bind F := by
  rw [ROMKDF.SlotTape.single,Machine.run_andThenLin,raw,PMF.bind_bind]
  apply Probability.PMF.bind_congr_on_support
  intro x hx
  rw [PMF.bind_map]
  conv_rhs => rw [←PMF.bind_pure (F x)]
  apply Probability.PMF.bind_congr_on_support
  intro y hy
  change (ROMKDF.SlotTape.machine B.time 0).run (encodeTuple [y,x])=PMF.pure y
  apply ROMKDF.SlotTape.law _ 0 [y,x]
  apply ElGamalM.length_le_time_of_mem B arg
  rw [raw]
  exact (PMF.mem_support_bind_iff ..).mpr ⟨x,hx,(PMF.mem_support_map_iff ..).mpr ⟨y,hy,rfl⟩⟩

theorem law (D : Trapdoor) (pk sk : Word) (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support) :
    (machine D).run (packet pk)=(TDF.samp D.t D.impl pk).bind (TDF.eval D.t D.impl pk) :=
  first_law (TDFExchange.bob D.t header D.impl) _ _ _
    (TDFExchange.bobRaw D.t header D.impl pk (TDFExchange.keyLen D.t header D.impl _ hk).1)

theorem guarded (f : Format) (D : Trapdoor) (pk sk m : Word) (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (domain : uniformDomain f D) (valid : OAEPData.valid f.z f.digest m) :
    (machine D).run (packet pk)=(encrypt f D pk m empty).map Prod.fst := by
  rw [law D pk sk hk,domain (pk,sk) hk,PMF.bind_map,OAEPFreshChallenge.ciphertext f D pk m valid]
  rfl

theorem plus (w : OAEPPlusROM.Widths) (D : Trapdoor) (pk sk m : Word)
    (hk : (pk,sk)∈(TDF.keyGen D.t D.impl).support)
    (domain : TDF.samp D.t D.impl pk=uniformWord (w.msg+w.tag+w.seed)) (hm : m.length=w.msg) :
    (machine D).run (packet pk)=(uniformWord w.seed).bind fun r =>
      (OAEPPlusROM.pad w m r empty).bind fun z => TDF.eval D.t D.impl pk z.1 := by
  rw [law D pk sk hk,domain]
  symm
  calc _ = (uniformWord w.seed).bind (fun _ => (uniformWord (w.msg+w.tag+w.seed)).bind (TDF.eval D.t D.impl pk)) := by
             apply Probability.PMF.bind_congr_on_support;intro r hr
             rw [←OAEPPlusFreshChallenge.pad w m r hm (BitString.length_of_mem_support_uniformList hr),PMF.bind_map]
             rfl
       _ = _ := PMF.bind_const ..

theorem uniform : ∃ K d : ℕ,∀ D : Trapdoor,(machine D).cost≤K*(1+D.t.secBits+TDF.cost D.impl)^d := by
  let C := TDFExchange.bobK*6^20
  refine ⟨(500000*GGMHM.KM*24^2)*(C+1)^5,100,?_⟩
  intro D
  let X := 1+D.t.secBits+TDF.cost D.impl
  have size : TDFExchange.budget D.t header D.impl+1≤6*X := by
    simp [TDFExchange.budget,TDF.paramsWord,KeyExchange.paramsWord,header,unary,encodeTuple,
      Turing.MultiTapeTM.length_frame,X];omega
  have bob := (TDFExchange.bob_cost D.t header D.impl).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 20))
  rw [mul_pow,←Nat.mul_assoc] at bob
  change (TDFExchange.bob D.t header D.impl).cost≤C*X^20 at bob
  have pos : 1≤X^20 := Nat.one_le_pow _ _ (by dsimp [X];omega)
  have fit : 1+(TDFExchange.bob D.t header D.impl).cost+0≤(C+1)*X^20 := by rw [Nat.add_mul,one_mul];omega
  apply (ROMKDF.SlotTape.single_cost ..).trans
  calc _ ≤ (500000*GGMHM.KM*24^2)*((C+1)*X^20)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left fit _)
       _ = _ := by change _ = _*X^100;rw [mul_pow,←pow_mul];simp only [Nat.mul_assoc]
end Foundations.OAEPImageSampler
