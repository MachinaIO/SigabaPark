import Definitions.Def_Foundations_SigncryptionSignedReply
import Definitions.Def_Foundations_SigncryptionCCARawGame
/-! # Adaptive ciphertext signing over the live identity-bound CCA channel
The protected encryption port signs the challenger ciphertext; the decryption
port keeps the sender check and the common ciphertext replay state. This is
the inner service called after admission and signature verification. -/
namespace Foundations.SigncryptionSignedTransport
open SigabaNeo Cslib Turing SigncryptionCCAIdentityWires SignatureExchangeDriver
open SigncryptionSignedReply
abbrev W := List Bool
noncomputable def bound (sp : Signature.Params) (s sk rid : W) (S : Impl Signature.sig) (T L : ℕ) :=
  T+L+s.length+sk.length+rid.length+(Signature.paramsWord sp).length+(signer S).time+1
noncomputable def channels (sp : Signature.Params) (s sk rid : W) (S : Impl Signature.sig) (T L : ℕ) (j : Fin 2) : Ports :=
  if j=PKE.encOp then
    let b:=bound sp s sk rid S T L
    ⟨TDFExchange.router (first b s true).block,reply b sp S sk rid,32*(b+1),L,4*(b+1)⟩
  else SigncryptionCCAIdentityDriver.ports T L s j
noncomputable def machine (sp : Signature.Params) (sid sk rid : W) (S : Impl Signature.sig) (L : ℕ) (A : Machine 2) :=
  SigncryptionCCATransport.machine (channels sp sid sk rid S A.time L) A
noncomputable def law (sp : Signature.Params) (s sk rid : W) (S : Impl Signature.sig) (T L : ℕ) (j : Fin 2) :
    Law (channels sp s sk rid S T L j) T := by
  by_cases h : j=PKE.encOp
  · let b:=bound sp s sk rid S T L
    rw [channels,if_pos h]
    refine ⟨fun q=>PMF.pure (req b s true q),
      fun _ c=>(Signature.sign sp S sk (encodeTuple [c,rid])).map fun sig=>encodeTuple [c,sig],?_,?_,?_,?_⟩
    · intro q hq;rw [PMF.pure_map];exact request b s q true (by dsimp [b,bound];omega) (by dsimp [b,bound];omega)
    · intro q hq z hz;obtain rfl:=(PMF.mem_support_pure_iff ..).mp hz
      have sz:=sizes b q
      simp [req,GGM.length_encodeTuple'];dsimp [b,bound] at *;omega
    · intro q hq z hz c hc;obtain rfl:=(PMF.mem_support_pure_iff ..).mp hz
      change c.length≤L at hc
      have fit : ∀ x∈[Signature.paramsWord sp,sk,rid,c],x.length≤b := by
        simp only [List.mem_cons,List.not_mem_nil,or_false];rintro x (rfl|rfl|rfl|rfl) <;> dsimp [b,bound] <;> omega
      simpa [req,PMF.map_comp,Function.comp_def] using signed b sp S sk rid c fit (by dsimp [b,bound];omega)
    · intro q hq z hz c hc r hr
      obtain ⟨sig,hs,rfl⟩:=(PMF.mem_support_map_iff ..).mp hr
      have eq : (signer S).run (encodeTuple [Signature.paramsWord sp,sk,encodeTuple [c,rid]])=Signature.sign sp S sk (encodeTuple [c,rid]) := by
        rw [signer,RevocationTree.Call.single_run,Signature.sign,Glue.out1_eq_map _ _ rfl]
      rw [←eq] at hs
      have len:=MLoop.length_le_time_of_mem_run _ _ _ hs
      change c.length≤L at hc
      simp [PRFMAC.length_two,bound];omega
  · rw [channels,if_neg h];exact SigncryptionCCAIdentityDriver.law T L s j

theorem adaptive (sp : Signature.Params) (sid sk rid : W) (S : Impl Signature.sig) (L : ℕ) (A : Machine 2)
    {U : Type} (O : Fin 2 × W → StateT U PMF W) (x : W) (u : U) :
    (machine sp sid sk rid S L A).runWith O x u=
      A.runWith (SigncryptionCCATransport.oracle (law sp sid sk rid S A.time L) O) x u :=
  SigncryptionCCATransport.execution _ _ _ _ _ _
end Foundations.SigncryptionSignedTransport
