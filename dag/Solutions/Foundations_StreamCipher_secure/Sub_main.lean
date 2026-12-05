import Definitions.Def_Foundations_StreamCipher_Post
import Theorems.Thm_Foundations_StreamCipher_streamImpl_exists
import Theorems.Thm_Foundations_PRG_gen_pure

open SigabaNeo Foundations

theorem solution (secBits secBits' seedLen outLen : ℕ) :
    ∃ C : ℕ, ∀ g : Impl PRG.sig,
      PRG.WellFormed (StreamCipher.prgParams secBits' seedLen outLen) g →
      ∃ impl : Impl Cipher.sig,
        StreamCipher.IsStreamImpl (StreamCipher.params secBits seedLen outLen)
          (StreamCipher.prgParams secBits' seedLen outLen) g impl ∧
        Cipher.cost impl ≤ C * PRG.cost g ∧
        Cipher.Correct (StreamCipher.params secBits seedLen outLen) impl ∧
        ∀ (m : ℕ) (K : StreamCipher.HandlerKit (StreamCipher.params secBits seedLen outLen)
          (StreamCipher.prgParams secBits' seedLen outLen) m),
          PRG.Secure (StreamCipher.prgParams secBits' seedLen outLen) g →
          2 ^ (secBits + 2) * (StreamCipher.redFactor K StreamCipher.postKit false +
            StreamCipher.redFactor K StreamCipher.postKit true) ≤ 2 ^ secBits' →
          Cipher.SemanticallySecure (StreamCipher.params secBits seedLen outLen) impl := by
  obtain ⟨C, hC⟩ := StreamCipher.streamImpl_exists secBits secBits' seedLen outLen
  refine ⟨C, fun g hWF => ?_⟩
  obtain ⟨impl, himpl, hcost⟩ := hC g hWF
  have hmsg : ∀ m, Cipher.IsMsg (StreamCipher.params secBits seedLen outLen) m →
      m.length ≤ (StreamCipher.prgParams secBits' seedLen outLen).outLen :=
    fun m hm => StreamCipher.isMsg_params.mp hm
  refine ⟨impl, himpl, hcost, ?_, fun m K hSec hF => ?_⟩
  · exact StreamCipher.correct_of_isStreamImpl _ _ g impl himpl hWF rfl hmsg
      (fun k => PRG.gen_pure _ g k)
  · exact StreamCipher.semanticallySecure_of_kits _ _ g impl himpl hWF hSec rfl hmsg K
      StreamCipher.postKit hF
