import Definitions.Def_Foundations_ShannonSecrecy

open SigabaNeo Foundations Foundations.ShannonSecrecy

theorem solution (p : Cipher.Params) (I : Impl Cipher.sig) :
    Cipher.PerfectlySecure p I ↔ ∀ m n, Cipher.IsMsg p m → Cipher.IsMsg p n →
      ∀ S : Set (List Bool), (Cipher.cipherLaw p I m).toOuterMeasure S =
        (Cipher.cipherLaw p I n).toOuterMeasure S := by
  rw [machine_iff, event_iff]
  exact ⟨fun h m n hm hn => h ⟨m,hm⟩ ⟨n,hn⟩,
    fun h m n => h m.val n.val m.property n.property⟩
