import Definitions.Def_Foundations_RSARevealTranscriptCertificate

open Foundations Foundations.RSARevealTranscriptCertificate SigabaNeo SigabaNeo.Lattices.Algo Turing Foundations.RSATDF

theorem Foundations.RSARevealTranscriptCertificate.marked_transcript_root (rp : RSA.Params) (bs : Finset ℕ) (p q x : ℕ) [NeZero (p*q)] (ms : List Bool) (rs : List W) (word : W)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q)
    (hn : 1<p*q) (hw : p*q<2^(2*rp.primeBits)) (hh : hit rp (p*q) x ms rs word) :
    ((RSARevealSelectedRecovery.machine rp bs ms).run
      (MultiTapeTM.frame word++encodeTuple (toBits (2*rp.primeBits) (p*q)::
        toBits (2*rp.primeBits) (x^rp.e%(p*q))::rs)))=PMF.pure (toBits (2*rp.primeBits) x) := by
  sorry
