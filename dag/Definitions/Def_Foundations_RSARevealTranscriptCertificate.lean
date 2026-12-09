import Definitions.Def_Foundations_RSARevealInversionOutputs
/-! # Lower bound on the native RSA inverter's root probability
Measure successful transcripts of the actual sampled-table driver. Both a
correct masked unit root and a marked nonunit blinder count toward inversion,
including when the client supplies an arbitrary fixed-width value for the latter. -/
set_option maxHeartbeats 500000
namespace Foundations.RSARevealTranscriptCertificate
open SigabaNeo SigabaNeo.Lattices.Algo Turing RSATDF RSARevealInversionOutputs
abbrev W := List Bool

def hit (rp : RSA.Params) (n x : ℕ) [NeZero n] (ms : List Bool) (rs : List W) (word : W) : Prop :=
  ∃ (pre suf : List ℕ) (l r : List Bool) (a v : ℕ),
    ms=l++true::r ∧ rs=(pre++a::suf).map (toBits (2*rp.primeBits)) ∧
    word=encodeTuple [unary pre.length,toBits (2*rp.primeBits) v] ∧ pre.length=l.length ∧ suf.length=r.length ∧
    ((∃ (u z : (ZMod n)ˣ), a=(z:ZMod n).val ∧ x=(u:ZMod n).val ∧ v=((u*z : (ZMod n)ˣ):ZMod n).val) ∨
      (0<a ∧ a<n ∧ ¬a.Coprime n))

attribute [local irreducible] RSARevealSelectedRecovery.machine Machine.run in
theorem success (rp : RSA.Params) (bs : Finset ℕ) (p q x : ℕ) [NeZero (p*q)] (ms : List Bool) (rs : List W) (word : W)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q)
    (hn : 1<p*q) (hw : p*q<2^(2*rp.primeBits)) (hh : hit rp (p*q) x ms rs word) :
    ((RSARevealSelectedRecovery.machine rp bs ms).run
      (MultiTapeTM.frame word++encodeTuple (toBits (2*rp.primeBits) (p*q)::
        toBits (2*rp.primeBits) (x^rp.e%(p*q))::rs)))=PMF.pure (toBits (2*rp.primeBits) x) := by
  obtain ⟨pre,suf,l,r,a,v,rfl,rfl,rfl,hl,hr,good⟩:=hh
  rcases good with ⟨u,j,rfl,rfl,rfl⟩|⟨pos,lt,nc⟩
  · exact onUnit rp bs _ u j hn hw pre suf l r hl hr
  · exact onNonunit rp bs p q x a v ha hg hb hpq hx pos lt nc pre suf l r hl hr

end Foundations.RSARevealTranscriptCertificate
