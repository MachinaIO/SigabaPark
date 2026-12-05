import Definitions.Def_Foundations_RSARevealInversionLaw
/-! # Successful marked transcripts in the native interactive RSA inverter
The machine consumes the unmodified client output followed by its original
modulus, challenge and retained sample table. A unit blinder cancels in the
masked preimage and a nonunit blinder supplies a factor. -/
namespace Foundations.RSARevealInversionOutputs
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo Turing RSATDF
abbrev W := List Bool
def stream (w n y a v : ℕ) (pre suf : List ℕ) :=
  MultiTapeTM.frame (encodeTuple [unary pre.length,toBits w v]) ++
    encodeTuple (toBits w n :: toBits w y :: (pre++a::suf).map (toBits w))
theorem select (rp : RSA.Params) (bs : Finset ℕ) (n y a v : ℕ) (pre suf : List ℕ) (l r : List Bool)
    (hl : pre.length=l.length) (hr : suf.length=r.length) :
    let w:=2*rp.primeBits
    (RSARevealSelectedRecovery.machine rp bs (l++true::r)).run (stream w n y a v pre suf)=
      (RSARevealRecovery.machine rp bs).M.run (encodeTuple (RSARevealRecovery.ws w a n y v)) := by
  let w:=2*rp.primeBits
  have h:=RSARevealSelectedRecovery.marked rp bs (toBits w n) (toBits w y) (toBits w v) (toBits w a)
    (pre.map (toBits w)) (suf.map (toBits w)) l r (by simpa using hl) (by simpa using hr)
    (by simp [w];rintro z (⟨i,hi,rfl⟩|rfl|⟨k,hk,rfl⟩) <;> simp)
  simpa only [RSARevealSelected.raw,List.length_map,encodeTuple_cons,List.map_append,List.map_cons,
    stream,RSARevealRecovery.ws] using h
theorem onUnit (rp : RSA.Params) (bs : Finset ℕ) {n : ℕ} [NeZero n] (y : ℕ) (x a : (ZMod n)ˣ)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) (pre suf : List ℕ) (l r : List Bool)
    (hl : pre.length=l.length) (hr : suf.length=r.length) :
    let w:=2*rp.primeBits
    (RSARevealSelectedRecovery.machine rp bs (l++true::r)).run
      (stream w n y (a:ZMod n).val ((x*a : (ZMod n)ˣ):ZMod n).val pre suf)=PMF.pure (toBits w (x:ZMod n).val) := by
  dsimp only
  rw [select _ _ _ _ _ _ _ _ _ _ hl hr,RSARevealRecovery.divide _ _ y a (x*a) hn hw,mul_div_cancel_right]
theorem onNonunit (rp : RSA.Params) (bs : Finset ℕ) (p q x a v : ℕ) (ha : RSA.Admissible rp)
    (hg : MRBasesNZ rp.primeBits bs) (hb : ∀ z∈bs,z<2^(2*rp.primeBits))
    (hpq : (p,q)∈RSA.primePairs rp.primeBits rp.e) (hx : x<p*q)
    (hpos : 0<a) (hlt : a<p*q) (nc : ¬a.Coprime (p*q)) (pre suf : List ℕ) (l r : List Bool)
    (hl : pre.length=l.length) (hr : suf.length=r.length) :
    let w:=2*rp.primeBits
    (RSARevealSelectedRecovery.machine rp bs (l++true::r)).run
      (stream w (p*q) (x^rp.e%(p*q)) a v pre suf)=PMF.pure (toBits w x) := by
  exact (select rp bs _ _ a v pre suf l r hl hr).trans (RSARevealRecovery.factor rp bs p q x a v ha hg hb hpq hx hpos hlt nc)
end Foundations.RSARevealInversionOutputs
