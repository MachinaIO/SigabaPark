import Definitions.Def_Foundations_RSARevealTypedClient
import Definitions.Def_Foundations_RSARevealAllResidues
/-! # Native RSA inversion advantage evaluated with the semantic reveal strategy
The public challenge is handled on all residues. On a unit, the finite tape
sampler and the final gcd recovery machine keep their actual laws, while the
entire adaptive client's interaction is evaluated by the typed strategy. -/
namespace Foundations.RSARevealSemanticAdvantage
open SigabaNeo SigabaNeo.Lattices.Algo Cslib Turing RSATDF RevealInversion RSARevealResidues
open scoped ENNReal
open RSARevealSampledDriver (valid accepted supportCalls)
abbrev W := List Bool
abbrev Driver (N : ℕ) := (n : ℕ) → Strategy (Fin N) (ZMod n) (ZMod n)
noncomputable def simulation {N n : ℕ} [NeZero n] (rp : RSA.Params) (bs : Finset ℕ) (b T t : ℕ) (y : ZMod n)
    (S : Strategy (Fin N) (ZMod n) (ZMod n)) (m : Fin N → Bool) :=
  let w:=2*rp.primeBits
  let ms:=List.ofFn m
  (RevocationTree.Batch.allCalls (RSARevealRetryMachine.machine w rp.e b T)
    (ms.map (RSARevealTableMachine.argWord w n y.val))).bind fun rs =>
    if []∈rs then PMF.pure [] else
      let z:=RSARevealTypedClient.residues (N:=N) (n:=n) (rs.map val)
      let out:=RSARevealStrategyWire.parseOutput w (run S (exposed rp.e y z m) (RSARevealWireTable.hidden m z) t [])
      (RSARevealSelectedRecovery.machine rp bs ms).run (MultiTapeTM.frame out++encodeTuple (toBits w n::toBits w y.val::rs))
attribute [local irreducible] Machine.run Machine.runWith RSARevealSelectedRecovery.machine RSARevealRetryMachine.machine
theorem unitLaw {N n : ℕ} [NeZero n] (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T t : ℕ) (y : ZMod n)
    (hn : 1<n) (hw : n<2^(2*rp.primeBits)) (hb : b<n)
    (S : Strategy (Fin N) (ZMod n) (ZMod n)) (m : Fin N → Bool)
    (law : RSARevealTypedClient.Implements A (2*rp.primeBits) t S) :
    RSARevealInversionLaw.experiment A rp bs b T n y.val (List.ofFn m)=simulation rp bs b T t y S m := by
  let w:=2*rp.primeBits
  let ms:=List.ofFn m
  let M:=RSARevealRetryMachine.machine w rp.e b T
  let args:=ms.map (RSARevealTableMachine.argWord w n y.val)
  unfold RSARevealInversionLaw.experiment simulation
  apply Probability.PMF.bind_congr_on_support
  intro rs hrs
  by_cases bad : []∈rs
  · simp [bad]
  · rw [if_neg bad,if_neg bad]
    obtain ⟨len,fit⟩:=supportCalls M args (valid w n) (by
      intro x hx;obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
      apply accepted w rp.e b T n _ hn hw _ hb
      cases a <;> simp [hn.le,y.val_lt] <;> omega) rs hrs
    have ok : ∀ a∈rs.map val,a<n := by
      intro a ha;obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
      exact ((fit v hv).resolve_left (fun h=>bad (h ▸ hv))).2
    dsimp only
    rw [RSARevealTypedClient.packet A w t rp.e hw.le S law m y (rs.map val) (by simpa [args,ms] using len) ok,PMF.pure_bind]

noncomputable def gain {N : ℕ} (rp : RSA.Params) (bs : Finset ℕ) (b T t : ℕ) (S : Driver N) (m : Fin N → Bool) (n x : ℕ) :=
  if hn : n=0 then (0:ℝ≥0∞) else
    letI : NeZero n:=⟨hn⟩
    if x.Coprime n then (simulation rp bs b T t ((x:ZMod n)^rp.e) (S n) m) (toBits (2*rp.primeBits) x) else 1
attribute [local irreducible] simulation RSARevealAllResidues.machine
theorem advantage {N : ℕ} (A : Machine 1) (rp : RSA.Params) (bs : Finset ℕ) (b T t : ℕ) (S : Driver N) (m : Fin N → Bool)
    (ha : RSA.Admissible rp) (hg : MRBasesNZ rp.primeBits bs) (base : ∀ a∈bs,a<2^(2*rp.primeBits))
    (keys : (RSA.primePairs rp.primeBits rp.e).Nonempty) (small : ∀ pq∈RSA.primePairs rp.primeBits rp.e,b<pq.1*pq.2)
    (client : ∀ pq∈RSA.primePairs rp.primeBits rp.e,∀ [NeZero (pq.1*pq.2)], RSARevealTypedClient.Implements A (2*rp.primeBits) t (S (pq.1*pq.2))) :
    (RSARevealAllResidues.machine A rp bs b T (List.ofFn m)).solveProb (RSA.rsaInstances rp)=
      (∑' pq,RSA.modLaw rp keys pq*RSAUnitAverage.mean (RSA.uniformBelow (pq.1*pq.2)) (gain rp bs b T t S m (pq.1*pq.2))).toReal := by
  apply RSARevealAllResidues.average _ _ _ keys
  rintro ⟨p,q⟩ hk x hx
  have sm:=small (p,q) hk
  rw [RSARevealAllResidues.point A rp bs b T p q x _ ha hg base hk hx sm]
  obtain ⟨hp,hq,_,_,hw⟩:=MachAssembly.primePairs_facts hk
  have hn : 1<p*q:=by nlinarith [hp.two_le,hq.two_le]
  haveI : NeZero (p*q):=⟨by omega⟩
  simp only [gain,dif_neg (show p*q≠0 by omega),RSARevealAllResidues.score]
  split
  · let y:=(x:ZMod (p*q))^rp.e
    have ey : y.val=x^rp.e%(p*q) := by change ((x:ZMod (p*q))^rp.e).val=_;rw [←Nat.cast_pow,ZMod.val_natCast]
    rw [←ey,unitLaw A rp bs b T t y hn hw sm (S _) m (client (p,q) hk)]
  · rfl
end Foundations.RSARevealSemanticAdvantage
