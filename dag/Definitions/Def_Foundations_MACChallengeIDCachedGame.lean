import Definitions.Def_Foundations_MACChallengeIDCachedMachine
import Definitions.Def_Foundations_MACChallengeIDReachableStorage

/-! # Cached adapter inside the actual verification-query MAC experiment -/
namespace Foundations.MACChallengeIDCachedGame
open SigabaNeo Cslib
open SigChallengeIDControlPorts (W)
open VerificationDenyTape (pair)
open MACChallengeIDCachedMachine (machine oracle)
open MACChallengeIDOraclePackets (mode)

theorem sign_length (p : MAC.Params) (J : Impl MAC.sig) (k c : W) (s : VerificationReplay.Signed × Bool) :
    ∀ r∈(MAC.vqOracle p J k (0,c) s).support,r.1.length≤(J.machine MAC.Alg.sign).time := by
  intro r hr
  simp only [MAC.vqOracle,MAC.signOp,ite_true] at hr
  split at hr
  · obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact SigChallengeIDSigningRelay.mac_len p J k c z hz
  · have e : r=([],s) := by simpa using hr
    simp [e]

def cutoff (p : ID.Params) (keyLen B : ℕ) := B-(2*((ID.paramsWord p).length+keyLen)+2)

theorem canonical (p : ID.Params) (keyLen B : ℕ) (c z : W) (s : VerificationReplay.Signed) :
    mode (cutoff p keyLen B) (pair (c,z)) s.reverse =
      if MACChallengeIDVerificationPort.fits p keyLen B c z then
        if (c,z)∈s then some true else none else some false := by
  have mem : pair (c,z)∈s.reverse.map pair ↔ (c,z)∈s := by
    rw [List.mem_map]
    constructor
    · rintro ⟨⟨a,b⟩,hin,e⟩
      have hh := encodeTuple_injective e
      change [a,b]=[c,z] at hh
      simp only [List.cons.injEq,and_true] at hh
      simpa [←hh.1,←hh.2] using hin
    · intro hin
      exact ⟨(c,z),by simpa using hin,rfl⟩
  have cap : (pair (c,z)).length≤cutoff p keyLen B ↔
      2*((ID.paramsWord p).length+keyLen+c.length+z.length)+4≤B := by
    simp [pair,PRFMAC.length_two,cutoff];omega
  unfold mode
  simp only [cap,mem]
  simp [MACChallengeIDVerificationPort.fits]

theorem experiment (p : MAC.Params) (J : Impl MAC.sig) (A : Machine 2) (cut : ℕ) :
    MAC.vqExp p J (machine A (J.machine MAC.Alg.sign).time cut) =
      (uniformWord p.keyLen).bind fun k =>
        (A.runWith (oracle (MAC.vqOracle p J k) cut) (MAC.paramsWord p) ([],[],false)).map fun r => r.2.2.2 := by
  unfold MAC.vqExp
  congr 1
  funext k
  rw [MACChallengeIDCachedMachine.run _ _ _ _ (sign_length p J k),PMF.map_comp]
  rfl

end Foundations.MACChallengeIDCachedGame
