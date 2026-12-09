import Definitions.Def_Foundations_GaloisOnlineCanonical

/-! Physical PRP cost for adaptive encryption and terminal tag evaluation on the same hidden hash key. -/
namespace Foundations.GaloisObserverCost
open SigabaNeo Cslib Probability.PMF GaloisBlockQueries
open GaloisRuntimeStream (W)
open GaloisBlockIntegrity (params keyed round permutations)
open SealedTagWideSecurity (guarded)
open GaloisOnlineSecurity (host)
noncomputable def view (B L t : ℕ) (A : Machine 2) (x : W) (g : Bits → Bits) :=
  let a := GaloisOnlinePorts.params B L t (GaloisOnlinePorts.runSource A x).time
  let f := SealedTagWideSecurity.guarded g
  A.runWith (GaloisOnlinePorts.oracle a f ((f GaloisReservedFetch.zero).take 128)) x ()
theorem experiments (s k B L t : ℕ) (I : Impl BlockCipher.sig) (hc : BlockCipher.Correct (params s k) I)
    (A : Machine 2) (x : W) :
    let p := params s k
    let M := GaloisOnlinePorts.machine B L t A x
    let game := view B L t A x
    BlockCipher.bcExp p (BlockCipher.realPerm p I) M=(keyed s k I).bind game ∧
    BlockCipher.bcExp p (BlockCipher.idealPerm p) M=permutations.bind game := by
  intro p M game
  constructor
  · simp only [p,M,BlockCipher.bcExp,BlockCipher.realPerm,keyed,uniformWord,BitString.uniformList,PMF.bind_map,Function.comp_def]
    apply congrArg (PMF.bind _)
    funext key
    change BitString k at key
    change (GaloisOnlinePorts.machine B L t A x).runWith (PRF.evalOracle 128 (BlockCipher.enc (params s k) I (PRF.funWord key))) _ ()=_
    rw [host s k I hc key,GaloisOnlinePorts.adaptive] <;> rfl
  · change BlockCipher.bcExp (params s k) (BlockCipher.idealPerm (params s k)) _=PMF.bind GaloisBlockIntegrity.permutations game
    simp only [p,M,BlockCipher.bcExp,BlockCipher.idealPerm,GaloisBlockIntegrity.permutations,PMF.bind_map,Function.comp_def,monad_bind_eq_bind,monad_pure_eq_pure,PMF.bind_bind,PMF.pure_bind]
    apply congrArg (PMF.bind _)
    funext f
    change Equiv.Perm Bits at f
    change (GaloisOnlinePorts.machine B L t A x).runWith (PRF.evalOracle 128 (BlockCipher.applyPerm f)) _ ()=_
    rw [show PRF.evalOracle 128 (BlockCipher.applyPerm f)=ParallelRuntimeVector.host (SealedTagWideSecurity.guarded (f : Bits → Bits)) from SealedTagWideSecurity.tableHost _,GaloisOnlinePorts.adaptive] <;> rfl
theorem security (s k B L t : ℕ) (I : Impl BlockCipher.sig) (hc : BlockCipher.Correct (params s k) I)
    (hs : BlockCipher.Secure (params s k) I) (A : Machine 2) (x : W) :
    let game := view B L t A x
    IndistBits s (GaloisOnlinePorts.charge B L t A x*A.cost)
      (outputsOne ((keyed s k I).bind game)) (outputsOne (permutations.bind game)) := by
  intro game
  have hb := hs (GaloisOnlinePorts.machine B L t A x)
  obtain ⟨h₀,h₁⟩ := experiments s k B L t I hc A x
  rw [h₀,h₁] at hb
  apply hb.trans
  exact_mod_cast GaloisOnlinePorts.cost B L t A x
end Foundations.GaloisObserverCost
