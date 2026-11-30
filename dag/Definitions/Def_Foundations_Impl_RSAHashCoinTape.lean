import Definitions.Def_Foundations_Impl_RSAHashPublicSampler
import Definitions.Def_Foundations_RSATDF_GenLaw

namespace Foundations.RSAHashBridge
open SigabaNeo Cslib RSATDF Lattices.Algo

def scan (W n : ℕ) : ℕ → List Bool → ℕ
  | 0, _ => 1
  | T+1,r =>
    let x := val (r.take W)
    if x<n ∧ n.Coprime x then x else scan W n T (r.drop W)

private theorem scan_eq (W n : ℕ) : ∀ T r, scan W n T r =
    (MachineLemmas.firstGood W val (units n) T r).getD 1
  | 0,_ => rfl
  | T+1,r => by
    simp only [scan,MachineLemmas.firstGood,units,Finset.mem_filter,Finset.mem_range]
    split <;> simp_all [scan_eq W n T,units]

theorem unitLoop_word (W n T : ℕ) : (BitString.uniformList (W*T)).map (scan W n T) = unitLoop W n T := by
  rw [unitLoop,← MachineLemmas.uniformBelow_two_pow,← MachineLemmas.map_firstGood,PMF.map_comp]
  congr 1
  funext r
  exact scan_eq W n T r

def pairCoins (rp : RSA.Params) (T : ℕ) := (rp.primeBits-1)*T + (rp.primeBits-1)*T
def totalCoins (rp : RSA.Params) (T : ℕ) := pairCoins rp T + 2*rp.primeBits*T

def modulusFrom (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) (r : List Bool) :=
  modOf (Gen.pair2 rp.primeBits rp.e T fb (r.take ((rp.primeBits-1)*T)) (r.drop ((rp.primeBits-1)*T)))

def publicFrom (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) (r : List Bool) : ℕ × ℕ :=
  let n := modulusFrom rp T fb (r.take (pairCoins rp T))
  (n,scan (2*rp.primeBits) n T (r.drop (pairCoins rp T)))

theorem coin_law (rp : RSA.Params) (T : ℕ) (fb : ℕ × ℕ) :
    (BitString.uniformList (totalCoins rp T)).map (publicFrom rp T fb) = publicSampler rp T fb := by
  rw [← PMF.bind_pure_comp]
  unfold totalCoins publicFrom
  simp only [Function.comp_apply,Function.comp_def]
  rw [BitString.uniformList_bind_split (pairCoins rp T) (2*rp.primeBits*T)
    (fun a b => let n := modulusFrom rp T fb a; PMF.pure (n,scan (2*rp.primeBits) n T b))]
  rw [publicSampler,Gen.Cfg.pairSampler_eq,PMF.bind_map]
  congr 1
  funext a
  simp only [Function.comp_apply]
  rw [← unitLoop_word,PMF.map_comp,← PMF.bind_pure_comp]
  rfl

end Foundations.RSAHashBridge
