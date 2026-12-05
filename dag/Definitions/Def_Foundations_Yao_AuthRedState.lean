import Definitions.Def_Foundations_Yao_AuthRedInline
import Definitions.Def_Foundations_Yao_HybridSeedRead
import Definitions.Def_Foundations_Yao_HybridReduction

/-! A successful request saves its original wire encoding and the honest part
of its seed. Together these determine every off-wire inactive key. The hybrid
batch may use the rest of the seed transiently. -/
namespace Foundations.Yao.AuthRedState
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Garbling GlueP GGMHM

abbrev W := List Bool
def encode (p : Params) (κ : ℕ) : AuthRedInline.S p κ → W
  | none => []
  | some (f,x,ρ) => encodeTuple [encodeTuple [encCircuit f,x],PRF.funWord ((coinEquiv p κ).symm ρ)]

def bound (p : Params) (κ : ℕ) := 2*(2*circuitBound p+2*p.inputs+2)+2*coinCount p κ+2

theorem length_encode (p : Params) (κ : ℕ) (s : AuthRedInline.S p κ) (hs : AuthRedInline.Valid p s) :
    (encode p κ s).length ≤ bound p κ := by
  rcases s with _|⟨f,x,ρ⟩
  · simp [encode]
  · have hv := hs (f,x,ρ) rfl
    have hc := encCircuit_le f hv.1
    have hx : x.length = p.inputs := hv.2
    simp only [encode,PRFMAC.length_two,PRF.funWord_length,hx,bound]
    omega

theorem snapshot (p : Params) (ι κ : ℕ) (q seed x : W) (f : Circuit)
    (hs : seed.length = OneShotSeed.count p κ) (hq : authQuery p q = some (f,x)) :
    encode p κ (some (f,x,(OneShotSeed.decode p ι κ seed).1)) =
      encodeTuple [q,seed.take (coinCount p κ)] := by
  obtain ⟨_,_,rfl⟩ := (AuthRedQuery.canonical ..).mp hq
  have hc : coinCount p κ ≤ seed.length := by rw [hs]; unfold OneShotSeed.count; omega
  have hl : (seed.take (coinCount p κ)).length = coinCount p κ := by simp [List.length_take,Nat.min_eq_left hc]
  rw [encode,HybridSeedRead.honest,readCoins,Equiv.symm_apply_apply]
  rw [show PRF.funWord (PRF.wordFun (coinCount p κ) (seed.take (coinCount p κ))) = _ from
    hl ▸ PRF.funWord_wordFun (seed.take (coinCount p κ))]

def core (c T : ℕ) : Prog 42 := mvL 3 2 c ⨾ frmL 41 (max T c) [1,3]
noncomputable def machine (p : Params) (κ T : ℕ) := parseM [1,2] (core (coinCount p κ) T) (T+1) (4*T+2)

theorem cert (c T : ℕ) : (core c T).LoopFree ∧ (core c T).CoinFree :=
  ⟨⟨lf_mvL ..,lf_frmL ..⟩,SchnorrM.SchnorrImpl.cf_seq (cf_mvL ..) (cf_frmL ..)⟩

theorem run (p : Params) (κ T : ℕ) (q seed : W) (hq : q.length ≤ T) (hs : seed.length ≤ T) :
    (machine p κ T).run (encodeTuple [q,seed]) = PMF.pure (encodeTuple [q,seed.take (coinCount p κ)]) := by
  let c := coinCount p κ
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (cert ..).1 (cert ..).2 _ _ _ rfl
    (by intro w hw; simp at hw;rcases hw with rfl|rfl <;> omega) (by rw [PRFMAC.length_two];omega)]
  let u := ld ([1,2] : List (Fin 42)) [q,seed]
  let v := Function.update (Function.update u (3 : Fin 42) (seed.take c)) 2 (seed.drop c)
  have he : Prog.run (mvL 3 2 c) u = v := by simp [run_mvL (by decide : (3 : Fin 42) ≠ 2),v,u,ld,updApp]
  change PMF.pure (Prog.run (core c T) u 41) = _
  rw [core,run_seq,he,run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl <;> simp [v,u,ld,updApp] <;> omega)]
  simp [v,u,ld,updApp,c]

theorem cost (p : Params) (κ T : ℕ) : let c := coinCount p κ
    (machine p κ T).cost ≤ KM*((4*T+2)+2*(8*(T+1)+2)+((2*c+1)+(2*(5*max T c+2)+1))+2)^2 := by
  simpa only [machine,core,pcount,pcount_mvL,pcount_frmL,List.length_cons,List.length_nil] using
    cost_parseM_le [1,2] (cert (coinCount p κ) T).1 (T+1) (4*T+2)

theorem successful_reply {p : Params} {k κ ι j T : ℕ} {F : W → W → W} {G : Impl PRF.sig}
    (hc : PRFComputes (prfParams k κ ι) G F) {P : Machine}
    (hp : HybridReduction.Prepares P p k κ ι j F false T)
    (q bank seed : W) (f : Circuit) (x : W) (hq : authQuery p q = some (f,x))
    (ht : (AuthRedQuery.extend p q).length ≤ T) (hb : bank.length+1 ≤ HandlerSeed.L κ p.gates)
    (hcache : HandlerSeed.Cached ι p.gates κ bank) (hs : seed.length = OneShotSeed.count p κ) :
    (HybridReduction.successM P (G.machine PRF.Alg.eval) p k κ ι).run
      (KernelGuard.orig (AuthRedQuery.extend p q) false bank seed) =
      PMF.pure (HandlerSeed.pack ((AuthRedSeed.answer p ι κ F j bank f x seed).1,true)) := by
  have he := (AuthRedQuery.parse p q).trans hq
  have hh := HybridReduction.success hc hp (AuthRedQuery.extend p q) bank seed f x ht hb hcache hs he
  simpa [OneShotSeed.result,he,AuthRedSeed.answer] using hh

end Foundations.Yao.AuthRedState
