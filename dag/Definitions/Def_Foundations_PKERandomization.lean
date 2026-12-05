import Definitions.Def_Foundations_PKEComparisonMachine

/-! Boneh–Shoup §11.3.1 (p. 438). A single challenge suffices. The attacker
appends a fixed message to the public-key input, encrypts it on its own tapes,
and outputs one exactly when its reference equals the oracle response. -/
namespace Foundations.PKE.Randomization
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
abbrev W := List Bool
def appendP (m : W) : Prog 42 := .prim (.copy 41 0) ⨾ NumberKit.emitW 41 (Turing.MultiTapeTM.frame m)
noncomputable def reference (p : Params) (I : Impl sig) (m : W) :=
  (GGMHM.pM (appendP m) (HybridRelay.viewCap p I)).andThenLin (HybridRelay.localEnc I)

theorem reference_law (p : Params) (I : Impl sig) (m pk sk : W) (hk : (pk,sk)∈(keyGen p I).support) :
    (reference p I m).run (view p pk) = enc p I pk m := by
  have hf : (appendP m).LoopFree := ⟨trivial,DHM.lf_emitW ..⟩
  have hc : (appendP m).CoinFree := by
    simpa [appendP,Prog.CoinFree,coinFreeB] using NumberKit.coinFree_emitW (41:Fin 42) (Turing.MultiTapeTM.frame m)
  rw [reference,Machine.run_andThenLin,GGMHM.run_pM _ hf hc _ _ (HybridRelay.view_le p I _ hk),PMF.pure_bind]
  convert HybridRelay.run_localEnc p I pk m using 2
  simp [appendP,run_seq,run_prim,Prim.apply,NumberKit.run_emitW,view,inputStore,encodeTuple_cons,
    encodeTuple_nil,List.append_assoc]

def query (m₀ m₁ : W) := encodeTuple [m₀,m₁]
noncomputable def attacker (p : Params) (I : Impl sig) (m₀ m₁ : W) :=
  ComparisonProbe.machine (reference p I m₀) (query m₀ m₁) (I.machine Alg.enc).time (HybridRelay.viewCap p I)

theorem game (p : Params) (I : Impl sig) {m₀ m₁ : W} (hc : Correct p I)
    (hd : (I.machine Alg.enc).Deterministic) (h₀ : IsMsg p m₀) (h₁ : IsMsg p m₁)
    (hlen : m₀.length=m₁.length) (hne : m₀≠m₁) (b : Bool) :
    oneChannelExp p I (ssOracle p I) false b (attacker p I m₀ m₁) = PMF.pure ([!b],true) := by
  unfold oneChannelExp
  rw [← PMF.bind_const (keyGen p I) (PMF.pure ([!b],true))]
  apply Probability.PMF.bind_congr_on_support
  intro keys hk
  rw [attacker,ComparisonProbe.run_machine _ _ _ _ _ (HybridRelay.view_le p I _ hk),
    reference_law p I m₀ keys.1 keys.2 hk]
  obtain ⟨w,hw⟩ := ElGamalM.run_pure_of_det _ hd (encodeTuple [paramsWord p,keys.1,m₀])
  have hp : ∃ c, enc p I keys.1 m₀ = PMF.pure c := by
    unfold enc; rw [Glue.out1_eq_map _ _ rfl,hw,PMF.pure_map]; exact ⟨_,rfl⟩
  obtain ⟨c,hc'⟩ := hp
  have hcm : c∈(enc p I keys.1 m₀).support := by simp [hc']
  have ha : decodeArgs 2 (query m₀ m₁) = some [m₀,m₁] := CPACipher.decodeArgs_encodeTuple [m₀,m₁]
  have hct (m z : W) (h : z ∈ (enc p I keys.1 m).support) :
      z.take (I.machine Alg.enc).time = z := List.take_of_length_le (ElGamalR.length_out1_le I Alg.enc _ _ _ h)
  cases b
  · simp [ssOracle,encAnswer,ha,h₀,h₁,hlen,hc',hct _ _ hcm,PMF.pure_bind,PMF.pure_map]
  · simp only [ssOracle, Bool.false_eq_true, ↓reduceIte,encAnswer,ha,h₀,h₁,hlen,and_self,
      hc',PMF.pure_bind,PMF.map_comp,Function.comp_def]
    apply Glue.map_eq_pure_of_support
    intro d hd'
    have hne' : c≠d := fun e => PublicComparison.separate p I hc hk h₀ h₁ hne hcm (e ▸ hd')
    simp [hct _ _ hd',hne']

theorem threshold (p : Params) (I : Impl sig) {m₀ m₁ : W} (hc : Correct p I)
    (hd : (I.machine Alg.enc).Deterministic) (h₀ : IsMsg p m₀) (h₁ : IsMsg p m₁)
    (hlen : m₀.length=m₁.length) (hne : m₀≠m₁) (hs : SemanticallySecure p I) :
    2^p.secBits ≤ (attacker p I m₀ m₁).cost := by
  have h := hs (attacker p I m₀ m₁)
  rw [game p I hc hd h₀ h₁ hlen hne false,game p I hc hd h₀ h₁ hlen hne true] at h
  simp [IndistBits,outputsOne,prob,PMF.toOuterMeasure_pure_apply] at h
  exact_mod_cast h

end Foundations.PKE.Randomization
