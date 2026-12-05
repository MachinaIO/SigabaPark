import Definitions.Def_Foundations_StreamCipher_Handler
import Definitions.Def_Foundations_HashAuthOneQuery

/-! # Unconditional one-time security in the Foundations MAC game
The oracle answers the first valid signing query and records its message and tag.
Subsequent queries return the empty word. The final check is MAC.forgeryWins, including
strong freshness and malformed-output rejection. The computational bound holds for
every clocked oracle machine, regardless of its running time.
-/
namespace Foundations.HashAuthGame
open SigabaNeo Cslib HashAuthOneQuery
open HashAuthMachine (params impl laws)
abbrev Msg := HashPrediction.Msg

noncomputable def value (p : UHF.BoundParams) (I : Impl UHF.sig) (k m : W) : W :=
  (CarterWegmanPoly.hash_pure I (UHF.boundParamsWord p) k m).choose

theorem hash_law (p : UHF.BoundParams) (I : Impl UHF.sig) (k m : W) :
    UHF.hash I (UHF.boundParamsWord p) k m = PMF.pure (value p I k m) :=
  (CarterWegmanPoly.hash_pure I _ k m).choose_spec

theorem value_length (p : UHF.BoundParams) (I : Impl UHF.sig) (k m : W) :
    (value p I k m).length ≤ (I.machine UHF.Alg.hash).time := by
  have h : value p I k m ∈ (UHF.hash I (UHF.boundParamsWord p) k m).support := by
    simp [hash_law]
  rw [UHF.hash,Glue.out1_eq_map _ _ rfl,PMF.support_map] at h
  obtain ⟨u,hu,eq⟩ := h
  rw [← eq]
  exact (ElGamalM.length_dec1_le _).trans (ElGamalM.length_le_time_of_mem _ _ _ hu)

noncomputable def oneOracle (p : MAC.Params) (J : Impl MAC.sig) (k : W) (q : Q) (s : Seen) :
    PMF (W × Seen) :=
  if s.isNone && decide (MAC.IsMsg p q.2) then
    (MAC.sign p J k q.2).map fun t => (t, some (q.2,t))
  else PMF.pure ([],s)

/-- The first valid query consumes the one signing slot. -/
noncomputable def game (p : MAC.Params) (J : Impl MAC.sig) (A : Machine 1) : PMF Bool :=
  (uniformWord p.keyLen).bind fun k =>
    (A.runWith (oneOracle p J k) (MAC.paramsWord p) none).bind fun z =>
      MAC.forgeryWins p J k z.2.toList z.1

def validCandidate (p : UHF.BoundParams) (w : W) (v : Msg p.msgLens × W) : Prop :=
  encodeTuple [v.1.val,v.2] = w

open Classical in
noncomputable def candidate (p : UHF.BoundParams) (w : W) : Option (Msg p.msgLens × W) :=
  if h : ∃ v, validCandidate p w v then some h.choose else none

theorem candidate_enc (p : UHF.BoundParams) (w : W) (v : Msg p.msgLens × W)
    (hv : candidate p w = some v) : encodeTuple [v.1.val,v.2] = w := by
  unfold candidate at hv
  split at hv
  next h => cases Option.some.inj hv; exact h.choose_spec
  next => contradiction

noncomputable def wins (p : UHF.BoundParams) (r : W → W) (z : W × Seen) : Bool :=
  match candidate p z.1 with
  | none => false
  | some v => decide ((v.1.val,v.2) ∉ z.2.toList ∧ r v.1.val = v.2)

theorem verify_law (bits : ℕ) (p : UHF.BoundParams) (I : Impl UHF.sig) (k : W)
    (hk : k.length = p.keyLen) (z : W × Seen) :
    MAC.forgeryWins (params bits p) (impl bits p I) k z.2.toList z.1 =
      PMF.pure (wins p (value p I k) z) := by
  classical
  unfold wins
  cases hc : candidate p z.1 with
  | some v =>
    rw [← candidate_enc p z.1 v hc]
    simp only [MAC.forgeryWins, StreamCipher.Handler.decodeArgs_two]
    by_cases fresh : (v.1.val,v.2) ∉ z.2.toList
    · have hv : MAC.IsMsg (params bits p) v.1.val ∧ (v.1.val,v.2) ∉ z.2.toList := ⟨v.1.property,fresh⟩
      simp [hv,fresh,(laws bits p I k v.1.val hk v.1.property).2,hash_law]
    · have eq : z.2 = some (v.1.val,v.2) := by simpa using fresh
      simp [eq]
  | none =>
    have hn : ¬ ∃ v, validCandidate p z.1 v := by
      unfold candidate at hc; split at hc <;> simp_all
    unfold MAC.forgeryWins
    split
    next a t hd =>
      have bad : ¬ MAC.IsMsg (params bits p) a := by
        intro h
        exact hn ⟨(⟨a,h⟩,t), StreamCipher.Handler.decodeArgs_eq_some hd⟩
      simp [bad]
    next => rfl

theorem joint (bits : ℕ) (p : UHF.BoundParams) (I : Impl UHF.sig) (A : Machine 1) :
    ∃ D : PMF (Plan p.msgLens), game (params bits p) (impl bits p I) A =
      D.bind fun s => (uniformWord p.keyLen).map fun k =>
        wins p (value p I k) (evaluate (value p I k) s) := by
  let M := A.machine.runOracle A.time (MAC.paramsWord (params bits p))
  obtain ⟨D,hD⟩ := factor p.msgLens (I.machine UHF.Alg.hash).time M
  refine ⟨D,?_⟩
  unfold game
  simp_rw [← PMF.bind_pure_comp]
  rw [PMF.bind_comm D (uniformWord p.keyLen)]
  apply Probability.PMF.bind_congr_on_support
  intro k hk
  have hlen : k.length = p.keyLen := by
    rw [uniformWord, Cslib.BitString.uniformList, PMF.support_map] at hk
    obtain ⟨u, -, rfl⟩ := hk
    rw [List.length_ofFn]; rfl
  let r := value p I k
  have eq : oneOracle (params bits p) (impl bits p I) k = oracle p.msgLens r := by
    funext q s
    unfold oneOracle oracle
    by_cases hv : UHF.IsMsg p.msgLens q.2
    · have hm : MAC.IsMsg (params bits p) q.2 := hv
      simp [hm,hv,(laws bits p I k q.2 hlen hv).1,hash_law,r]
    · have hm : ¬MAC.IsMsg (params bits p) q.2 := hv
      simp [hm,hv]
  rw [Machine.runWith,eq,hD r (fun m _ => value_length p I k m),PMF.bind_map]
  apply congrArg (PMF.bind D)
  funext s
  exact verify_law bits p I k hlen _

/-- Decoded valid guesses may replace malformed ones when upper bounding success. -/
noncomputable def normalize (p : UHF.BoundParams) [Nonempty (Msg p.msgLens)]
    (s : Plan p.msgLens) : HashPrediction.Strategy p :=
  (s.1,fun t => (candidate p (s.2 t)).getD (Classical.choice inferInstance,[]))

def test (p : UHF.BoundParams) (r : W → W) (s : HashPrediction.Strategy p) : Bool :=
  match s.1 with
  | none => decide (r (s.2 []).1.val = (s.2 []).2)
  | some m => let t := r m.val
              decide ((m.val,t) ≠ ((s.2 t).1.val,(s.2 t).2) ∧ r (s.2 t).1.val = (s.2 t).2)

theorem normalized (p : UHF.BoundParams) [Nonempty (Msg p.msgLens)] (r : W → W)
    (s : Plan p.msgLens) : wins p r (evaluate r s) = true → test p r (normalize p s) = true := by
  obtain ⟨q,f⟩ := s
  cases q with
  | none =>
    simp only [wins,evaluate,normalize,test]
    by_cases h : (candidate p (f [])).isSome
    · obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp h
      simp [h]
    · have hn : candidate p (f []) = none := by simpa using h
      simp [hn]
  | some m =>
    simp only [wins,evaluate,normalize,test]
    by_cases hh : (candidate p (f (r m.val))).isSome
    case neg =>
      have hn : candidate p (f (r m.val)) = none := by simpa using hh
      simp [hn]
    obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp hh
    simp only [h,Option.getD_some, decide_eq_true_eq,Option.toList_some,List.mem_singleton]
    rintro ⟨hne,ht⟩
    exact ⟨Ne.symm hne,ht⟩
theorem test_law (p : UHF.BoundParams) (I : Impl UHF.sig) (s : HashPrediction.Strategy p) :
    HashPrediction.forge p I s = (uniformWord p.keyLen).map (fun k => test p (value p I k) s) := by
  unfold HashPrediction.forge
  rw [← PMF.bind_pure_comp]
  apply congrArg (PMF.bind _)
  funext k
  cases h : s.1 <;> simp [h,test,hash_law]

theorem correct (bits : ℕ) (p : UHF.BoundParams) (I : Impl UHF.sig) :
    MAC.Correct (params bits p) (impl bits p I) := by
  intro k m hk hm
  obtain ⟨hs,hv⟩ := laws bits p I k m hk hm
  unfold MAC.honestLaw
  rw [hs,hash_law, PMF.pure_bind,hv,hash_law,PMF.pure_map]
  simp

theorem bound (bits : ℕ) (p : UHF.BoundParams) (I : Impl UHF.sig)
    (h : UHF.EpsPUF p I) (he : 0 ≤ p.eps) (hm : Nontrivial (Msg p.msgLens))
    (A : Machine 1) :
    prob (game (params bits p) (impl bits p I) A) (· = true) ≤ (p.eps : ℝ) := by
  classical
  obtain ⟨D,hD⟩ := joint bits p I A
  rw [hD]
  apply HashPrediction.mix_le _ _ _ (by exact_mod_cast he)
  intro s
  let f := normalize p s
  have mono := Probability.PMF.map_true_mono (uniformWord p.keyLen)
    (fun k _ => normalized p (value p I k) s)
  have le : prob ((uniformWord p.keyLen).map
      (fun k => wins p (value p I k) (evaluate (value p I k) s))) (· = true) ≤
      prob (HashPrediction.forge p I f) (· = true) := by
    rw [test_law, CarterWegman.prob_true,CarterWegman.prob_true]
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) mono
  apply le.trans
  generalize f = st
  obtain ⟨q,f⟩ := st
  cases q with
  | none =>
    obtain ⟨m, hm⟩ := exists_ne (f []).1
    have hn : (f []).1.val ≠ m.val := fun e => hm (Subtype.ext e.symm)
    apply le_trans (le_of_eq _) (h m.val m.property (fun _ => ((f []).1.val, (f []).2)))
    congr 1
    unfold HashPrediction.forge UHF.pufLaw
    apply congrArg (PMF.bind _)
    funext k
    obtain ⟨y, hy⟩ := CarterWegmanPoly.hash_pure I (UHF.boundParamsWord p) k m.val
    simp [hy, hn, (f []).1.property]
  | some m =>
    apply le_trans (le_of_eq _) (h m.val m.property (fun t => ((f t).1.val, (f t).2)))
    congr 1
    unfold HashPrediction.forge UHF.pufLaw
    apply congrArg (PMF.bind _)
    funext k
    obtain ⟨y, hy⟩ := CarterWegmanPoly.hash_pure I (UHF.boundParamsWord p) k m.val
    simp only [hy, PMF.pure_bind]
    by_cases e : (f y).1.val = m.val
    · simp [e, hy]
    · have e' := Ne.symm e
      simp [e, e', (f y).1.property]

end Foundations.HashAuthGame
