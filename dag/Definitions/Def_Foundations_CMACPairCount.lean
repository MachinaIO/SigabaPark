import Definitions.Def_Foundations_CMACIdealAddresses
import Definitions.Def_Foundations_RandomPrefixRisk

/-! A finite, parameter-specific CMAC bound obtained by counting bad seed values for each pair of raw messages, including the seed query. -/
namespace Foundations.CMACPairCount
open Cslib SigabaNeo Crypto EncodedPRF PrefixCBCExpansion HashComposeTrace CMACSeedTranscript
open CMACIdealAddresses (Input addresses clash)
def loc {n T : ℕ} (hn : 0<n) (r : List Bool) (k : Block n) :=
  address (CMACNormalizedGame.seed n (T/n)) (CMACNormalizedGame.code (T:=T) hn r) k

noncomputable def fibres {n T : ℕ} (hn : 0<n) (r : List Bool) (x y : Input T) : ℕ := by
  classical
  exact (Finset.univ.filter fun k : Block n => CMACPrefixLoss.rel (loc hn r k x) (loc hn r k y)).card
noncomputable def peak {n : ℕ} (T : ℕ) (hn : 0<n) (r : List Bool) :=
  (Finset.univ : Finset (Input T × Input T)).sup fun p => if p.1=p.2 then 0 else fibres hn r p.1 p.2
def bad {n T : ℕ} (hn : 0<n) (r : List Bool) (v : View (Input T) (Block n)) :=
  RandomPrefixGuard.Bad (fun x y => CMACPrefixLoss.rel (loc hn r (seedOf 0 v) x) (loc hn r (seedOf 0 v) y))
    (v.2.map Prod.fst)

theorem risk {n T : ℕ} (hn : 0<n) (r : List Bool) (a : Tree (Relay.WordLe T) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let I := (Probability.PMF.uniformOfFintype (Input T → Block n)).map (fun f => record f (trial a))
    prob I (bad hn r)≤((Q+1).choose 2 : ℝ)*((peak T hn r:ℝ)/2^n) := by
  classical
  intro I
  let S := Probability.PMF.uniformOfFintype (Block n)
  let D := Probability.PMF.uniformOfFintype (Input T → Block n)
  let δ := (peak T hn r:ℝ)/2^n
  have pt (x y : Input T) (ne : x≠y) : prob S (fun k => CMACPrefixLoss.rel (loc hn r k x) (loc hn r k y))≤δ := by
    have ub := Finset.le_sup (f:=fun p : Input T × Input T => if p.1=p.2 then 0 else fibres hn r p.1 p.2) (Finset.mem_univ (x,y))
    simp only [if_neg ne] at ub
    unfold prob S δ
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    simp only [Set.toFinset_setOf,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast ub
  have point (f : Input T → Block n) :
      prob S (fun s => bad hn r (record (Function.update f none s) (trial a)))≤
        ((Q+1).choose 2:ℝ)*δ := by
    let xs := none::(transcript (f ∘ some) a).2.map some
    have h := RandomPrefixRisk.list_bound S (loc (T:=T) hn r) CMACPrefixLoss.rel (fun _ _ h => h.symm)
      δ (by dsimp [δ];positivity) pt xs
    have he (s : Block n) : Function.update f none s ∘ some = f ∘ some := by funext x;simp [Function.comp_def]
    have path (s : Block n) : (record (Function.update f none s) (trial a)).2.map Prod.fst=xs := by
      refine (congrArg Prod.snd (erases (Function.update f none s) (trial a))).trans ?_
      change none::(transcript _ (forward some a)).2=_
      rw [forward_trace,he]
    simp only [bad,path,seed_read,Function.update_self]
    apply h.trans
    gcongr
    simpa [xs] using limit (f ∘ some)
  have up := Probability.PMF.uniformOfFintype_update (γ:=Block n) (none : Input T)
  unfold prob I
  have mix : (S.bind fun s => D.map (fun f => Function.update f none s)) =
      D.bind (fun f => S.map (fun s => Function.update f none s)) := by
    simp only [←PMF.bind_pure_comp]
    exact PMF.bind_comm ..
  rw [PMF.toOuterMeasure_map_apply,←up,mix]
  apply (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mp
  apply Probability.PMF.toOuterMeasure_bind_le
  intro f
  change ((S.map fun s => Function.update f none s).toOuterMeasure _)≤_
  rw [PMF.toOuterMeasure_map_apply]
  exact (ENNReal.le_ofReal_iff_toReal_le (Probability.PMF.toOuterMeasure_ne_top _ _) (by positivity)).mpr (point f)

theorem smoothing {n T : ℕ} (hn : 0<n) (r : List Bool) (a : Tree (Relay.WordLe T) (Block n)) (Q : ℕ)
    (limit : ∀ f,(transcript f a).2.length≤Q) :
    let U := Probability.PMF.uniformOfFintype (Block n → Block n)
    let V := Probability.PMF.uniformOfFintype (Relay.WordLe T → Block n)
    |prob U (fun g => (transcript (fun q => PRF.wordFun n
      (CMACCallerCorrect.tag n hn r (CBCFixedInputs.raw g) q.val n)) a).1=true)-
      prob V (fun f => (transcript f a).1=true)| ≤
      ((Q+1:ℕ):ℝ)^2*((T/n+1:ℕ):ℝ)^2/(2*2^n) + 3*((Q+1).choose 2:ℝ)*((peak T hn r:ℝ)/2^n) := by
  classical
  intro U V
  let I := (Probability.PMF.uniformOfFintype (Input T → Block n)).map (fun f => record f (trial a))
  have hp : prob I (fun v => RandomPrefixGuard.Bad CMACPrefixLoss.rel (addresses hn r v))≤prob I (bad hn r) := by
    apply Signature.prob_mono;intro v
    rintro ⟨_,hx,_,hy,ne,rel⟩
    unfold addresses at hx hy
    obtain ⟨x,hx1,rfl⟩ := List.mem_map.mp hx
    obtain ⟨y,hy1,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,hx1,y,hy1,fun h => ne (congrArg _ h),rel⟩
  have hc : prob I (clash hn r)≤prob I (bad hn r) := by
    apply Signature.prob_mono;intro v h
    unfold clash Set.InjOn at h
    push_neg at h
    obtain ⟨x,hx,y,hy,e,ne⟩ := h
    exact ⟨x,List.mem_toFinset.mp hx,y,List.mem_toFinset.mp hy,ne,Or.inl (by unfold loc;rw [e])⟩
  have h := CMACIdealAddresses.bound hn r a Q limit
  dsimp only at h
  have hb := risk hn r a Q limit
  change prob I _≤_ at hb
  change |_ - _|≤_+prob I _+2*prob I _ at h
  linarith
end Foundations.CMACPairCount
