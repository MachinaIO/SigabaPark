import Definitions.Def_Foundations_CramerShoup_RedWitnessRun
import Definitions.Def_Foundations_CramerShoup_RedWitnessDriver

/-! # Exact simulation of the collision recorder under a bounded query prefix -/
namespace Foundations.CSM.WitnessClip
open SigabaNeo SigabaNeo.Tape.Prog Cslib CramerShoup ElGamalM
open WitnessRun
variable (C : Comp)

theorem answer_bound (b : Bool) (v w tag k : Word) (dq : Word → PMF Word) (bad : Word → Prop)
    (hv : v.length = C.P.width) (hw : w.length = C.P.width) (ht : tag.length = C.P.width)
    (q : Fin 2 × Word) (s : History × Bool) (y : Word × History × Bool)
    (hy : y ∈ (hybO C b v w tag k dq bad q s).support) : y.1.length ≤ nn C := by
  have hn := inspectCap_le C
  have hn' : Nb C ≤ nn C := by unfold nn; omega
  unfold hybO at hy
  split at hy
  · split at hy
    · simp at hy; subst y; simp
    · split at hy
      next μ e =>
        rw [PMF.mem_support_map_iff] at hy
        obtain ⟨a,ha,rfl⟩ := hy
        exact (encReply_bound C b v w tag k q.2 hv hw ht e a ha).trans (by omega)
      next => simp at hy; subst y; simp
  · split at hy
    · simp at hy; subst y; simp
    · rw [PMF.mem_support_map_iff] at hy
      obtain ⟨a,_,rfl⟩ := hy
      cases a with
      | nil => simp [PKE.decodeResult,PKE.encResult,nn,Nb,Sz] <;> omega
      | cons a as =>
        cases a
        · simp [PKE.decodeResult,PKE.encResult,nn,Nb,Sz] <;> omega
        · by_cases hm : PKE.IsMsg C.p as
          · have h := le_length_encFinset (show as.length ∈ C.p.msgLens from hm)
            simp [PKE.decodeResult,PKE.encResult,hm,nn,Nb,Sz]; omega
          · simp [PKE.decodeResult,PKE.encResult,hm,nn,Nb,Sz] <;> omega

theorem update_take (r : Rest) (β γ : ℕ) (o : Fin 2) (x prev : Word) :
    update C r β γ (o,x.take (inspectCap C+1)) prev = update C r β γ (o,x) prev := by
  have h : pairLen C ≤ inspectCap C+1 := by unfold pairLen inspectCap; omega
  have he : padPair C (x.take (inspectCap C+1)) = padPair C x := by
    simp [padPair,List.take_take,Nat.min_eq_left h]
  simp only [update,recordWitness,he]

def HistOK (s : History × Word) := s.1.length ≤ 1 ∧ ∀ x ∈ s.1, x.length ≤ inspectCap C

theorem exact_run (r : Rest) (β γ : ℕ) (b : Bool) (k : Word) (dq : Word → PMF Word)
    (hd : ∀ q, ciphertextBound C < q.length → dq q = PMF.pure [false]) (A : Machine 2) (x : Word) :
    A.runWith (WitnessDriver.cut C (recorder C r β γ b k dq)) x ([],[]) =
      A.runWith (recorder C r β γ b k dq) x ([],[]) := by
  symm
  refine CSKit.runWith_congr_inv (recorder C r β γ b k dq) _ (HistOK C) ?_ _ ([],[]) (by simp [HistOK])
  rintro ⟨hist,old⟩ hh ⟨o,z⟩
  have hv := length_elt (C := C) β
  have hw := length_elt (C := C) γ
  have ht : (zpOf C r β γ).length = C.P.width := length_elt _
  let G := hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C r β γ) k dq (fun _ => False)
  have hg := clipped_game_query C b _ _ _ k dq hv hw ht hd o z hist false hh.2
  constructor
  · simp only [WitnessDriver.cut,recorder,hg,update_take,PMF.map_comp,Function.comp_def,proj]
    apply Cslib.Probability.PMF.map_congr_on_support
    intro y hy
    have h := answer_bound C b _ _ _ k dq (fun _ => False) hv hw ht (o,z) (hist,false) y hy
    simp [List.take_of_length_le h]
  · intro y hy
    simp only [recorder,PMF.mem_support_map_iff] at hy
    obtain ⟨z',⟨a,ha,rfl⟩,rfl⟩ := hy
    exact history_bounded_step C b _ _ _ k dq (fun _ => False) hv hw ht (o,z) (hist,false) hh a ha

theorem witness_length (r : Rest) (β γ : ℕ) (b : Bool) (k : Word) (dq : Word → PMF Word)
    (A : Machine 2) (x : Word) (y : Word × History × Word)
    (hy : y ∈ (A.runWith (recorder C r β γ b k dq) x ([],[])).support) : y.2.2.length ≤ pairLen C := by
  refine Split.support_runWith_inv _ (fun s : History × Word => s.2.length ≤ pairLen C) ?_ _
    ([],[]) (by simp) y hy
  rintro ⟨op,q⟩ ⟨h,old⟩ ho z hz
  simp only [recorder,PMF.mem_support_map_iff] at hz
  obtain ⟨_,_,rfl⟩ := hz
  dsimp only
  unfold update recordWitness
  dsimp only
  split_ifs <;> first | exact ho | simp [padPair_length]

theorem flag_le_output (r : Rest) (β γ : ℕ) (b : Bool) (k : Word) (dq : Word → PMF Word)
    (hd : ∀ q, ciphertextBound C < q.length → dq q = PMF.pure [false]) (hβ : β < C.P.q) (hγ : γ < C.P.q)
    (hdom : ∀ a b : ℕ, a < C.P.q → b < C.P.q → TCRHash.IsMsg C.pH (encodeTuple [C.P.elt a,C.P.elt b]))
    (A : Machine 2) (x : Word) :
    (A.runWith (hybO C b (C.P.elt β) (C.P.elt γ) (zpOf C r β γ) k dq (badColl C 0 r β γ)) x ([],false)).toOuterMeasure flag ≤
      ((WitnessDriver.core C A).runWith
        (WitnessDriver.coreOracle (recorder C r β γ b k dq) (fun s => s.2.take (pairLen C))) x ([],[])).toOuterMeasure
        {y | WinningWitness C r.s (target C β γ) y.1} := by
  rw [WitnessDriver.run_core _ _ _ (by intro s; simp) _ _ _,exact_run C r β γ b k dq hd A x,
    PMF.toOuterMeasure_map_apply]
  apply (flag_le_witness C r β γ b k dq hβ hγ hdom A x).trans
  apply PMF.toOuterMeasure_mono
  rintro y ⟨h,hy⟩
  change WinningWitness C r.s (target C β γ) (List.take (pairLen C) y.2.2)
  rwa [List.take_of_length_le (witness_length C r β γ b k dq A x y hy)]

end Foundations.CSM.WitnessClip
