import Definitions.Def_Foundations_SealedTagHiddenTags

/-! Convert a fresh ciphertext at the first occurrence of a selected IV to
an actual fresh one-time MAC pair. The uniqueness invariant includes the
signing history seen by the MAC challenger. -/
namespace Foundations.SealedTagRepeated
open SigabaNeo Cslib SealedTagOneSignature

def Good (j : ℕ) (s : History) : Prop :=
  (s.length≤j → signed s=[]) ∧
  ∀ r∈s, ∀ m t pad, r.kept=some ((m,t),pad) →
    signed s=[(m,t)] ∧ r.payload=OTP.xorWord (m++t) pad

theorem cons (j : ℕ) (s : History) (h : Good j s) (m t iv pad : W) :
    Good j (record (decide (s.length=j)) m t iv pad::s) := by
  obtain ⟨empty,old⟩ := h
  by_cases hj : s.length=j
  · simp only [hj,decide_true]
    have hs := empty hj.le
    constructor
    · intro too
      simp [hj] at too
    · intro r hr m' t' pad' hk
      rcases List.mem_cons.mp hr with rfl|hr
      · simp [record] at hk
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := hk
        exact ⟨by rw [history,hs];rfl,rfl⟩
      · have H := (old r hr m' t' pad' hk).1
        rw [hs] at H
        contradiction
  · simp only [hj,decide_false]
    constructor
    · intro le
      rw [history,if_neg (by decide),List.append_nil]
      exact empty (by have hlen : s.length+1≤j := le;omega)
    · intro r hr m' t' pad' hk
      rcases List.mem_cons.mp hr with rfl|hr
      · simp [record] at hk
      · simpa only [history,Bool.false_eq_true,ite_false,List.append_nil] using old r hr m' t' pad' hk

theorem preserved (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ) (q : Fin 1 × W) (s : History)
    (hs : Good j s) (w : W) (s' : History) (h : (w,s')∈(localOracle p I k v n t j false q s).support) :
    Good j s' := by
  unfold localOracle at h
  split at h
  · rw [PMF.mem_support_bind_iff] at h
    obtain ⟨z,_,h⟩ := h
    rw [PMF.mem_support_map_iff] at h
    obtain ⟨tag,_,e⟩ := h
    cases e
    exact cons j s hs .. 
  · rw [PMF.mem_support_pure_iff] at h
    cases h
    exact hs

noncomputable def verify (p : MAC.Params) (I : Impl MAC.sig) (k : W) (n t : ℕ) (w : W) (s : History) : PMF Bool :=
  match decodeArgs 2 w with
  | some [iv,u] =>
    if w ∈ s.map wire ∨ u.length<t ∨ n<u.length then PMF.pure false else
    match s.reverse.find? (fun r => r.iv==iv) with
    | some r => match r.kept with
      | some (_,pad) =>
        let z := SealedTagExtraction.candidate t u pad
        if MAC.IsMsg p z.1 then MAC.accepts p I k z.1 z.2 else PMF.pure false
      | none => PMF.pure false
    | none => PMF.pure false
  | _ => PMF.pure false

theorem emptyCandidate (p : MAC.Params) (I : Impl MAC.sig) (k : W) (s : History) :
    MAC.forgeryWins p I k (signed s) [] = PMF.pure false := by
  have hn : decodeArgs 2 [] = none := by
    cases h : decodeArgs 2 [] with
    | none => rfl
    | some xs =>
      obtain ⟨hl,he⟩ := EtM.decodeArgs_some h
      have e := congrArg List.length he
      simp [GGM.length_encodeTuple',hl] at e
  simp [MAC.forgeryWins,hn]

theorem exact_check (p : MAC.Params) (I : Impl MAC.sig) (k : W) (n t j : ℕ) (w : W) (s : History) (hs : Good j s) :
    verify p I k n t w s = MAC.forgeryWins p I k (signed s) (candidate n t w s) := by
  unfold verify candidate
  split
  next iv u dec =>
    simp only [dec]
    by_cases bad : w∈s.map wire ∨ u.length<t ∨ n<u.length
    · simp only [bad,ite_true,emptyCandidate]
    · simp only [bad,ite_false]
      cases hf : s.reverse.find? (fun r => r.iv==iv) with
      | none => exact (emptyCandidate ..).symm
      | some row =>
        simp only
        cases hk : row.kept with
        | none => exact (emptyCandidate ..).symm
        | some val =>
          obtain ⟨⟨m,tag⟩,pad⟩ := val
          have hr := List.mem_reverse.mp (List.mem_of_find?_eq_some hf)
          obtain ⟨hh,eq⟩ := hs.2 _ hr m tag pad hk
          have ivEq : row.iv=iv := by simpa using List.find?_some hf
          have ne : u ≠ OTP.xorWord (m++tag) pad := by
            intro e
            apply bad
            apply Or.inl
            apply List.mem_map.mpr
            exact ⟨row,hr,by rw [← (EtM.decodeArgs_some dec).2];simp [wire,ivEq,eq,e]⟩
          have fresh := SealedTagExtraction.fresh m tag u pad t ne
          unfold MAC.forgeryWins
          simp only [hk,EtM.decodeArgs_pair,hh,List.mem_singleton,Prod.mk.eta,fresh,not_false_eq_true,and_true]
  next h =>
    split
    next iv u dec => exact False.elim (h iv u dec)
    next => exact (emptyCandidate ..).symm

theorem reduction (p : MAC.Params) (I : Impl MAC.sig) (k : W) (v n t j : ℕ)
    (fits : ∀ m, MAC.IsMsg p m → m.length+t≤n)
    (width : ∀ m, MAC.IsMsg p m → ∀ tag∈(MAC.sign p I k m).support, tag.length=t)
    (A : Machine 1) (w : W) :
    (forger p v n t j A w).IsQueryBounded 1 ∧
    (A.runWith (localOracle p I k v n t j false) w []).bind (fun z => verify p I k n t z.1 z.2) =
    (ProbOracleComp.runWith (MAC.signOracle p I k) (forger p v n t j A w) []).bind
        (fun z => MAC.forgeryWins p I k z.2 z.1) := by
  obtain ⟨hq,he⟩ := SealedTagHiddenTags.real_trial p I k v n t j fits width A w
  refine ⟨hq,Eq.trans ?_ he⟩
  apply Probability.PMF.bind_congr_on_support
  intro z hz
  apply exact_check p I k n t j
  exact ProbOracleComp.runWith_invariant _ (Good j) (preserved p I k v n t j)
    (A.machine.runOracle A.time w) [] (by simp [Good,signed]) z.1 z.2 hz

end Foundations.SealedTagRepeated
