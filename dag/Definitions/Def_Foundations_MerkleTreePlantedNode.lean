import Definitions.Def_Foundations_IndexedTreeTranscript

/-! # Locating an indexed-signature forgery among visited Merkle nodes

Boneh–Shoup Theorem 14.6. Scan the forgery path from its root. Stop at the
first edge whose signed input was never issued. If an internal edge was
issued, the path transcript contains its child as a visited node. Thus the
target belongs to the at most Qd nodes actually used by the signer, including
the root on the first signing request. -/
namespace Foundations.MerkleTreePlantedNode
open IndexedSignatureTree
variable {I K S W C : Type} [DecidableEq I]

def visited (log : List (List I × W)) := (log.flatMap fun e => touched [] e.1).toFinset

theorem visits (base pre : List I) (j : I) (rest : List I) :
    base++pre ∈ touched base (pre++j::rest) := by
  induction pre generalizing base with
  | nil => simp [touched]
  | cons i pre ih =>
    simp only [List.cons_append,touched,List.mem_cons]
    exact Or.inr (by simpa [List.append_assoc] using ih (base++[i]))

theorem logged_child (key : Node I → K × S) (serial : K → W) (log : List (List I × W))
    (d : ℕ) (depth : ∀ e∈log,e.1.length=d) (v : Node I) (i : I) (w : W)
    (internal : v.length+1<d) (h : issued key serial log v i w) :
    v++[i] ∈ visited log ∧ w=serial (key (v++[i])).1 := by
  obtain ⟨e,hm,⟨hh,_⟩|⟨tail,ht,hh,hv⟩⟩ := h
  · have hl := depth e hm; simp [hh] at hl; omega
  · cases tail with
    | nil => contradiction
    | cons j rest =>
      refine ⟨Finset.mem_coe.mp ?_,hv⟩
      apply List.mem_toFinset.mpr
      apply List.mem_flatMap.mpr
      refine ⟨e,hm,?_⟩
      rw [hh]
      simpa [List.append_assoc] using visits ([] : List I) (v++[i]) j rest

noncomputable def findEdge (key : Node I → K × S) (serial : K → W) (log : List (List I × W))
    (m : W) : Node I → List I → List (K × C) → Option C → Option (Node I × I × W × C)
  | v,[i],[],some c => some (v,i,m,c)
  | v,i::j::rest,(k,c)::cs,last => by
    classical
    exact if issued key serial log v i (serial k) then findEdge key serial log m (v++[i]) (j::rest) cs last
      else some (v,i,serial k,c)
  | _,_,_,_ => none

theorem locates (key : Node I → K × S) (serial : K → W) (hinj : Function.Injective serial)
    (verify : K → I → W → C → Prop) (log : List (List I × W)) (d : ℕ) (depth : ∀ e∈log,e.1.length=d)
    (m : W) (fresh : ∀ e∈log,e.2≠m) :
    ∀ (v : Node I) (i : I) (rest : List I) (cs : List (K × C)) (last : Option C),
    v.length+(i::rest).length=d → v∈visited log ∨ v=[] →
    check serial verify m (key v).1 (i::rest) cs last →
    ∃ u j w c, findEdge key serial log m v (i::rest) cs last = some (u,j,w,c) ∧
      (u∈visited log ∨ u=[]) ∧ ¬issued key serial log u j w ∧ verify (key u).1 j w c
  | v,i,[],[],some c,hd,hv,ha => by
    refine ⟨v,i,m,c,rfl,hv,?_,ha⟩
    rintro ⟨e,hm,⟨_,hh⟩|⟨tail,hn,hh,_⟩⟩
    · exact fresh e hm hh
    · have hl := depth e hm
      have hs : tail.length≠0 := fun h => hn (List.length_eq_zero_iff.mp h)
      simp [hh] at hl; simp at hd; omega
  | _,_,[],[],none,_,_,ha => False.elim ha
  | _,_,[],_::_,last,_,_,ha => by cases last <;> contradiction
  | _,_,_::_,[],_,_,_,ha => False.elim ha
  | v,i,j::r,(k,c)::cs,last,hd,hv,ha => by
    classical
    obtain ⟨hc,hrest⟩ := ha
    by_cases he : issued key serial log v i (serial k)
    · have hchild := logged_child key serial log d depth v i (serial k) (by simp at hd; omega) he
      have hk := hinj hchild.2
      obtain ⟨u,l,w,a,hr,hu,hn,hh⟩ := locates key serial hinj verify log d depth m fresh
        (v++[i]) j r cs last (by simp at hd ⊢; omega) (Or.inl hchild.1) (hk ▸ hrest)
      exact ⟨u,l,w,a,by simpa [findEdge,he] using hr,hu,hn,hh⟩
    · exact ⟨v,i,serial k,c,by simp [findEdge,he],hv,he,hc⟩

theorem roots (d : ℕ) (hd : 0<d) (log : List (List I × W)) (hl : log≠[])
    (depth : ∀ e∈log,e.1.length=d) : [] ∈ visited log := by
  cases log with
  | nil => contradiction
  | cons e es =>
    have hh := depth e (by simp)
    obtain ⟨path,m⟩ := e
    cases path with
    | nil => simp at hh; omega
    | cons i rest => simp [visited,touched]

/-- A first visit fixes the ordinal once and for all, regardless of later
requests. Padding the guess space to Qd does not change the target ordinal. -/
def order (log : List (List I × W)) := log.flatMap (fun e => touched [] e.1)

theorem stable (log extra : List (List I × W)) (v : Node I) (hv : v ∈ visited log) :
    (order (log++extra)).idxOf v = (order log).idxOf v := by
  symm
  apply List.IsPrefix.idxOf_eq_of_mem (l₂ := order (log++extra))
  · exact ⟨order extra,by simp [order]⟩
  · simpa [order,visited] using hv

theorem order_length (log : List (List I × W)) (d : ℕ) (depth : ∀ e∈log,e.1.length=d) :
    (order log).length=log.length*d := by
  induction log with
  | nil => simp [order]
  | cons a as ih =>
    have hh := ih (fun e he => depth e (by simp [he]))
    have ha := depth a (by simp)
    simp [order,List.flatMap_cons,length_touched,ha,Nat.add_mul] at hh ⊢; omega

theorem guessed (key : Node I → K × S) (serial : K → W) (hinj : Function.Injective serial)
    (verify : K → I → W → C → Prop) (d Q : ℕ) (log : List (List I × W))
    (hl : log≠[]) (depth : ∀ e∈log,e.1.length=d) (budget : log.length≤Q)
    (m : W) (fresh : ∀ e∈log,e.2≠m) (i : I) (rest : List I) (cs : List (K × C)) (last : Option C)
    (hd : (i::rest).length=d) (ha : check serial verify m (key []).1 (i::rest) cs last) :
    ∃ u j w c, findEdge key serial log m [] (i::rest) cs last = some (u,j,w,c) ∧
      ¬issued key serial log u j w ∧ verify (key u).1 j w c ∧
      ((Finset.univ : Finset (Fin (Q*d))).filter (fun g => g.val=(order log).idxOf u)).card = 1 := by
  obtain ⟨u,j,w,c,hr,hu,hf,hv⟩ := locates key serial hinj verify log d depth m fresh [] i rest cs last
    (by simpa using hd) (Or.inr rfl) ha
  have hmem : u∈visited log := hu.elim id (fun he => he ▸ roots d (by simp at hd; omega) log hl depth)
  have hit : (order log).idxOf u < (order log).length := List.idxOf_lt_length_of_mem (by simpa [order,visited] using hmem)
  have hlen := order_length log d depth
  have lt := hit.trans_le (hlen.le.trans (Nat.mul_le_mul_right d budget))
  refine ⟨u,j,w,c,hr,hf,hv,?_⟩
  have hs : ((Finset.univ : Finset (Fin (Q*d))).filter (fun g => g.val=(order log).idxOf u)) =
      {⟨(order log).idxOf u,lt⟩} := by ext g; simp [Fin.ext_iff]
  simp [hs]

end Foundations.MerkleTreePlantedNode
