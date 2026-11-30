import Definitions.Def_Foundations_MerkleSlotConsistency

/-! # Extracting the planted indexed-signature forgery

The extraction algorithm uses the public slot keys, the issued leaf/message
log, and the submitted Merkle path. At the unique correct guess, the output
verifies under the challenger key and its indexed message was never forwarded
to the challenger. The bound integrates over any joint distribution of trees
and transcripts, allowing the forger's output to depend on every prior reply. -/
namespace Foundations.MerkleSlotExtraction
open Cslib Cslib.Probability.PMF IndexedSignatureTree MerkleTreePlantedNode MerkleSlotConsistency
variable {I K W C : Type} [DecidableEq I]

structure View (I K W C : Type) where
  pub : ℕ → K
  log : List (List I × W)
  message : W
  path : List I
  certs : List (K × C)
  last : Option C

def node (z : View I K W C) (v : Node I) := (z.pub ((order z.log).idxOf v),())

noncomputable def extract (serial : K → W) (z : View I K W C) (g : ℕ) : Option (I × W × C) := do
  let (v,i,w,c) ← findEdge (node z) serial z.log z.message [] z.path z.certs z.last
  if (order z.log).idxOf v=g then some (i,w,c) else none

def good (serial : K → W) (verify : K → I → W → C → Prop) (d Q : ℕ) (z : View I K W C) :=
  z.log.length≤Q ∧ (∀ e∈z.log,e.1.length=d) ∧ z.path.length=d ∧
    (∀ e∈z.log,e.2≠z.message) ∧ check serial verify z.message (node z []).1 z.path z.certs z.last ∧
    (∀ e∈z.log,∀ e'∈z.log,e.1=e'.1 → e.2=e'.2)

def win (serial : K → W) (verify : K → I → W → C → Prop) (z : View I K W C) (g : ℕ) :=
  ∃ i w c, extract serial z g=some (i,w,c) ∧ verify (z.pub g) i w c ∧
    ¬forwarded z.pub serial g z.log i w ∧
    ∀ j x y, forwarded z.pub serial g z.log j x → forwarded z.pub serial g z.log j y → x=y

theorem hit (serial : K → W) (hinj : Function.Injective serial) (verify : K → I → W → C → Prop)
    (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)] (z : View I K W C) (h : good serial verify d Q z) :
    ∃ g : Fin (Q*d), win serial verify z g.val := by
  obtain ⟨budget,depth,plen,hm,valid,unique⟩ := h
  cases hp : z.path with
  | nil => simp [hp] at plen;omega
  | cons a rest =>
    rw [hp] at valid plen
    obtain ⟨v,i,w,c,he,visited',hn,hv⟩ := locates (node z) serial hinj verify z.log d depth
      z.message hm [] a rest z.certs z.last (by simpa using plen) (Or.inr rfl) valid
    by_cases empty : z.log=[]
    · have ho : (order z.log).idxOf v=0 := by simp [empty,order]
      refine ⟨⟨0,NeZero.pos _⟩,i,w,c,?_,?_,?_,?_⟩
      · simp [extract,hp,he,ho]
      · simpa [node,ho] using hv
      · intro h
        obtain ⟨past,p,m,later,hl,_⟩ := h
        simp [empty] at hl
      · exact fun j x y => compatible z.pub serial _ d z.log depth unique j x y
    have hv' : v∈visited z.log := visited'.elim id (fun hh => hh ▸ roots d hd z.log empty depth)
    have hmem : v∈order z.log := by simpa [visited,order] using hv'
    have lt := (List.idxOf_lt_length_of_mem hmem).trans_le ((order_length z.log d depth).le.trans
      (Nat.mul_le_mul_right d budget))
    refine ⟨⟨_,lt⟩,i,w,c,?_,hv,fresh z.pub serial _ z.log v hmem rfl i w hn,?_⟩
    · simp [extract,hp,he]
    · exact fun j x y => compatible z.pub serial _ d z.log depth unique j x y

noncomputable def test {α : Type} (P : α → Prop) : α → Bool := by
  classical exact fun x => decide (P x)

theorem loss (serial : K → W) (hinj : Function.Injective serial) (verify : K → I → W → C → Prop)
    (d Q : ℕ) (hd : 0<d) [NeZero (Q*d)] (views : PMF (View I K W C)) :
    (views.map (test (good serial verify d Q))) true ≤
      (Q*d : ℕ) * (((uniformOfFintype (Fin (Q*d))).bind fun g =>
        views.map (fun z => test (win serial verify z) g.val)) true) := by
  classical
  let N := Q*d
  let guesses := uniformOfFintype (Fin N)
  have one (z : View I K W C) : (PMF.pure (test (good serial verify d Q) z) true) ≤
      (N : ENNReal) * ((guesses.map (fun g => test (win serial verify z) g.val)) true) := by
    by_cases h : good serial verify d Q z
    · obtain ⟨g,hg⟩ := hit serial hinj verify d Q hd z h
      have hg' : test (win serial verify z) g.val=true := by simp [test,hg]
      have bound : guesses g ≤ (guesses.map (fun g => test (win serial verify z) g.val)) true := by
        rw [PMF.map_apply]
        apply le_trans _ (ENNReal.le_tsum g)
        simp [hg']
      have pos : (N : ENNReal)≠0 := by exact_mod_cast NeZero.ne (Q*d)
      have inv := ENNReal.mul_inv_cancel pos (ENNReal.natCast_ne_top N)
      simpa [test,h,guesses,uniformOfFintype_apply,inv] using mul_le_mul_of_nonneg_left bound (zero_le (a := (N:ENNReal)))
    · simp [test,h]
  have comm : (guesses.bind fun g => views.map (fun z => test (win serial verify z) g.val)) =
      views.bind (fun z => guesses.map (fun g => test (win serial verify z) g.val)) := by
    simp only [← PMF.bind_pure_comp,Function.comp_def]
    apply PMF.bind_comm
  change _ ≤ (N:ENNReal) * ((guesses.bind _) true)
  rw [comm,PMF.bind_apply,← ENNReal.tsum_mul_left,← PMF.bind_pure_comp,PMF.bind_apply]
  apply tsum_le_tsum
  intro z
  simpa [Function.comp_def,mul_left_comm] using mul_le_mul_of_nonneg_left (one z) (zero_le (a := views z))

end Foundations.MerkleSlotExtraction
