import Definitions.Def_Foundations_ThresholdDKGPublicSim
import Definitions.Def_Foundations_ThresholdDKGExtract

/-! The public bulletin-board transcript of all selected honest dealers in
Theorem 22.12, Games 4 and 5. After sealed selection, distinguish one honest
dealer and enumerate the remaining h honest dealers. The simulator takes
only the ideal public commitments and corrupted recipients' ideal shares.
Proof simulation, delivery order and later adversarial processing can be
applied to the entire jointly distributed board. -/
namespace Foundations.ThresholdDKGBoardView
open Cslib.Probability.PMF ThresholdFeldmanSharing ThresholdDealerSharing ThresholdDKGPublicSim
variable {q k N h : ℕ} [Fact q.Prime] {G PK Coins Ct S : Type} [CommGroup G]

def pivot (K L : Finset (Fin N)) (h : L.card<K.card) : Fin N :=
  (K \ L).min' (by obtain ⟨j,hj,hn⟩ := honest_selected K L h;exact ⟨j,Finset.mem_sdiff.mpr ⟨hj,hn⟩⟩)

theorem selected (K L : Finset (Fin N)) (h : L.card<K.card) :
    pivot K L h∈K ∧ pivot K L h∉L := Finset.mem_sdiff.mp (Finset.min'_mem ..)

variable (g : G) (pk : Fin N → PK) (x : Fin N → ZMod q) (enc : PK → ZMod q → Coins → Ct)
variable (L : Finset (Fin N))

abbrev CoinsAt (h N : ℕ) (Coins : Type) := Option (Fin h) → Fin N → Coins
abbrev Board (h k N q : ℕ) (S Coins : Type) := S × (Fin h → Vec q k) × CoinsAt h N Coins

noncomputable def sealed (s : PMF S) (coins : S → PMF (CoinsAt h N Coins)) : PMF (Board h k N q S Coins) :=
  s.bind fun z => (coins z).bind fun r => (uniformOfFintype (Fin h → Vec q k)).map (fun u => (z,u,r))

def prior (malicious : S → Vec q k) (y : Board h k N q S Coins) := malicious y.1 + ∑ j,y.2.1 j

def expose (y : Board h k N q S Coins) (C : Fin k → G) (a : L → ZMod q) (z : Proposal N k G Ct) :=
  (y.1,C,a,(fun j : Option (Fin h) => match j with
    | none => z
    | some l => masked g pk x enc L (y.2.1 l) (y.2.2 (some l))))

theorem all_views (hg : g^q=1) (s : PMF S) (coins : S → PMF (CoinsAt h N Coins))
    (malicious : S → Vec q k) :
    let board := sealed (k:=k) (q:=q) s coins
    (board.bind fun y => (uniformOfFintype (Vec q k)).map fun c =>
      let total := c+prior malicious y
      expose g pk x enc L y (commit g total) (fun j => share total (x j))
        (masked g pk x enc L c (y.2.2 none))) =
    (uniformOfFintype (Vec q k)).bind (fun total => board.map (fun y =>
      let C := commit g total
      let a := fun j : L => share total (x j)
      let sum := prior malicious y
      expose g pk x enc L y C a (publicProposal pk enc L C (commit g sum) a
        (fun j => share sum (x j)) (y.2.2 none)))) := by
  intro board
  let read := fun z : Board h k N q S Coins × (Fin k → G) × (L → ZMod q) × Proposal N k G Ct =>
    expose g pk x enc L z.1 z.2.1 z.2.2.1 z.2.2.2
  have eq := congrArg (PMF.map read) (ideal_view g hg pk x enc L board (prior malicious) (fun y => PMF.pure (y.2.2 none)))
  simp only [PMF.map_bind,PMF.pure_bind,PMF.pure_map,PMF.map_comp,Function.comp_def,read] at eq
  simpa only [← PMF.bind_pure_comp,Function.comp_def] using eq

end Foundations.ThresholdDKGBoardView
