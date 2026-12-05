import Definitions.Def_Foundations_ThresholdBLSGroupedSolve
import Definitions.Def_Foundations_ThresholdBLSDimensionTape
import Definitions.Def_Foundations_ThresholdBLSRuntimeGroups

/-! Public lookup of the owner schedule and the cap-sized augmented matrix
at the dimensions actually emitted by the adversarial first stage. -/
namespace Foundations.ThresholdBLSShapePacket
open SigabaNeo SigabaNeo.Tape.Prog Cslib ThresholdBLSSelection ThresholdSpanTape
open ThresholdBLSGroupedKernel ThresholdBLSSource ThresholdBLSRuntimeGroups
variable {q : ℕ} [Fact q.Prime]
def extend {d : ℕ} (D : ℕ) (v : Fin d → ZMod q) (i : Fin D) : ZMod q :=
  if h : i.val<d then v ⟨i.val,h⟩ else 0
def padded {d : ℕ} (D : ℕ) (r : Equation q d) : Equation q D := (extend D r.1,r.2)
variable (counts : (n d : ℕ) → Fin n → ℕ) (M : (n d : ℕ) → Row (counts n d) → Linear q d)
noncomputable def matrix (n d D R : ℕ) (i : Fin R) : Equation q D :=
  ((ThresholdBLSGroupReply.order (counts n d))[i.val]?).elim (0,0)
    (fun j => padded D (equation (M n d j)))
noncomputable def packet (w D R n d : ℕ) : List Bool :=
  let ns := List.ofFn (counts n d)
  if ns.sum≤R then encodeTuple [schedule ns,ThresholdBLSKernelLayout.dense w (matrix counts M n d D R)] else []

theorem scheduleLength (ns : List ℕ) : (schedule ns).length=ns.length+ns.sum := by
  induction ns with
  | nil => rfl
  | cons a ns ih =>
    change ((List.replicate a true++[false])++schedule ns).length=_
    simp [ih];omega

def cap (w N D R : ℕ) := 2*(N+R+w*(R*(D+1)))+2
theorem length (w N D R n d : ℕ) (hn : n≤N) : (packet counts M w D R n d).length≤cap w N D R := by
  simp only [packet]
  split
  · simp only [GGM.length_encodeTuple',List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_cons,List.length_nil,scheduleLength,List.length_ofFn,ThresholdBLSKernelLayout.dense,
      PrimeShamirTapeSchemes.pack_length]
    unfold cap
    omega
  · simp
noncomputable def machine (w N D R B : ℕ) := ThresholdBLSDimensionTape.machine N D B (packet counts M w D R)

theorem run (w N D R B : ℕ) (c : Choice) (hn : c.n≤N) (hd : c.d≤D) (hb : c.word.length≤B) :
    (machine counts M w N D R B).run c.word=PMF.pure (packet counts M w D R c.n c.d) :=
  ThresholdBLSDimensionTape.run_choice N D B (cap w N D R) _ (fun _ h _ _ => length counts M _ _ _ _ _ _ h) c hn hd hb

theorem cost (w N D R B : ℕ) : (machine counts M w N D R B).cost≤
    GGMHM.KM*(B+4*(8*(B+1)+2)+(N+1)*((D+1)*(cap w N D R+6)+4)+2)^2 :=
  ThresholdBLSDimensionTape.cost N D B (cap w N D R) _ (fun _ h _ _ => length counts M _ _ _ _ _ _ h)
end Foundations.ThresholdBLSShapePacket
