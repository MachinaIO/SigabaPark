import Definitions.Def_Foundations_AKEOnlinePublicJournal
import Definitions.Def_Foundations_Cascade_RedLookup
import Definitions.Def_Foundations_Cascade_PacketRoute
import Definitions.Def_Foundations_HashSign_HPMach

/-! A bounded tape scan for the public ticket journal. Both the control and
the clock depend only on the length budget for the serialized lookup. -/
namespace Foundations.AKEOnlineJournalLookup
open SigabaNeo Cslib AKEPartner AKEOnlinePublicJournal Cascade Cascade.RedLookup

def fields (i : PublicIndex) : List W := [i.1,i.2.1,i.2.2.1,i.2.2.2.1,i.2.2.2.2.1,i.2.2.2.2.2]

private theorem inj : Function.Injective fields := by
  rintro ⟨a,b,c,d,e,f⟩ ⟨g,h,i,j,k,l⟩ H
  simpa [fields] using H

def rows (b : PublicBook) : NTab (Bool × W) := b.map fun r => (fields r.1,false,r.2)
def packet (b : PublicBook) (i : PublicIndex) := encodeTuple [encodeTuple (fields i),tableWord (tagged (rows b))]

theorem logical (b : PublicBook) (i : PublicIndex) :
    lookN (rows b) (fields i) = (b.lookup i).map (false,·) := by
  induction b with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨j,v⟩ := hd
    by_cases eq : i=j
    · subst j; simp [lookN,rows,List.lookup]
    · have ne : fields j ≠ fields i := fun h => eq (inj h).symm
      simpa [lookN,rows,List.lookup,ne,beq_eq_false_iff_ne.mpr eq] using ih

noncomputable def machine (B : ℕ) := lookupM (B+1) B B

theorem read (B : ℕ) (b : PublicBook) (i : PublicIndex) (fit : (packet b i).length ≤ B) :
    (machine B).run (packet b i) = PMF.pure (resultWord ((b.lookup i).map (false,·))) := by
  have htab := (PacketRoute.field_len _ (tableWord (tagged (rows b))) (by simp :
    tableWord (tagged (rows b)) ∈ [encodeTuple (fields i),tableWord (tagged (rows b))])).trans fit
  have count := HashSignHQ.length_le_encodeTuple ((tagged (rows b)).map GGM.encE)
  rw [← logical]
  apply run_node_lookup
  · simpa [tagged] using count.trans htab
  · intro e he
    have h := PacketRoute.field_len _ _ (List.mem_map_of_mem (f:=GGM.encE) he)
    exact Nat.lt_succ_of_le (h.trans htab)
  · exact fit

theorem private_read (B : ℕ) (mac : Bool) (r : Roster) (b : AKETicketJournal.Book)
    (i : AKETicketJournal.Index) (good : determines mac r) (stored : covers r b)
    (who : registered r (credentials i)) (fit : (packet (redact mac b) (visible mac i)).length ≤ B) :
    (machine B).run (packet (redact mac b) (visible mac i)) =
      PMF.pure (resultWord ((b.lookup i).map (false,·))) := by
  rw [read _ _ _ fit,AKEOnlinePublicJournal.lookup mac r b i good stored who]

theorem cost_poly : ∃ C e : ℕ, ∀ B : ℕ, (machine B).cost ≤ C*(B+1)^e := by
  refine ⟨GGMHM.KM*22500,4,fun B => (cost_lookupM (B+1) B B).trans ?_⟩
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (150*(B+1)^2)^2 := Nat.pow_le_pow_left (by nlinarith [Nat.zero_le (B*B)]) _
    _ = 22500*(B+1)^4 := by ring

end Foundations.AKEOnlineJournalLookup
