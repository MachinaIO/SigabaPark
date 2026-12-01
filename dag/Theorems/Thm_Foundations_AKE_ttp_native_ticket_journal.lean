import Definitions.Def_Foundations_AKEOnlineJournalInsert

open SigabaNeo Cslib Foundations Foundations.AKEPartner Foundations.AKEOnlineTickets
open Foundations.AKEOnlinePublicJournal Foundations.Cascade.RedLookup
open Foundations.AKEOnlineJournalLookup Foundations.AKEOnlineJournalInsert

theorem Foundations.AKE.ttp_native_ticket_journal : ∃ C e : ℕ, ∀ B : ℕ,
    (stage B).M.cost + (machine B).cost ≤ C*(B+1)^e ∧
    (∀ (b : PublicBook) (p q rp rq left right : W) (z : W × Ticket × Ticket),
      (input b p q rp rq left right z).length ≤ B →
      (stage B).M.run (input b p q rp rq left right z) =
        PMF.pure (bytes (AKEOnlinePublicJournal.log b p q rp rq left right z))) ∧
    (∀ (mac : Bool) (r : Roster) (b : AKETicketJournal.Book) (i : AKETicketJournal.Index),
      determines mac r → covers r b → registered r (credentials i) →
      (packet (redact mac b) (visible mac i)).length ≤ B →
      (machine B).run (packet (redact mac b) (visible mac i)) =
        PMF.pure (resultWord ((b.lookup i).map (false,·)))) := by
  obtain ⟨a,f,h⟩ := AKEOnlineJournalInsert.cost_poly
  obtain ⟨b,g,k⟩ := AKEOnlineJournalLookup.cost_poly
  refine ⟨a+b,max f g,fun B => ⟨?_,run B,private_read B⟩⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((h B).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left f g))))
    ((k B).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_right f g))))
