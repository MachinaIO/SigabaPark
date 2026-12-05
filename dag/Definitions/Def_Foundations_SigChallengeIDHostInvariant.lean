import Definitions.Def_Foundations_SigChallengeIDHostState

/-! # Preservation across every adaptive session, setup, fetch and extraction query -/
namespace Foundations.SigChallengeIDHostInvariant
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib
open SigChallengeIDControlPorts (W)
open SigChallengeIDHostState
open SigChallengeIDSessionClock (slots)
open SigChallengeIDFirstWitnessTape (savedWord)
open SigChallengeIDFinishPrimitive (entry)

theorem session_step {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (pw : W)
    (n L T j : ℕ) (i : Fin 5) (q : W) (s : State) (u : U) (hq : q.length≤T) (hs : Inv T n (j+1) s) :
    ∀ r∈(session O weak n L (i,q) (s,u)).support,Inv T n j r.2.1 ∧ r.1.length≤outputCap pw T n L := by
  have v := hs.1
  have k := hs.2.2.1
  have w := hs.2.2.2
  have ht := hs.2.1
  have slotsBound := ht
  unfold slots at slotsBound
  have transfer (g : ID.GameState) (hv : SigChallengeIDSessionInvariant.valid n g)
      (hg : slots g≤slots s.game+1) : Inv T n j (putGame s g) :=
    ⟨hv,by change slots g+j≤T;omega,k,w⟩
  intro r hr
  fin_cases i
  · change r∈(PMF.pure _).support at hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    unfold SigChallengeIDProverOpenPort.reply
    split
    · exact ⟨mono hs,Nat.zero_le _⟩
    · exact ⟨transfer _ v (by simp [slots] <;> omega),by simp [unary,outputCap,PRFMAC.length_two];omega⟩
  · change r∈(prover O n L q s u).support at hr
    let out := SigChallengeIDPacketDispatch.result false s.game.impersonating q s.game.verifiers s.game.provers
    let g := {s.game with provers:=out.provers}
    have hl := (SigChallengeIDPacketDispatch.table_bounds false s.game.impersonating q s.game.verifiers s.game.provers).2
    have hg : Inv T n j (putGame s g) := transfer g v (by change out.provers.length+s.game.verifiers.length≤_;dsimp [out];unfold slots;omega)
    dsimp only [prover] at hr
    split at hr
    · obtain ⟨z,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨hg,(List.length_take_le L z.1).trans (by dsimp [outputCap];omega)⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨hg,Nat.zero_le _⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨transfer _ v (by simp [slots] <;> omega),Nat.zero_le _⟩
  · change r∈((SigChallengeIDVerifierOpenPort.reply weak n s.game).map _).support at hr
    obtain ⟨x,hx,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    unfold SigChallengeIDVerifierOpenPort.reply at hx
    split at hx
    · obtain ⟨c,hc,rfl⟩ := (PMF.mem_support_map_iff ..).1 hx
      have width := BitString.length_of_mem_support_uniformList hc
      exact ⟨transfer _ (SigChallengeIDSessionInvariant.insert _ _ _ width v)
        (by simp [slots,SigChallengeIDVerifierOpenPort.next] <;> omega),by simp [outputCap,PRFMAC.length_two,unary,width];omega⟩
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hx
      exact ⟨mono hs,Nat.zero_le _⟩
  · change r∈(verifier O q s u).support at hr
    unfold verifier at hr
    split at hr
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact ⟨mono hs,Nat.zero_le _⟩
    · rename_i i c a z he
      obtain ⟨x,_,rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨close_inv hs hq he _,by simp [encBit,outputCap]⟩

def input (pw : W) {U : Type} (s : State × U) := encodeTuple [pw,s.1.vk]
noncomputable def setup (weak : Bool) {U : Type} (q : W) (s : State × U) :=
  PMF.pure (initial (SigChallengeIDBootstrap.key weak q),s.2)
noncomputable def finish {U : Type} (_ : W) : StateT (State × U) PMF W := fun s => PMF.pure (savedWord s.1.saved,s)

set_option maxHeartbeats 2000000 in
theorem all {U : Type} (O : Fin 2 × W → StateT U PMF W) (weak : Bool) (pw : W) (n L T j : ℕ)
    (i : Fin 8) (q : W) (s : State) (u : U) (hq : q.length≤T) (hs : Inv T n (j+1) s) :
    ∀ r∈(SigChallengeIDHostDriver.ports (setup weak) (input pw) (session O weak n L) finish (i,q) (s,u)).support,
      Inv T n j r.2.1 ∧ r.1.length≤outputCap pw T n L := by
  intro r hr
  fin_cases i
  · exact session_step O weak pw n L T j 0 q s u hq hs r hr
  · exact session_step O weak pw n L T j 1 q s u hq hs r hr
  · exact session_step O weak pw n L T j 2 q s u hq hs r hr
  · exact session_step O weak pw n L T j 3 q s u hq hs r hr
  · exact session_step O weak pw n L T j 4 q s u hq hs r hr
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨mono hs,by change (encodeTuple [pw,s.vk]).length≤_;rw [PRFMAC.length_two];have := hs.2.2.1;dsimp [outputCap];omega⟩
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact ⟨mono hs,hs.2.2.2.trans (by dsimp [witnessCap,outputCap];omega)⟩
  · change r∈((PMF.pure (initial (SigChallengeIDBootstrap.key weak q),u)).map _).support at hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 (PMF.pure_map .. ▸ hr)
    exact ⟨init_inv T n j _ (by have := hs.2.1;omega) ((SigChallengeIDBootstrap.key_bound weak q).trans hq),Nat.zero_le _⟩

end Foundations.SigChallengeIDHostInvariant
