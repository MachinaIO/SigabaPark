import Definitions.Def_Foundations_SaltedReducerGame
import Definitions.Def_Foundations_HashSign_SCostR
import Definitions.Def_Foundations_Merkle_ProgramBounds

/-! # State and clock bounds for both salted reduction ports -/
namespace Foundations.SaltedHandlerCost
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog MRoutine EtMM EtMR ElGamalM SchnorrIDR
open NumberKit GlueP GGMHM HashSignS SaltedForwardViews SaltedForwardMachine SaltedPostChannel

def count (lens : List ℕ) (N lim : ℕ) := 100*(N+lim+(lens.map (·+11)).sum+3)
def states (T pc c : ℕ) := 2*T+83+180*pc+20*c^2
def clock (T N pc B c : ℕ) := 3*T+30+7*N+4*(pc*(2*(B+pc)+5))+30*c^2

theorem forward (M : Machine) (lens : List ℕ) (T lim : ℕ) :
    let N := width M lim
    let pc := count lens N lim
    Fintype.card (handler M lens T lim).State ≤ states T pc M.cost ∧
      (handler M lens T lim).time ≤ clock T N pc (cap M T lim) M.cost := by
  intro N pc
  have ⟨l₁,_,l₂,_,l₃,_⟩ := shapes lens N lim
  have b₁ : (first lens).pcount≤pc := by
    have := pcount_keepP [28,40]
    simp only [first,pcount,pcount_msgChk];unfold pc count;omega
  have b₂ : (second N lim).pcount≤pc := by
    have := pcount_keepP [4,29,36];have := pcount_keepP []
    simp only [second,route,pcount,pcount_rdL,pcount_frmL,DHM.pcount_emitW,List.length_replicate,List.length_cons,List.length_nil]
    unfold pc count;omega
  have b₃ : (finish N).pcount≤pc := by
    have := pcount_keepP [1]
    simp only [finish,pcount,pcount_frmL,List.length_cons,List.length_nil];unfold pc count;omega
  have h := gR_bounds M M le_rfl T N _ _ _ (cap M T lim) pc l₁ l₂ l₃ b₁ b₂ b₃ (by unfold pc count;omega)
  constructor
  · change Fintype.card (gR M M le_rfl T lim (first lens) (second N lim) (finish N) (cap M T lim) N).State ≤ _
    rw [card_gR]
    simpa only [card_gR,states] using h.1
  · apply le_trans _ h.2
    change gTime M T lim _ _ _ _ N ≤ gTime M T N _ _ _ _ N
    have : lim≤N := by unfold N width;omega
    unfold N at *;unfold gTime gBr queryTime;omega

theorem post (M : Machine) (T : ℕ) :
    Fintype.card (port M T).State ≤ states T 45 M.cost ∧
    (port M T).time ≤ clock T 0 45 (T+M.time+1) M.cost := by
  apply gR_bounds
  · exact ⟨trivial,lf_keepP _⟩
  · exact ⟨trivial,lf_keepP _⟩
  · exact lf_nop2
  · have := pcount_keepP [40];simp only [into,pcount];omega
  · have := pcount_keepP [1];simp only [fromOut,pcount];omega
  · rw [pcount_nop42];decide
  · decide

end Foundations.SaltedHandlerCost
