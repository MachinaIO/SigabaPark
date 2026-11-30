import Definitions.Def_Foundations_Impl_GenericThresholdSig_ShareTape

/-! # Syntactic validity of an untrusted generic threshold signature -/
namespace Foundations.GenericThresholdSig.VerifyTape
open SigabaNeo SigabaNeo.Tape.Prog Turing MultiTapeTM

def iw (w : Word) := unframe w
def vw (w : Word) := unframe (dropFrame w)
def shares (t b : ℕ) (w : Word) := ShareTape.parts b t (vw w)
def parsedI (n : ℕ) (w : Word) := IndexScan.scan (IndexScan.indices n) (iw w)
def syntaxOK (n t b : ℕ) (w : Word) : Prop :=
  (parsedI n w).2 = [] ∧ (parsedI n w).1.length = t ∧
    w = encodeTuple [iw w,encodeTuple (shares t b w)]
instance (n t b : ℕ) (w : Word) : Decidable (syntaxOK n t b w) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem syntax_iff (n t b : ℕ) (w : Word) : syntaxOK n t b w ↔
    ∃ J ws, Threshold.IsIndexSet n t J ∧ ws.length = t ∧ (∀ v ∈ ws, v.length ≤ b) ∧ w = signature J ws := by
  constructor
  · rintro ⟨hr,hc,he⟩
    obtain ⟨J,hJ,hj⟩ := (IndexScan.recognizes n t (iw w)).mp ⟨hr,hc⟩
    exact ⟨J,shares t b w,hJ,ShareTape.parts_len ..,ShareTape.parts_width b t (vw w),by simpa only [signature,← hj] using he⟩
  · rintro ⟨J,ws,hJ,rfl,hw,rfl⟩
    have hi : iw (signature J ws) = encFinset J := by simp [iw,signature,encodeTuple_cons]
    have hv : vw (signature J ws) = encodeTuple ws := by simp [vw,signature,encodeTuple_cons]
    obtain ⟨hr,hc⟩ := (IndexScan.recognizes _ _ _).mpr ⟨J,hJ,hi⟩
    exact ⟨hr,hc,by rw [hi,shares,hv,ShareTape.parts_valid _ _ hw]; rfl⟩

def yesPacket (a pk m i v : Word) := frame (encodeTuple [a,pk,m,i,v]) ++ [true]
def noPacket : Word := frame []
def packet (n t b : ℕ) (a pk m w : Word) :=
  if syntaxOK n t b w then yesPacket a pk m (iw w) (encodeTuple (shares t b w)) else noPacket

theorem packet_good (n t b : ℕ) (J : Finset ℕ) (ws : List Word) (a pk m : Word)
    (hj : Threshold.IsIndexSet n t J) (hl : ws.length = t) (hw : ∀ v ∈ ws, v.length ≤ b) :
    packet n t b a pk m (signature J ws) = yesPacket a pk m (encFinset J) (encodeTuple ws) := by
  have h := (syntax_iff n t b _).mpr ⟨J,ws,hj,hl,hw,rfl⟩
  rw [packet,if_pos h]
  simp [iw,vw,shares,signature,encodeTuple_cons,← hl,ShareTape.parts_valid _ _ hw]

end Foundations.GenericThresholdSig.VerifyTape
