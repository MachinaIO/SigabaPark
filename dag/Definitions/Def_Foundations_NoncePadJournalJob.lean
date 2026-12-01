import Definitions.Def_Foundations_NoncePadJournalGate
import Definitions.Def_Foundations_NoncePadDuplexMachine

/-! Disjoint journal keys for signing nonces and final message/nonce pairs.
The empty word is reserved for rejecting malformed operations. -/
namespace Foundations.NoncePadJournalJob
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP GGMHM ElGamalM
abbrev W := List Bool
structure Job where
  needle : W
  command : W
  delta : List W
def Job.wire (j : Job) := NoncePadJournalGate.input j.needle j.command (encodeTuple j.delta)
def nonce (v : W) := false::v
def pair (m v : W) := true::encodeTuple [m,v]
def denied : Job := ⟨[],[],[]⟩
def job (sign : Bool) (m t v : W) : Job :=
  ⟨if sign then nonce v else pair m v,NoncePadDuplexWire.request sign m t v,if sign then [nonce v,pair m v] else []⟩
def journal (s : NoncePadPairJournal.Log) : List W := s.reverse.flatMap (fun z => [nonce z.2,pair z.1 z.2]) ++ [[]]
theorem push (s : NoncePadPairJournal.Log) (m v : W) : journal (s++[(m,v)])=[nonce v,pair m v]++journal s := by
  simp [journal,List.append_assoc]
theorem hits (s : NoncePadPairJournal.Log) (m v : W) :
    (nonce v∈journal s ↔ v∈s.map Prod.snd) ∧ (pair m v∈journal s ↔ (m,v)∈s) := by
  have inj (a b c d : W) : encodeTuple [a,b]=encodeTuple [c,d] ↔ a=c ∧ b=d := by
    constructor
    · intro eq;simpa using encodeTuple_injective eq
    · rintro ⟨rfl,rfl⟩;rfl
  induction s with
  | nil => simp [journal,nonce,pair]
  | cons z s ih =>
    have eq : journal (z::s)=s.reverse.flatMap (fun z => [nonce z.2,pair z.1 z.2]) ++ [nonce z.2,pair z.1 z.2,[]] := by simp [journal,List.append_assoc]
    rcases z with ⟨x,y⟩
    simp [journal,nonce,pair,inj] at ih ⊢
    grind

def chooseKey (sign : Bool) (T : ℕ) : Prog 42 :=
  if sign then .prim (.copy 11 8) ⨾ .prim (.copy 12 6) ⨾ frmL 9 (4*T+4) [11,12]
  else .prim (.copy 8 6)
def fields (sign : Bool) (T : ℕ) : Prog 42 :=
  .prim (.copy 4 1) ⨾ .prim (.copy 5 3) ⨾ frmL 6 T [4,5] ⨾ .prim (.cons 6 true) ⨾
  .prim (.copy 8 3) ⨾ .prim (.cons 8 false) ⨾ chooseKey sign T ⨾ putW 7 [sign] ⨾
  frmL 10 (T+1) [1,2,3,7] ⨾ frmL 41 (12*T+16) [8,10,9]

theorem fields_flags (sign : Bool) (T : ℕ) : (fields sign T).LoopFree ∧ (fields sign T).CoinFree := by
  have kf : (chooseKey sign T).LoopFree := by cases sign <;> simp [chooseKey,LoopFree,lf_frmL]
  have kc : (chooseKey sign T).CoinFree := by
    cases sign
    · rfl
    · exact EtMR.cf_seq2 rfl (EtMR.cf_seq2 rfl (cf_frmL ..))
  exact ⟨⟨trivial,trivial,lf_frmL ..,trivial,trivial,trivial,kf,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩,
    EtMR.cf_seq2 rfl (EtMR.cf_seq2 rfl (EtMR.cf_seq2 (cf_frmL ..) (EtMR.cf_seq2 rfl (EtMR.cf_seq2 rfl
      (EtMR.cf_seq2 rfl (EtMR.cf_seq2 kc (EtMR.cf_seq2 (coinFree_putW ..) (EtMR.cf_seq2 (cf_frmL ..) (cf_frmL ..)))))))))⟩

theorem fields_run (sign : Bool) (T : ℕ) (m t v : W) (hm : m.length≤T) (ht : t.length≤T) (hv : v.length≤T)
    (st : Store 42) (h1 : st 1=m) (h2 : st 2=t) (h3 : st 3=v) (h6 : st 6=[]) (h9 : st 9=[])
    (h10 : st 10=[]) (h41 : st 41=[]) :
    (fields sign T).run st 41=(job sign m t v).wire := by
  cases sign <;> simp only [fields,chooseKey,Bool.false_eq_true,ite_false,ite_true,run_seq,run_prim,run_putW] <;>
    rw [run_frmL_full 6 _ [4,5] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [Prim.apply,h1,h3] <;> omega)]
  all_goals
    try rw [run_frmL_full 9 _ [11,12] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [Prim.apply,clrL,h1,h3,h6,GGM.length_encodeTuple'] <;> omega)]
    rw [run_frmL_full 10 _ [1,2,3,7] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> simp [Prim.apply,clrL,h1,h2,h3] <;> omega),
      run_frmL 41 _ [8,10,9] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl|rfl <;> simp [Prim.apply,clrL,h1,h2,h3,h6,h9,h10,GGM.length_encodeTuple'] <;> omega)]
    simp [Job.wire,job,nonce,pair,NoncePadJournalGate.input,NoncePadDuplexWire.request,Prim.apply,clrL,h1,h2,h3,h6,h9,h10,h41,encodeTuple_nil]
end Foundations.NoncePadJournalJob
