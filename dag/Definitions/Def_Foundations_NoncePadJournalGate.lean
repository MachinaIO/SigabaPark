import Definitions.Def_Foundations_NoncePadConditionalPort
import Definitions.Def_Foundations_NoncePadTerminal

/-! A single stateful native port scans a serialized journal and either suppresses a
replay or forwards the supplied duplex command and installs its successor journal. -/
namespace Foundations.NoncePadJournalGate
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing GlueP ElGamalM GGMHM
abbrev W := List Bool
def input (needle cmd next : W) := encodeTuple [needle,cmd,next]
def prep (C : ℕ) : Prog 42 :=
  rdL 1 39 (C+1) [3,4,5] ⨾ .prim (.copy 8 2) ⨾ appendP 5 8 C ⨾ .prim (.copy 6 2) ⨾ frmL 7 C [3,6] ⨾ frmL 41 (4*C+2) [7,4,5,2]
noncomputable def pre (C : ℕ) := parseM [1,2] (prep C) (6*C+4) (14*C+10)
theorem prepare (C : ℕ) (w cmd next log : W)
    (hw : w.length≤C) (hc : cmd.length≤C) (hn : next.length≤C) (hl : log.length≤C) :
    (pre C).run (encodeTuple [input w cmd next,log])=
      PMF.pure (encodeTuple [encodeTuple [w,log],cmd,next++log,log]) := by
  have cf : (prep C).CoinFree := EtMR.cf_seq2 (cf_rdL ..) (EtMR.cf_seq2 rfl (EtMR.cf_seq2 (coinFree_appendP ..) (EtMR.cf_seq2 rfl (EtMR.cf_seq2 (cf_frmL ..) (cf_frmL ..)))))
  rw [pre,run_parseM _ (by unfold Reserved;decide) _ (show (prep C).LoopFree from
    ⟨lf_rdL ..,trivial,loopFree_appendP ..,trivial,lf_frmL ..,lf_frmL ..⟩) cf _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl <;> (try simp [input,GGM.length_encodeTuple']) <;> omega)
    (by simp [input,GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  simp only [prep,run_seq,run_prim]
  rw [run_rdL (x:=1) (d:=39) (by decide) _ [3,4,5] [w,cmd,next] [] _ rfl (by decide) (by decide)
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl <;> omega) (by simp [ld,updApp,input]) (by simp [ld,updApp])]
  rw [run_appendP (by decide : (5:Fin 42)≠8)]
  rw [run_frmL_full 7 C [3,6] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp,Prim.apply] <;> omega)]
  rw [run_frmL 41 _ [7,4,5,2] _ (by decide) (by decide) (by
    intro i hi;simp at hi;rcases hi with rfl|rfl|rfl|rfl <;> simp [ld,updApp,clrL,Prim.apply,GGM.length_encodeTuple'] <;> omega)]
  simp [ld,updApp,clrL,Prim.apply,List.take_of_length_le hl]

def forward (S C : ℕ) : Prog 42 := frmL 5 C [2] ⨾ NumberKit.emitW 5 (List.replicate S true) ⨾
  frmL 41 (2*C+S+2) [5,3]
def select (S C : ℕ) : Prog 42 := .ifBit 1 (frmL 41 C [5,4]) (forward S C)
noncomputable def post (S C : ℕ) := parseM [1,2,3,4] (select S C) (C+2) (6*C+8)
theorem selection (S C : ℕ) (hit : Bool) (cmd next log : W)
    (hc : cmd.length≤C) (hn : next.length≤C) (hl : log.length≤C) :
    (post S C).run (encodeTuple [[hit],cmd,next,log])=
      PMF.pure (if hit then encodeTuple [[],log] else encodeTuple [NMAC.ComparePhase.request cmd S,next]) := by
  have f : (forward S C).CoinFree := EtMR.cf_seq2 (cf_frmL ..) (EtMR.cf_seq2 (NumberKit.coinFree_emitW ..) (cf_frmL ..))
  have cf : (select S C).CoinFree := by
    simpa only [select,CoinFree,coinFreeB,Bool.and_eq_true] using And.intro (cf_frmL (41:Fin 42) C [5,4]) f
  rw [post,run_parseM _ (by unfold Reserved;decide) _ (show (select S C).LoopFree from
    ⟨lf_frmL ..,lf_frmL ..,DHM.lf_emitW ..,lf_frmL ..⟩) cf _ _ _ rfl
    (by intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl <;> (try simp) <;> omega)
    (by simp [GGM.length_encodeTuple'];omega)]
  apply congrArg PMF.pure
  cases hit
  · simp only [select,run_ifBit,show hd (ld [1,2,3,4] [[false],cmd,next,log] (1:Fin 42))=false from rfl,
      Bool.false_eq_true,ite_false,forward,run_seq]
    rw [run_frmL_full 5 C [2] _ (by decide) (by decide) (by intro i hi;simp at hi;subst i;simpa [ld,updApp] using hc),
      NumberKit.run_emitW,run_frmL 41 _ [5,3] _ (by decide) (by decide) (by
        intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp,clrL,GGM.length_encodeTuple'] <;> omega)]
    simp [ld,updApp,clrL,NMAC.ComparePhase.request,encodeTuple_single]
  · simp only [select,run_ifBit,show hd (ld [1,2,3,4] [[true],cmd,next,log] (1:Fin 42))=true from rfl,ite_true]
    rw [run_frmL 41 _ [5,4] _ (by decide) (by decide) (by
      intro i hi;simp at hi;rcases hi with rfl|rfl <;> simp [ld,updApp] <;> omega)]
    simp [ld,updApp]

noncomputable def packet (S C N : ℕ) :=
  Carry.carry (pre C) (NoncePadTerminal.scan C N) (post S (2*C)) (18*C+12)

theorem check (S C N : ℕ) (w cmd next : W) (xs : List W)
    (hw : w.length≤C) (hc : cmd.length≤C) (hn : next.length≤C) (hl : (encodeTuple xs).length≤C)
    (count : xs.length≤N) (each : ∀ x∈xs,x.length≤C) :
    (packet S C N).run (encodeTuple [input w cmd next,encodeTuple xs])=
      PMF.pure (if w∈xs then encodeTuple [[],encodeTuple xs] else encodeTuple [NMAC.ComparePhase.request cmd S,next++encodeTuple xs]) := by
  rw [packet,Carry.run_carry_tuple _ _ _ _ _ _ _ (prepare C w cmd next _ hw hc hn hl)
    (by generalize encodeTuple xs=log at *;simp [GGM.length_encodeTuple'];omega),
    (NoncePadTerminal.scan_law C N w xs hw hl count each).2,PMF.pure_bind,selection S (2*C) _ _ _ _ (by omega) (by simp;omega) (by omega)]
  simp
end Foundations.NoncePadJournalGate
