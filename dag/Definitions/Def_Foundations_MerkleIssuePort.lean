import Definitions.Def_Foundations_SigChallengeIDOptionalQuery
/-! # Online indexed signing at a tagged Merkle node
One tape port accepts a tag, a serialized indexed request and a local
certificate. Only a planted tag calls the challenger. The cache and the host
journal both survive the transaction. -/
namespace Foundations.MerkleIssuePort
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MRoutine ElGamalM
abbrev W := List Bool
def flag (b : Bool) : W := if b then [true] else []
def packet (plant : Bool) (req cert : W) := encodeTuple [flag plant,req,cert]
def pre (Q L : ℕ) : Prog 24 :=
  .prim (.copy 4 0) ⨾ rdN 19 4 5 2 ⨾ rdN 22 4 5 (Q+1) ⨾ rdN 3 4 5 (Q+1) ⨾
  frmN 21 22 Q ⨾ NumberKit.emitW 21 (List.replicate L true)
def post : Prog 24 := .ifBlank 19 (.prim (.copy 1 3)) (.prim (.copy 1 20)) ⨾
  .prim (.clear 3) ⨾ .prim (.clear 19) ⨾ .prim (.clear 20) ⨾ .prim (.clear 21)
def ready (tag : Bool) (req cert st : W) (L : ℕ) : Store 24 :=
  Function.update (Function.update (Function.update (Inline.layout (m:=21) (packet tag req cert) [] st) 3 cert)
    19 (flag tag)) 21 (MultiTapeTM.frame req++List.replicate L true)

theorem prepared (Q L : ℕ) (tag : Bool) (req cert st : W) (hr : req.length≤Q) (hc : cert.length≤Q) :
    (pre Q L).run (Inline.layout (m:=21) (packet tag req cert) [] st)=ready tag req cert st L := by
  simp only [pre,run_seq,run_prim]
  rw [run_rdN (o:=19) (x:=4) (d:=5) (by decide) (by decide) (by decide) (flag tag) (encodeTuple [req,cert]) 2 _
    (by simp [Prim.apply,Inline.layout,packet,encodeTuple_cons]) (by simp [Prim.apply,Inline.layout]) (by cases tag <;> decide)]
  rw [run_rdN (o:=22) (x:=4) (d:=5) (by decide) (by decide) (by decide) req (encodeTuple [cert]) (Q+1) _
    (by simp [encodeTuple_cons]) (by simp [Prim.apply,Inline.layout]) (by omega)]
  rw [run_rdN (o:=3) (x:=4) (d:=5) (by decide) (by decide) (by decide) cert [] (Q+1) _
    (by simp [encodeTuple_single]) (by simp [Prim.apply,Inline.layout]) (by omega)]
  all_goals rw [run_frmN (by decide) _ _ (by simpa [Prim.apply,Inline.layout] using hr),NumberKit.run_emitW]
  all_goals funext i;fin_cases i <;> simp [ready,flag,Prim.apply,Inline.layout]

theorem returned (tag : Bool) (req cert st reply : W) (L : ℕ) :
    post.run (Function.update (ready tag req cert st L) 20 reply)=
      Inline.layout (m:=21) (packet tag req cert) (if tag then reply else cert) st := by
  cases tag <;> funext i <;> fin_cases i <;>
    simp [post,run_seq,run_ifBlank,run_prim,Prim.apply,ready,flag,Inline.layout]

def budget (Q L S : ℕ) := 8*(Q+L+S+1)
noncomputable def port (Q L S : ℕ) := SigChallengeIDOptionalQuery.routine (0 : Fin 1) (pre Q L) post Q L (budget Q L S)
theorem sign {U : Type} (O : Fin 1 × W → StateT U PMF W) (Q L S : ℕ) (tag : Bool) (req cert st : W)
    (hr : req.length≤Q) (hc : cert.length≤Q) (hs : st.length≤S) :
    Relay.FwdRuns O (port Q L S) (Inline.layout (packet tag req cert) [] st) (fun u =>
      if tag then (O (0,req) u).map fun r => (Inline.layout (packet tag req cert) (r.1.take L) st,r.2)
      else PMF.pure (Inline.layout (packet tag req cert) cert st,u)) := by
  let v:=Inline.layout (m:=21) (packet tag req cert) [] st
  let w:=ready tag req cert st L
  have pl : (packet tag req cert).length≤budget Q L S := by cases tag <;> simp [packet,flag,GGM.length_encodeTuple',budget] <;> omega
  have fit : Fits v (fun _ => budget Q L S) := by
    intro i;simp only [v,Inline.layout];split_ifs <;> simp_all [budget] <;> omega
  have wl : Fits w (fun _ => budget Q L S) := by
    intro i;by_cases e : i=21
    · simp [e,w,ready,budget];omega
    by_cases k : i=19
    · cases tag <;> simp [k,w,ready,flag,budget] <;> omega
    by_cases a : i=3
    · simp [a,w,ready,budget];omega
    simpa [w,ready,Function.update_of_ne e,Function.update_of_ne k,Function.update_of_ne a,v] using fit i
  have er : w 19≠[] → SigChallengeIDOptionalQuery.Enabled w req Q L := fun _ => ⟨rfl,hr,rfl,rfl⟩
  have bounded (r : W) (hr : r.length≤L) : Fits (Function.update w (SigChallengeIDOptionalQuery.pins tOut) r) (fun _ => budget Q L S) := by
    intro i;by_cases e : i=SigChallengeIDOptionalQuery.pins tOut
    · simp [e,budget];omega
    simpa [Function.update_of_ne e] using wl i
  have p : (pre Q L).LoopFree ∧ (pre Q L).CoinFree := by
    exact ⟨⟨trivial,lf_rdN ..,lf_rdN ..,lf_rdN ..,lf_frmN ..,DHM.lf_emitW ..⟩,
      Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,Bool.and_eq_true_iff.mpr ⟨cf_frmN ..,NumberKit.coinFree_emitW ..⟩⟩⟩⟩⟩⟩
  have f : post.LoopFree ∧ post.CoinFree := ⟨⟨⟨trivial,trivial⟩,trivial,trivial,trivial,trivial⟩,rfl⟩
  have eq : (pre Q L).run v=w:=prepared Q L tag req cert st hr hc
  have ph:=SigChallengeIDOptionalQuery.runs O 0 (pre Q L) post Q L (budget Q L S) v req p f fit
    (eq ▸ wl) (eq ▸ er) (eq ▸ bounded)
  dsimp only at ph
  rw [eq,show SigChallengeIDOptionalQuery.pins tOut=(20:Fin 24) from rfl] at ph
  convert ph using 1 <;> try rfl
  funext u
  have blank : Function.update w 20 ([]:W)=w:=Function.update_eq_self 20 w
  have localR:=returned tag req cert st [] L
  change post.run (Function.update w 20 [])=_ at localR
  rw [blank] at localR
  cases tag
  · have dis : w 19=[] := rfl
    simp only [Bool.false_eq_true,ite_false,dis,ite_true]
    rw [localR];rfl
  · have en : w 19≠[] := by simp [w,ready,flag]
    simp only [ite_true,if_neg en]
    apply congrArg (fun f => (O (0,req) u).map f)
    funext z
    rw [show w=ready true req cert st L from rfl,returned]
    rfl
end Foundations.MerkleIssuePort
