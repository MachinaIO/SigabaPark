import Definitions.Def_Foundations_PKEHeaderReplay
import Definitions.Def_Foundations_RevocationTreeBatch

/-! Record both membership indices after successful forwarded encryption,
and compile the bounded replay classifier on the same shared tape layout. -/
namespace Foundations.PKE.HeaderReplay
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Turing AuthenticatedHeader HybridRelay ElGamalM

def recordP (C D : ℕ) : Prog 42 :=
  .prim (.copy 6 1) ⨾ .prim (.clear 5) ⨾ frmN 5 1 C ⨾ frmN 5 3 D ⨾ frmN 0 5 (2*C+2*D+2) ⨾ frmN 2 6 C

theorem record_law (C D : ℕ) (L : Log) (c d : List Bool) (s : Store 42)
    (hc : c.length≤C) (hd : d.length≤D)
    (h0 : s 0=pairLog L) (h1 : s 1=c) (h2 : s 2=cipherLog L) (h3 : s 3=d) :
    (recordP C D).run s 0 = pairLog (L++[(c,d)]) ∧
    (recordP C D).run s 2 = cipherLog (L++[(c,d)]) := by
  simp only [recordP,run_seq,run_prim,Prim.apply]
  rw [run_frmN (o:=5) (a:=1) (by decide) _ _ (by simpa [h1] using hc),
    run_frmN (o:=5) (a:=3) (by decide) _ _ (by simpa [h3] using hd),
    run_frmN (o:=0) (a:=5) (by decide) _ _ (by simp [h1,h3,length_frame];omega),
    run_frmN (o:=2) (a:=6) (by decide) _ _ (by simpa [h1] using hc)]
  simp [pairLog,cipherLog,h0,h1,h2,h3,entry,RevocationTree.Batch.encode_append,
    encodeTuple_cons,encodeTuple_nil]

theorem flags (W n : ℕ) : (check W n).LoopFree ∧ (check W n).CoinFree := by
  have lf := mapped_lf ix _ (lookup_lf W n)
  have cf := coinFree_mapP ix (lookup_coinFree W n)
  refine ⟨⟨trivial,trivial,trivial,lf,trivial,trivial,trivial,trivial,lf,trivial,trivial,trivial⟩,?_⟩
  simpa [check,CoinFree,coinFreeB] using cf

theorem record_flags (C D : ℕ) : (recordP C D).LoopFree ∧ (recordP C D).CoinFree := by
  refine ⟨⟨trivial,trivial,lf_frmN ..,lf_frmN ..,lf_frmN ..,lf_frmN ..⟩,?_⟩
  exact EtMR.cf_seq2 rfl (EtMR.cf_seq2 rfl (EtMR.cf_seq2 (cf_frmN ..) (EtMR.cf_seq2 (cf_frmN ..)
    (EtMR.cf_seq2 (cf_frmN ..) (cf_frmN ..)))))

theorem record_count (C D : ℕ) : pcount (recordP C D) ≤ 24*C+18*D+30 := by
  simp [recordP,pcount,pcount_frmN];omega

theorem compiled (W n M : ℕ) (s : Store 42) (hs : Fits s (fun _ => M)) :
    let P := check W n
    let K := 2*(n*(8*W+8)+4)+16
    P.compile.RunsWords [] s [] (K*(2*(M+K)+5)) (Cslib.ProbOracleComp.sample (P.denote s)) id (fun _ => []) := by
  intro P K
  have h := P.compile_runsWordsT (wf_of_lf _ (flags W n).1) [] (fun _ => M) s [] hs
  apply h.mono
  exact (timeBoundT_le_pcount _ (flags W n).1 _ (fun _ => le_rfl)).trans
    (Nat.mul_le_mul (count W n) (by gcongr;exact count W n))

end Foundations.PKE.HeaderReplay
