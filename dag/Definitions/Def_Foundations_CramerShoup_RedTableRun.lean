import Definitions.Def_Foundations_CramerShoup_RedInstalled

/-! # Exact adaptive runs of all four concrete inlined reduction machines -/
namespace Foundations.CSM.TableRun
open SigabaNeo SigabaNeo.Tape.Prog Cslib Turing PacketCode RedTables Installed ChannelBudget
variable (C : CramerShoup.Comp)

private theorem qcap : (RedTables.query.get C)+1 ≤ nn C := by change inspectCap C+1 ≤ nn C; have := inspectCap_le C; unfold nn; omega
private theorem scap : (RedTables.setup.get C)+1 ≤ nn C := by change Nb C+1 ≤ nn C; unfold nn Nb Sz; omega
private theorem zcap : (RedTables.zero.get C)+1 ≤ nn C := by change 0+1 ≤ nn C; unfold nn Nb Sz; omega

private theorem caps_d (b : Bool) (i : Fin 4) : (cap (ddh b i)).get C+1 ≤ nn C := by
  fin_cases i <;> first | exact qcap C | exact zcap C | exact scap C
private theorem caps_k (b : Bool) (i : Fin 4) : (cap (kdf b i)).get C+1 ≤ nn C := by
  fin_cases i <;> first | exact qcap C | exact zcap C | exact scap C
private theorem caps_a (i : Fin 4) : (cap (ae i)).get C+1 ≤ nn C := by
  fin_cases i <;> first | exact qcap C | exact zcap C
private theorem caps_t (b : Bool) (i : Fin 6) : (cap (tcr b i)).get C+1 ≤ nn C := by
  fin_cases i <;> first | exact qcap C | exact zcap C

noncomputable def empty : Fin 0 × Word → StateT Unit PMF Word := fun x => x.1.elim0

theorem ddh_run (b : Bool) (t : ℕ) (A : Machine 2) (x : Word) :
    (ddhM b C t A).run x = ((redDriver C (3*C.P.width) A).runWith (oracle (ddh b) C t empty)
      x ([],())).map Prod.fst := by
  rw [Machine.run_eq_runWith _ empty x (),show (ddhM b C t A).runWith empty x () = _ from
    inlined (ddh b) C t empty (redDriver C (3*C.P.width) A) x () (caps_d C b),PMF.map_comp]; rfl

theorem kdf_run (b : Bool) (t : ℕ) (A : Machine 2) (x : Word) :
    (kdfM b C t A).run x = ((redDriver C (redKdfLen C) A).runWith (oracle (kdf b) C t empty)
      x ([],())).map Prod.fst := by
  rw [Machine.run_eq_runWith _ empty x (),show (kdfM b C t A).runWith empty x () = _ from
    inlined (kdf b) C t empty (redDriver C (redKdfLen C) A) x () (caps_k C b),PMF.map_comp]; rfl

theorem ae_run {U : Type} (host : Fin 2 × Word → StateT U PMF Word) (t : ℕ) (A : Machine 2) (x : Word) (u : U) :
    (aeM C t A).runWith host x u = ((redDriver C (pwC C).length A).runWith (oracle ae C t host)
      x ([],u)).map fun r => (r.1,r.2.2) :=
  inlined ae C t host _ x u (caps_a C)

theorem tcr_run {U : Type} (host : Fin 1 × Word → StateT U PMF Word) (b : Bool) (t : ℕ) (A : Machine 2) (x : Word) (u : U) :
    (tcrM b C t A).runWith host x u = ((WitnessDriver.driver C A).runWith (oracle (tcr b) C t host)
      x ([],u)).map fun r => (r.1,r.2.2) :=
  inlined (tcr b) C t host _ x u (caps_t C b)

end Foundations.CSM.TableRun
