import Definitions.Def_Foundations_LamportUniformR

/-! # A tape entry adapter for the Lamport map loop -/
namespace Foundations.LamportEntryU
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Lamport Foundations.GlueP Foundations.ElGamalM Foundations.GGMHM

def cap (pw : List Bool) (n q l : ℕ) := 10*(pw.length+n+q*(2*n+1)+l+1)

def entry (pw : List Bool) (n b : ℕ) : Prog 42 :=
  LamportMap.nextP n ⨾ putW 6 pw ⨾ frmL 7 b [6,5] ⨾ frmL 41 b [7,2,3,4]

theorem lf (pw : List Bool) (n b : ℕ) : (entry pw n b).LoopFree :=
  ⟨⟨trivial,lf_rdN ..⟩,loopFree_putW ..,lf_frmL ..,lf_frmL ..⟩
theorem cf (pw : List Bool) (n b : ℕ) : (entry pw n b).CoinFree := by
  have a := cf_rdN (5 : Fin 42) 3 39 (n+1)
  have c := coinFree_putW (6 : Fin 42) pw
  have d := cf_frmL 7 b [6,5]
  have e := cf_frmL 41 b [7,2,3,4]
  simp only [CoinFree] at *
  simp [entry,LamportMap.nextP,Prog.nop,coinFreeB,a,c,d,e]

theorem entry_run (pw a : List Bool) (xs : List (List Bool)) (n q l : ℕ) (s : Store 42)
    (ha : a.length=l) (hx : xs.length=q) (hw : ∀ z∈xs,z.length=n)
    (h2 : s 2=a) (h3 : s 3=encodeTuple xs) (h4 : s 4=[]) (h5 : s 5=[])
    (h7 : s 7=[]) (h39 : s 39=[]) (h41 : s 41=[]) :
    run (entry pw n (cap pw n q l)) s 41 = LamportMap.state pw a xs [] := by
  let b := cap pw n q l
  have hh : (xs.headD []).length≤n := by cases xs with
    | nil => simp
    | cons x xs => simp [hw x (by simp)]
  have hh' : (xs.head?.getD []).length≤n := by cases xs <;> simpa using hh
  have lx := Glue.length_encodeTuple_eq xs n hw
  rw [hx] at lx
  have ht : (encodeTuple xs.tail).length ≤ (encodeTuple xs).length := by
    cases xs <;> simp [encodeTuple_cons,encodeTuple_nil]
  let u := Function.update (Function.update (Function.update s 5 (xs.headD [])) 3 (encodeTuple xs.tail)) 6 pw
  rw [entry,run_seq,LamportMap.next_run n xs _ h3 h5 h39 hw,run_seq,run_putW]
  change run (frmL 41 b _) (run (frmL 7 b _) u) 41 = _
  rw [run_frmL_full 7 b _ _ (by decide) (by decide) (by
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> simp [u,b,cap] <;> omega)]
  rw [run_frmL _ _ _ _ (by decide) (by decide) (by
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [u,b,cap,clrL,h7,h4,h2,ha,PRFMAC.length_two] <;> omega)]
  simp [LamportMap.state,u,clrL,h7,h41,h2,h4,encodeTuple_nil]

theorem count (pw : List Bool) (n b : ℕ) : pcount (entry pw n b) =
    (8*(n+1)+4)+(pw.length+1)+(2*(5*b+2)+1)+(4*(5*b+2)+1) := by
  simp [entry,LamportMap.nextP,Prog.nop,pcount,pcount_rdN,pcount_putW,pcount_frmL];ring

def clock (pw : List Bool) (n q l : ℕ) := 20*(pw.length+l+(q+1)*(2*n+1)+1)

noncomputable def mapper (G : Machine) (pw : List Bool) (n q l : ℕ) :=
  LamportMap.allMachine G pw n (clock pw n q l) q

theorem mapper_run (p : Params) (k : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Computes (owParams k p.len) g f) (hfl : ∀ x : List Bool,x.length=p.len → (f x).length=p.len)
    (a : List Bool) (xs : List (List Bool)) (q l : ℕ) (hl : a.length=l) (hq : xs.length=q)
    (hw : ∀ x∈xs,x.length=p.len) :
    (mapper (g.machine IterOneWay.Alg.eval) (owPw p k) p.len q l).run (LamportMap.state (owPw p k) a xs []) =
      PMF.pure (encodeTuple [a, encodeTuple (xs.map f)]) := by
  simpa [mapper,clock,LamportMap.bound,hl,hq] using LamportMap.all_run p k g f hf hfl a xs hw

theorem det_parse (ins : List (Fin 42)) (P : Prog 42) (b n : ℕ) (h : P.CoinFree) :
    (parseM ins P b n).Deterministic := by
  apply Kit.deterministic_machineC
  change (parseP ins P b).CoinFree
  have a := cf_rdL (0 : Fin 42) 39 b ins
  simpa [parseP,CoinFree,coinFreeB] using And.intro a h

theorem mapper_det (G : Machine) (hd : G.Deterministic) (pw : List Bool) (n q l : ℕ) :
    (mapper G pw n q l).Deterministic := by
  unfold mapper LamportMap.allMachine
  split_ifs
  · exact det_parse _ _ _ _ (LamportMap.zero_cf ..)
  · apply MLoop.deterministic_loopMachine _ _ _ hd
    · exact det_parse _ _ _ _ (LamportMap.step_cf ..)
    · exact det_parse _ _ _ _ (cf_frmL ..)

end Foundations.LamportEntryU
