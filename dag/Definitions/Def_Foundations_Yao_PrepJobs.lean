import Definitions.Def_Foundations_Yao_PrepRowLaw
import Definitions.Def_Foundations_Yao_PrepRowCost

/-! Write the four physical gate jobs while consuming the eight consecutive
cached host answers. Scratch and record tapes are restored between rows. -/
namespace Foundations.Yao.PrepJobs
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP ElGamalM PrepWriter PrepRow PrepRowLaw

def step (κ : ℕ) (w : Writer) : Prog 42 := rdL 35 12 (κ+2) [20,21] ⨾
  (framed w).code 0 ⨾ .prim (.clear 20) ⨾ .prim (.clear 21)
def state (s : Store 42) (bank output : Word) := Function.update (Function.update s (35 : Fin 42) bank) 41 output
def loaded (s : Store 42) (l r tail : Word) := Function.update (updApp s [20,21] [l,r]) 35 tail

theorem run_step (κ : ℕ) (w : Writer) (s : Store 42) (l r tail : Word) (hl : l.length ≤ κ+1)
    (hr : r.length ≤ κ+1) (h35 : s 35 = encodeTuple [l,r] ++ tail) (h12 : s 12 = [])
    (h20 : s 20 = []) (h21 : s 21 = []) (h40 : s 40 = []) :
    run (step κ w) s = state s tail (s 41 ++ Turing.MultiTapeTM.frame (w.value (env (loaded s l r tail)))) := by
  have hd : run (rdL 35 12 (κ+2) [20,21]) s = loaded s l r tail := by
    apply run_rdL (by decide) _ _ _ _ s rfl (by decide) (by decide) _ h35 h12
    intro x hx; simp only [List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl|rfl <;> omega
  rw [step,run_seq,hd,run_seq,(framed w).run_code _ _ (by simp [loaded,updApp,h40]),QueryBytes.enc_zero,run_seq,run_prim,run_prim]
  funext i
  by_cases a : i=20 <;> by_cases b : i=21 <;> by_cases c : i=35 <;> by_cases d : i=41 <;>
    simp_all [loaded,state,put,framed,updApp,Prim.apply]

abbrev Pair := Bool × Bool
def order : List Pair := [(false,false),(false,true),(true,false),(true,true)]
def cache (h : Word → Word) (ι κ t : ℕ) (rows : List Pair) := rows.flatMap fun ab =>
  [(h (pt ι t ab.1 ab.2 false)).take (κ+1),(h (pt ι t ab.1 ab.2 true)).take (κ+1)]
def writes (pw : Word) (κ ι g t : ℕ) : List Pair → Prog 42
  | [] => nop 41
  | ab::rows => step κ (PrepRow.row pw κ ι g t ab.1 ab.2) ⨾ writes pw κ ι g t rows

theorem run_writes {p : Params} (ι κ k j : ℕ) (F : Word → Word → Word) (f : Circuit) (x bank seed : Word)
    (hs : seed.length = OneShotSeed.count p κ) (h : Word → Word)
    (hb : bank = HostBatch.reply h (κ+1) (HostBatch.points ι p.gates)) (t : Fin p.gates) (g : ℕ × ℕ)
    (rows : List Pair) (tail : Word) (s : Store 42) :
    let V := val f x
    let C : Fin (nW p) := ⟨p.inputs+1+t,by unfold nW;omega⟩
    let A : Fin (nW p) := ⟨rd p.inputs t g.1,(rd_lt ..).trans C.isLt⟩
    let D : Fin (nW p) := ⟨rd p.inputs t g.2,(rd_lt ..).trans C.isLt⟩
    let E := HybridBatch.seedEnv p ι κ F j f x bank seed
    let pw := PRF.paramsWord (prfParams k κ ι)
    s 3 = (data ι κ j seed V A).raw → s 4 = (data ι κ j seed V D).raw → s 5 = (data ι κ j seed V C).raw →
    s 35 = encodeTuple (cache h ι κ t rows) ++ tail → s 12=[] → s 20=[] → s 21=[] → s 40=[] →
    run (writes pw κ ι p.gates t rows) s = state s tail (s 41 ++
      encodeTuple (rows.map fun ab => (HybridBatch.entry E pw t g ab.1 ab.2).1)) := by
  intro V C A D E pw
  induction rows generalizing s with
  | nil =>
    intro _ _ _ h35 _ _ _ _
    simp only [cache,List.flatMap_nil,Prog.encodeTuple_nil,List.nil_append] at h35
    simp only [writes,run_nop,List.map_nil,Prog.encodeTuple_nil,List.append_nil,state]
    rw [← h35,Function.update_eq_self,Function.update_eq_self]
  | cons ab rows ih =>
    intro h3 h4 h5 h35 h12 h20 h21 h40
    let l := (h (pt ι t ab.1 ab.2 false)).take (κ+1)
    let r := (h (pt ι t ab.1 ab.2 true)).take (κ+1)
    let rest := encodeTuple (cache h ι κ t rows) ++ tail
    let u := loaded s l r rest
    have he : (PrepRow.row pw κ ι p.gates t ab.1 ab.2).value (env u) = (HybridBatch.entry E pw t g ab.1 ab.2).1 := by
      apply row_law ι κ k j F f x bank seed hs h hb t g ab.1 ab.2 (env u)
      all_goals simp [u,env,port,loaded,updApp,h3,h4,h5,h20,h21,l,r,V,C,A,D]
    have hcache : s 35 = encodeTuple [l,r] ++ rest := by
      simpa [cache,l,r,rest,Prog.encodeTuple_cons,Prog.encodeTuple_nil,List.append_assoc] using h35
    rw [writes,run_seq,run_step _ _ _ l r rest (List.length_take_le ..) (List.length_take_le ..) hcache h12 h20 h21 h40,he]
    rw [ih _ (by simp [state,h3]) (by simp [state,h4]) (by simp [state,h5]) (by simp [state,rest])
      (by simp [state,h12]) (by simp [state,h20]) (by simp [state,h21]) (by simp [state,h40])]
    funext i;by_cases a : i=35 <;> by_cases b : i=41 <;>
      simp [state,a,b,Prog.encodeTuple_cons,List.append_assoc]

def work (pw : Word) (κ ι g : ℕ) := 2*(8*(κ+2)+2)+1+2*PrepRowCost.budget pw κ ι g+2

theorem cert (pw : Word) (κ ι g t : ℕ) (rows : List Pair) :
    (writes pw κ ι g t rows).LoopFree ∧ (writes pw κ ι g t rows).CoinFree ∧
    pcount (writes pw κ ι g t rows) ≤ rows.length*work pw κ ι g+1 := by
  induction rows with
  | nil => exact ⟨trivial,rfl,by simp [writes,pcount,nop]⟩
  | cons ab rows ih =>
    let w := framed (PrepRow.row pw κ ι g t ab.1 ab.2)
    have a := cf_rdL (35 : Fin 42) 12 (κ+2) [20,21]
    have b := w.cf 0
    have hb := w.count 0
    have h := PrepRowCost.row_bound pw κ ι g t ab.1 ab.2
    change w.bound ≤ _ at h
    refine ⟨⟨⟨lf_rdL ..,w.lf _,trivial,trivial⟩,ih.1⟩,?_,?_⟩
    · change coinFreeB ((_ ⨾ w.code 0 ⨾ _ ⨾ _) ⨾ _) = true
      simp_all [CoinFree,coinFreeB]
    · change pcount (_ ⨾ w.code 0 ⨾ _ ⨾ _) + _ ≤ _
      simp only [pcount,pcount_rdL,List.length_cons,List.length_nil,work,Nat.add_mul,Nat.one_mul] at *
      omega

end Foundations.Yao.PrepJobs
