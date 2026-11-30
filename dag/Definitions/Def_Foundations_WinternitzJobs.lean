import Definitions.Def_Foundations_WinternitzBatch

/-! # Constructing Winternitz chain jobs from the encoded counts and key words -/
namespace Foundations.WinternitzJobs
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open Foundations.Winternitz Foundations.WinternitzBatch Foundations.GlueP Foundations.GGMHM Foundations.ElGamalM

def regs (cs xs pre a : List Bool) : Store 42 := ld [1,2,3,4] [cs,xs,pre,a]

def one (pw : List Bool) (b : ℕ) : Prog 42 :=
  rdN 11 1 39 b ⨾ rdN 5 2 39 b ⨾ .prim (.copy 7 5) ⨾ putW 6 pw ⨾
  frmL 8 b [6,5] ⨾ frmL 10 b [7] ⨾ frmL 9 b [8,11,10] ⨾ frmL 3 b [9]

theorem lf_one (pw : List Bool) (b : ℕ) : (one pw b).LoopFree :=
  ⟨lf_rdN ..,lf_rdN ..,trivial,loopFree_putW ..,lf_frmL ..,lf_frmL ..,lf_frmL ..,lf_frmL ..⟩

theorem cf_one (pw : List Bool) (b : ℕ) : (one pw b).CoinFree := by
  have h1 := cf_rdN (11 : Fin 42) 1 39 b
  have h2 := cf_rdN (5 : Fin 42) 2 39 b
  have h3 := coinFree_putW (6 : Fin 42) pw
  have h4 := cf_frmL 8 b [6,5]
  have h5 := cf_frmL 10 b [7]
  have h6 := cf_frmL 9 b [8,11,10]
  have h7 := cf_frmL 3 b [9]
  simp only [CoinFree] at *
  simp [one,coinFreeB,h1,h2,h3,h4,h5,h6,h7]

set_option maxHeartbeats 1600000 in
theorem one_run (pw x cs xs pre a : List Bool) (c n d : ℕ) (hc : c≤d) (hx : x.length=n) :
    let b := width pw n d+1
    run (one pw b) (regs (MultiTapeTM.frame (unary c)++cs) (MultiTapeTM.frame x++xs) pre a) =
      regs cs xs (pre++MultiTapeTM.frame (job pw (c,x))) a := by
  let b := width pw n d+1
  let s := regs (MultiTapeTM.frame (unary c)++cs) (MultiTapeTM.frame x++xs) pre a
  let s1 := Function.update (Function.update s 11 (unary c)) 1 cs
  let s2 := Function.update (Function.update s1 5 x) 2 xs
  let s3 := Function.update (Function.update s2 7 x) 6 pw
  have h1 : run (rdN 11 1 39 b) s = s1 := by
    rw [run_rdN (by decide) (by decide) (by decide) (unary c) cs _ _ (by rfl) (by rfl) (by
      simp [b,width,WinternitzChainU.cap,unary];omega)]
    simp [s1,s,regs,ld,updApp]
  have h2 : run (rdN 5 2 39 b) s1 = s2 := by
    rw [run_rdN (by decide) (by decide) (by decide) x xs _ _ (by rfl) (by rfl) (by
      simp [b,width,WinternitzChainU.cap,hx];omega)]
    simp [s2,s1,s,regs,ld,updApp]
  let s4 := Function.update (clrL s3 [6,5]) 8 (encodeTuple [pw,x])
  have h4 : run (frmL 8 b [6,5]) s3=s4 := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl <;> simp [s3,s2,b,width,WinternitzChainU.cap,hx] <;> omega)]
    simp [s4,s3,s2,s1,s,regs,ld,updApp]
  let s5 := Function.update (clrL s4 [7]) 10 (MultiTapeTM.frame x)
  have h5 : run (frmL 10 b [7]) s4=s5 := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro i hi;obtain rfl := List.mem_singleton.mp hi
      simp [s4,clrL,s3,b,width,WinternitzChainU.cap,hx];omega)]
    simp [s5,s4,s3,s2,s1,s,regs,ld,updApp,clrL,encodeTuple_single]
  let s6 := Function.update (clrL s5 [8,11,10]) 9 (job pw (c,x))
  have h6 : run (frmL 9 b [8,11,10]) s5=s6 := by
    rw [run_frmL_full _ _ _ _ (by decide) (by decide) (by
      intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl <;>
        simp [s5,s4,s3,s2,s1,clrL,b,width,WinternitzChainU.cap,PRFMAC.length_two,hx,unary] <;> omega)]
    simp [s6,s5,s4,s3,s2,s1,s,regs,ld,updApp,clrL,job,WinternitzChainU.st]
  change run (one pw b) s=_
  rw [one,run_seq,h1,run_seq,h2,run_seq,run_prim,run_seq,run_putW]
  change run _ s3=_
  rw [run_seq,h4,run_seq,h5,run_seq,h6,run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro i hi;obtain rfl := List.mem_singleton.mp hi
    simpa [s6,b,width,job] using Nat.le_succ_of_le (WinternitzChainU.length_st pw x c n d hc hx))]
  funext i
  fin_cases i <;> first | rfl | simp [s6,s5,s4,s3,s2,s1,s,regs,ld,updApp,clrL,encodeTuple_single]

def pack (pw : List Bool) (b : ℕ) : ℕ → Prog 42
  | 0 => Prog.nop 3
  | k+1 => one pw b ⨾ pack pw b k

theorem pack_run (pw : List Bool) (n d : ℕ) (js : List Item) (pre a : List Bool)
    (hg : ∀ z∈js,z.1≤d ∧ z.2.length=n) :
    run (pack pw (width pw n d+1) js.length)
      (regs (countsWord (js.map Prod.fst)) (encodeTuple (js.map Prod.snd)) pre a) =
      regs [] [] (pre++encodeTuple (js.map (job pw))) a := by
  induction js generalizing pre with
  | nil => simp [pack,countsWord,encodeTuple_nil,run_nop]
  | cons z js ih =>
    obtain ⟨c,x⟩ := z
    obtain ⟨hc,hx⟩ := hg (c,x) (by simp)
    simp only [List.length_cons,pack,run_seq,List.map_cons,countsWord,encodeTuple_cons]
    rw [one_run _ _ _ _ _ _ _ _ _ hc hx]
    change run _ (regs (countsWord (js.map Prod.fst)) _ _ a)=_
    rw [ih _ (fun u hu => hg u (by simp [hu]))]
    simp [List.append_assoc]

theorem lf_pack (pw : List Bool) (b : ℕ) : ∀ K,(pack pw b K).LoopFree
  | 0 => trivial
  | k+1 => ⟨lf_one ..,lf_pack pw b k⟩

theorem cf_pack (pw : List Bool) (b : ℕ) : ∀ K,(pack pw b K).CoinFree
  | 0 => by rfl
  | k+1 => by
    have h := cf_one pw b
    have t := cf_pack pw b k
    simpa [pack,CoinFree,coinFreeB] using And.intro h t

def finish (w B : ℕ) : Prog 42 := LamportMap.nextP w ⨾ frmL 41 B [5,4,3,12]

theorem lf_finish (w B : ℕ) : (finish w B).LoopFree := ⟨⟨trivial,lf_rdN ..⟩,lf_frmL ..⟩
theorem cf_finish (w B : ℕ) : (finish w B).CoinFree := by
  have h := cf_rdN (5 : Fin 42) 3 39 (w+1)
  have h' := cf_frmL 41 B [5,4,3,12]
  simp only [CoinFree] at *
  simp [finish,LamportMap.nextP,Prog.nop,coinFreeB,h,h']

def format (pw : List Bool) (n d l K : ℕ) : Prog 42 :=
  let w := width pw n d
  pack pw (w+1) K ⨾ finish w (cap l w K+1)

theorem lf_format (pw : List Bool) (n d l K : ℕ) : (format pw n d l K).LoopFree :=
  ⟨lf_pack ..,lf_finish ..⟩
theorem cf_format (pw : List Bool) (n d l K : ℕ) : (format pw n d l K).CoinFree := by
  have h := cf_pack pw (width pw n d+1) K
  have h' := cf_finish (width pw n d) (cap l (width pw n d) K+1)
  simpa [format,CoinFree,coinFreeB] using And.intro h h'

noncomputable def prep (pw : List Bool) (n d l K : ℕ) :=
  let N := cap l (width pw n d) K
  parseM [1,2,4] (format pw n d l K) (N+1) N

set_option maxHeartbeats 1600000 in
theorem prep_run (pw : List Bool) (js : List Item) (a : List Bool) (n d l K : ℕ)
    (ha : a.length≤l) (hk : js.length=K) (hg : ∀ z∈js,z.1≤d ∧ z.2.length=n) :
    (prep pw n d l K).run (encodeTuple [countsWord (js.map Prod.fst),encodeTuple (js.map Prod.snd),a]) =
      PMF.pure (state a (js.map (job pw)) []) := by
  let w := width pw n d
  let N := cap l w K
  let cs := countsWord (js.map Prod.fst)
  let xs := encodeTuple (js.map Prod.snd)
  let ws := [cs,xs,a]
  let jobs := js.map (job pw)
  have hn : n≤w := by dsimp [w,width,WinternitzChainU.cap];omega
  have hd : d≤w := by dsimp [w,width,WinternitzChainU.cap];omega
  have hc : cs.length≤K*(2*w+1) := by
    apply (Glue.length_encodeTuple_le _ w ?_).trans (by simp [hk])
    intro u hu
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    simpa [unary] using (hg z hz).1.trans hd
  have hx : xs.length≤K*(2*w+1) := by
    apply (Glue.length_encodeTuple_le _ w ?_).trans (by simp [hk])
    intro u hu;obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu;rw [(hg z hz).2];exact hn
  have hh : (encodeTuple ws).length≤N := by
    simp [ws,N,cap,encodeTuple_cons,encodeTuple_nil,Nat.add_mul];omega
  have hw : ∀ z∈jobs,z.length≤w := by
    intro z hz;obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    exact WinternitzChainU.length_st pw i.2 i.1 n d (hg i hi).1 (hg i hi).2
  have hj := Glue.length_encodeTuple_le jobs w hw
  have hjl : jobs.length=K := by simp [jobs,hk]
  rw [hjl] at hj
  have ht : (encodeTuple jobs.tail).length ≤ (encodeTuple jobs).length := by
    cases jobs <;> simp [encodeTuple_cons]
  have hh' : (jobs.head?.getD []).length ≤ w := by
    cases h : jobs with
    | nil => simp
    | cons z zs => simpa using hw z (by simp [h])
  change (prep pw n d l K).run (encodeTuple ws)=_
  rw [prep,run_parseM _ (by unfold Reserved;decide) _ (lf_format ..) (cf_format ..) _ _ ws rfl
    (fun z hz => Nat.lt_succ_of_le ((LamportTapeHandler.component_le _ _ hz).trans hh)) hh]
  have e : ld [1,2,4] ws = regs cs xs [] a := by
    funext i
    fin_cases i <;> rfl
  rw [e,format,run_seq,← hk,pack_run pw n d js [] a hg,List.nil_append,hk]
  let s := regs [] [] (encodeTuple jobs) a
  have hnxt := WinternitzBatch.next_run w jobs s (by rfl) (by rfl) (by rfl) hw
  change PMF.pure (run (finish w (N+1)) s 41)=_
  rw [finish,run_seq,hnxt,run_frmL _ _ _ _ (by decide) (by decide) (by
    intro i hi;simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> simp [s,regs,ld,updApp,N,cap,Nat.add_mul] <;> omega)]
  simp [state,s,jobs,regs,ld,updApp,encodeTuple_nil]

theorem count_pack (pw : List Bool) (b : ℕ) : ∀ K,pcount (pack pw b K)=K*pcount (one pw b)+1
  | 0 => by simp [pack,Prog.nop,pcount]
  | k+1 => by simp only [pack,pcount,count_pack pw b k];ring

def unitCost (pw : List Bool) (b : ℕ) :=
  2*(8*b+2)+1+(pw.length+1)+7*(5*b+2)+4

theorem count_one (pw : List Bool) (b : ℕ) : pcount (one pw b)=unitCost pw b := by
  simp [one,pcount,pcount_rdN,pcount_putW,pcount_frmL,unitCost];ring

def prepCost (pw : List Bool) (n d l K : ℕ) :=
  let w := width pw n d
  let N := cap l w K
  KM*(N+3*(8*(N+1)+2)+(K*unitCost pw (w+1)+1+(8*(w+1)+4+(4*(5*(N+1)+2)+1)))+2)^2

theorem prep_cost (pw : List Bool) (n d l K : ℕ) : (prep pw n d l K).cost ≤ prepCost pw n d l K := by
  apply (cost_parseM_le _ (lf_format ..) _ _).trans (le_of_eq ?_)
  simp [format,finish,prepCost,count_pack,count_one,LamportMap.nextP,Prog.nop,pcount,pcount_rdN,pcount_frmL]
  <;> ring <;> simp

noncomputable def evaluate (p : Params) (k l K : ℕ) (G : Machine) :=
  (prep (owPw p k) p.len p.iters l K).andThenLin (chains p k l K G)

theorem evaluate_run (p : Params) (k l K : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f) (hn : 0<p.len)
    (a : List Bool) (js : List Item) (ha : a.length≤l) (hk : js.length=K)
    (hg : ∀ z∈js,z.1≤p.iters ∧ z.2.length=p.len) :
    (evaluate p k l K (g.machine IterOneWay.Alg.eval)).run
      (encodeTuple [countsWord (js.map Prod.fst),encodeTuple (js.map Prod.snd),a]) =
        PMF.pure (encodeTuple [a,encodeTuple (js.map (value f))]) := by
  rw [evaluate,Machine.run_andThenLin,prep_run _ _ _ _ _ _ _ ha hk hg,PMF.pure_bind,
    chains_run p k l K g f hf hfl hn a js ha hk hg]


theorem evaluate_lists (p : Params) (k l K : ℕ) (g : Impl IterOneWay.sig) (f : List Bool → List Bool)
    (hf : Lamport.Computes (owParams k p) g f) (hfl : LenPres p.len f) (hn : 0<p.len)
    (a : List Bool) (cs : List ℕ) (xs : List (List Bool)) (ha : a.length≤l) (hc : cs.length=K)
    (hx : xs.length=K) (hd : ∀ c∈cs,c≤p.iters) (hw : ∀ x∈xs,x.length=p.len) :
    (evaluate p k l K (g.machine IterOneWay.Alg.eval)).run
      (encodeTuple [countsWord cs,encodeTuple xs,a]) =
        PMF.pure (encodeTuple [a,encodeTuple (sigVals f xs cs)]) := by
  let js : List Item := (List.range K).map fun i => (cs.getD i 0,xs.getD i [])
  have hj : js.length=K := by simp [js]
  have h1 : js.map Prod.fst=cs := by
    apply List.ext_getElem (by simp [hj,hc])
    intro i h₁ h₂
    simp [js,List.getElem?_eq_getElem h₂]
  have h2 : js.map Prod.snd=xs := by
    apply List.ext_getElem (by simp [hj,hx])
    intro i h₁ h₂
    simp [js,List.getElem?_eq_getElem h₂]
  have h3 : js.map (value f)=sigVals f xs cs := by simp [js,sigVals,List.map_map,value,hc,Function.comp_def]
  have hg : ∀ z∈js,z.1≤p.iters ∧ z.2.length=p.len := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
    have hj := List.mem_range.mp hi
    simp only [List.getD_eq_getElem _ _ (hc ▸ hj),List.getD_eq_getElem _ _ (hx ▸ hj)]
    exact ⟨hd _ (List.getElem_mem _), hw _ (List.getElem_mem _)⟩
  simpa only [h1,h2,h3] using evaluate_run p k l K g f hf hfl hn a js ha hj hg

def factor (pw : List Bool) (n d l K : ℕ) :=
  let w := width pw n d
  let N := cap l w K
  let inner := KL*(w+d+WinternitzChainU.stepCost pw n w+WinternitzChainU.finCost w+1)^8
  500000*prepCost pw n d l K*(KL*(N+K+stepCost w N+LamportMap.finCost N+1)^8*inner^6)

set_option maxHeartbeats 1600000 in
theorem evaluate_cost (p : Params) (k l K : ℕ) (G : Machine) :
    (evaluate p k l K G).cost ≤ factor (owPw p k) p.len p.iters l K*G.cost^36 := by
  let pw := owPw p k
  let w := width pw p.len p.iters
  let N := cap l w K
  let M := WinternitzChainU.machine G pw p.len p.iters
  have h := WinternitzBatch.cost M l w K
  have hi := WinternitzChainU.machine_cost G pw p.len p.iters
  apply (Machine.cost_andThenLin_le_mul ..).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 500000 (prep_cost ..)) (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi 6)))).trans
  let A := KL*(N+K+stepCost w N+LamportMap.finCost N+1)^8
  let I := KL*(w+p.iters+WinternitzChainU.stepCost pw p.len w+WinternitzChainU.finCost w+1)^8
  let J := 500000*prepCost pw p.len p.iters l K
  change J*(A*(I*G.cost^6)^6) ≤ (J*(A*I^6))*G.cost^36
  rw [Nat.mul_pow,← pow_mul]
  simp [Nat.mul_assoc]

theorem evaluate_det (p : Params) (k l K : ℕ) (G : Machine) (hd : G.Deterministic) :
    (evaluate p k l K G).Deterministic := by
  apply Carry.deterministic_andThenLin
  · exact LamportEntryU.det_parse _ _ _ _ (cf_format ..)
  · exact WinternitzBatch.det _ (WinternitzChainU.deterministic G hd (owPw p k) p.len p.iters) l _ K

end Foundations.WinternitzJobs
