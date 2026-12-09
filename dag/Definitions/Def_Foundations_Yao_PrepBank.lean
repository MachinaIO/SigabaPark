import Definitions.Def_Foundations_Yao_HybridLayout
import Definitions.Def_Foundations_Yao_PrepLoad

/-! Materialize the fixed-stride wire records from the loader's four fields.
Each record is addressed by the same wire number used by the circuit evaluator. -/
namespace Foundations.Yao.PrepBank
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Garbling GlueP ElGamalM GGMHM HybridRecords HybridLayout

def records (p : Params) (ι κ j : ℕ) (seed : List Bool) (v : ℕ → Bool) := pack j 0 (wires p ι κ seed v)
def bits (p : Params) (κ : ℕ) := width (2*κ) (blockWidth p κ)
def space (p : Params) (κ : ℕ) := nW p*(2*bits p κ+1)

theorem length_pack (j w : ℕ) (xs : List Wire) : (pack j w xs).length = xs.length := by
  induction xs generalizing w with
  | nil => rfl
  | cons r rs ih => simp [pack,ih]

theorem bound_pack {K I : ℕ} (j w : ℕ) (xs : List Wire)
    (h : ∀ r ∈ xs, r.keys.length = K ∧ r.ideal.length = I) : ∀ z ∈ pack j w xs, z.length = width K I := by
  induction xs generalizing w with
  | nil => simp [pack]
  | cons r rs ih =>
    intro z hz
    obtain h'|h' := List.mem_cons.mp hz
    · exact h' ▸ length_record j w r (h r (by simp)).1 (h r (by simp)).2
    · exact ih (w+1) (fun r hr => h _ (by simp [hr])) _ h'

theorem bank_bound (p : Params) (ι κ j : ℕ) (seed : List Bool) (v : ℕ → Bool) :
    (encodeTuple (records p ι κ j seed v)).length ≤ space p κ := by
  have hh := Glue.length_encodeTuple_le (records p ι κ j seed v) (bits p κ)
    (fun z hz => (bound_pack j 0 _ (good p ι κ seed v) z hz).le)
  simpa only [records,length_pack,wires,List.length_ofFn,space] using hh

def core (p : Params) (κ j N : ℕ) : Prog 42 :=
  mvL 2 5 (nW p) ⨾ mvL 4 5 (nW p*(κ+κ)) ⨾ program (2*κ) (blockWidth p κ) j 0 (nW p) ⨾
  frmL 41 (N+space p κ) [36,35,8]
noncomputable def machine (p : Params) (κ j N : ℕ) := parseM [3,36,35,5] (core p κ j N) (N+1) N

theorem cert (p : Params) (κ j N : ℕ) : (core p κ j N).LoopFree ∧ (core p κ j N).CoinFree := by
  have h := certified (2*κ) (blockWidth p κ) j 0 (nW p)
  have a := cf_mvL (2 : Fin 42) 5 (nW p)
  have b := cf_mvL (4 : Fin 42) 5 (nW p*(κ+κ))
  have c := cf_frmL (41 : Fin 42) (N+space p κ) [36,35,8]
  exact ⟨⟨lf_mvL ..,lf_mvL ..,h.1,lf_frmL ..⟩,by simp_all [core,CoinFree,coinFreeB]⟩

theorem run_machine (p : Params) (ι κ j N : ℕ) (f : Circuit) (x bank seed : List Bool)
    (hf : IsCircuit p f) (hx : IsInput p x) (hs : seed.length = OneShotSeed.count p κ)
    (hn : (encodeTuple [ClearWires.bank (f.wires x),encCircuit f,bank,seed]).length ≤ N) :
    (machine p κ j N).run (encodeTuple [ClearWires.bank (f.wires x),encCircuit f,bank,seed]) =
      PMF.pure (encodeTuple [encCircuit f,bank,encodeTuple (records p ι κ j seed (val f x))]) := by
  let rs := wires p ι κ seed (val f x)
  let c := encCircuit f
  let clear := ClearWires.bank (f.wires x)
  let s : Store 42 := ld [3,36,35,5] [clear,c,bank,seed]
  have len : rs.length = nW p := by simp [rs,wires]
  have hperm : (rs.map Wire.perm).length = nW p := by simpa using len
  have hkeys : (rs.flatMap Wire.keys).length = nW p*(κ+κ) := by
    have hh := honest_layout p ι κ seed (val f x) hs
    change seed.take (coinCount p κ) = rs.map Wire.perm ++ rs.flatMap Wire.keys at hh
    have hlen := congrArg List.length hh
    simp only [List.length_take,List.length_append,hperm,hs,OneShotSeed.count,coinCount] at hlen
    omega
  have he : seed = rs.map Wire.perm ++ (rs.flatMap Wire.keys ++ rs.flatMap Wire.ideal) := by
    have h := (List.take_append_drop (coinCount p κ) seed).symm
    rw [honest_layout p ι κ seed (val f x) hs,ideal_layout p ι κ seed (val f x) hs] at h
    simpa only [List.append_assoc] using h
  have hw := clear_layout p ι κ seed f x hf hx
  change rs.map Wire.clear = f.wires x at hw
  let u := Function.update (Function.update s (2 : Fin 42) (rs.map Wire.perm)) 5
    (rs.flatMap Wire.keys ++ rs.flatMap Wire.ideal)
  have hu : run (mvL 2 5 (nW p)) s = u := by
    rw [run_mvL (by decide)]
    simp [s,u,ld,updApp,he,← hperm]
  have hv : run (mvL 4 5 (nW p*(κ+κ))) u = streams rs [] s := by
    rw [run_mvL (by decide)]
    funext r
    by_cases h : r ∈ ([2,3,4,5,8] : List (Fin 42))
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [u,s,streams,ld,updApp,← hkeys,hw,clear]
    · simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
      obtain ⟨a,b,c,d,e⟩ := h
      simp [u,streams,a,b,c,d,e]
  have hz := hn
  change (encodeTuple [clear,c,bank,seed]).length ≤ N at hz
  simp only [PRFMAC.length_four] at hz
  have hb := bank_bound p ι κ j seed (val f x)
  change (encodeTuple (pack j 0 rs)).length ≤ space p κ at hb
  rw [machine,run_parseM _ (by unfold Reserved;decide) _ (cert ..).1 (cert ..).2 _ _ _ rfl
    (by intro w h; change w ∈ [clear,c,bank,seed] at h
        simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl|rfl <;> omega) hn]
  change PMF.pure (run (core p κ j N) s 41) = _
  have hr := run_program (2*κ) (blockWidth p κ) j 0 rs s [] (good p ι κ seed (val f x)) (by simp [s,ld,updApp])
  rw [len] at hr
  rw [core,run_seq,hu,run_seq,hv,run_seq,hr,run_frmL_full _ _ _ _ (by decide) (by decide) (by
    intro r hr; simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl <;> simp [streams,s,ld,updApp] <;> omega)]
  simp [streams,s,c,rs,records,ld,updApp]

theorem cost_machine (p : Params) (κ j N : ℕ) :
    (machine p κ j N).cost ≤ KM*(N+4*(8*(N+1)+2)+((2*nW p+1)+(2*(nW p*(κ+κ))+1)+
      (nW p*(3+3+7+(2*(2*κ)+1)+(2*blockWidth p κ+1)+(5*bits p κ+2))+1)+
      (3*(5*(N+space p κ)+2)+1))+2)^2 := by
  apply (cost_parseM_le _ (cert ..).1 ..).trans
  apply le_of_eq
  simp only [core,pcount,pcount_mvL,pcount_frmL,(certified ..).2.2,bits,List.length_cons,List.length_nil];ring

end Foundations.Yao.PrepBank
