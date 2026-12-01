import Definitions.Def_Foundations_OAEPSnapshotSlot
import Definitions.Def_Foundations_OAEPCandidateTape

/-! # Reconstructing a candidate directly from two bindings in one cache
Both cursors start on the same serialized native cache. The first binding
supplies the seed address and the second supplies the address and the raw
reply actually sampled at that address. -/
namespace Foundations.OAEPCachePair
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing ElGamalM GGM GlueP GGMHM ROM

def pick (n : ℕ) (o x : Fin 42) : ℕ → Prog 42
  | 0 => rdN o x 39 (n+1)
  | j+1 => rdN o x 39 (n+1) ⨾ .prim (.clear o) ⨾ pick n o x j

theorem flags (n : ℕ) (o x : Fin 42) : ∀ j,(pick n o x j).LoopFree ∧ (pick n o x j).CoinFree
  | 0 => ⟨lf_rdN ..,cf_rdN ..⟩
  | j+1 => ⟨⟨lf_rdN ..,trivial,(flags n o x j).1⟩,Bool.and_eq_true_iff.mpr ⟨cf_rdN ..,
    Bool.and_eq_true_iff.mpr ⟨rfl,(flags n o x j).2⟩⟩⟩

theorem count (n : ℕ) (o x : Fin 42) (j : ℕ) : pcount (pick n o x j)≤(j+1)*(8*n+13) := by
  induction j with
  | zero => simp [pick,pcount_rdN];omega
  | succ j ih => simp only [pick,pcount,pcount_rdN,Nat.add_mul,one_mul] at *;omega

theorem picked (n : ℕ) (o x : Fin 42) (ox : o≠x) (od : o≠39) (xd : x≠39)
    (j : ℕ) (ws : List Word) (w : Word) (atJ : ws[j]?=some w) (s : Store 42)
    (hx : s x=encodeTuple ws) (ho : s o=[]) (hd : s 39=[]) (len : (encodeTuple ws).length≤n) :
    ∃ tail,run (pick n o x j) s=Function.update (Function.update s o w) x tail := by
  induction j generalizing ws s with
  | zero =>
    cases ws with
    | nil => simp at atJ
    | cons a l =>
      obtain rfl : a=w := by simpa using atJ
      refine ⟨encodeTuple l,?_⟩
      rw [pick,run_rdN ox od xd a (encodeTuple l) _ s hx hd
        (by simp [encodeTuple_cons,length_frame] at len;omega),ho,List.nil_append]
  | succ j ih =>
    cases ws with
    | nil => simp at atJ
    | cons a l =>
      have len' := len
      simp [encodeTuple_cons,length_frame] at len'
      rw [pick,run_seq,run_rdN ox od xd a (encodeTuple l) _ s hx hd (by omega),run_seq,run_prim]
      let t := Function.update s x (encodeTuple l)
      have e : (Prim.clear o).apply (Function.update (Function.update s o (s o++a)) x (encodeTuple l))=t := by
        funext k
        by_cases h : k=o
        · subst k;simp [Prim.apply,t,ox,ho]
        · simp [Prim.apply,t,h,Function.update_apply]
      rw [e]
      obtain ⟨tail,he⟩ := ih l (by simpa using atJ) t (by simp [t]) (by simp [t,ox,ho])
        (by simp [t,Ne.symm xd,hd]) (by omega)
      refine ⟨tail,he.trans ?_⟩
      funext k
      simp [t,Function.update_apply];split_ifs <;> rfl

def parse (n i j a b : ℕ) : Prog 42 :=
  .prim (.copy 7 0) ⨾ pick n 4 0 i ⨾ pick n 5 7 j ⨾
  rdN 1 4 39 (n+1) ⨾ rdN 2 5 39 (n+1) ⨾ rdN 6 5 39 (n+1) ⨾ rdN 3 5 39 (n+1) ⨾
  dropL 1 a ⨾ dropL 2 b

def prog (g : Bool) (n i j a b : ℕ) := parse n i j a b ⨾ OAEPCandidateTape.code g n
noncomputable def machine (g : Bool) (n i j a b : ℕ) := pM (prog g n i j a b) n

theorem safe (g : Bool) (n i j a b : ℕ) : (prog g n i j a b).LoopFree ∧ (prog g n i j a b).CoinFree := by
  constructor
  · exact ⟨⟨trivial,(flags ..).1,(flags ..).1,lf_rdN ..,lf_rdN ..,lf_rdN ..,lf_rdN ..,
      lf_dropL ..,lf_dropL ..⟩,(OAEPCandidateTape.flags ..).1⟩
  · simp only [prog,parse,Prog.CoinFree,Prog.coinFreeB,Bool.and_eq_true_iff]
    exact ⟨⟨trivial,(flags ..).2,(flags ..).2,cf_rdN ..,cf_rdN ..,cf_rdN ..,cf_rdN ..,
      cf_dropL ..,cf_dropL ..⟩,(OAEPCandidateTape.flags ..).2⟩

theorem law (g : Bool) (n i j a b : ℕ) (ws : List Word) (r s u v : Word)
    (hi : ws[i]?=some (encE (r,false,u))) (hj : ws[j]?=some (encE (s,false,v)))
    (len : (encodeTuple ws).length≤n) :
    (machine g n i j a b).run (encodeTuple ws)=PMF.pure
      (OAEPCandidateTape.join g (s.drop b) (OTP.xorWord (r.drop a) v)) := by
  have fit : ∀ (l : List Word) (z : Word),z∈l → z.length≤(encodeTuple l).length := by
    intro l
    induction l with
    | nil => simp
    | cons x l ih =>
      intro z hz
      simp [encodeTuple_cons,length_frame]
      rcases List.mem_cons.mp hz with rfl|h
      · omega
      · have := ih z h;omega
  have hri := (fit _ _ (List.mem_of_getElem? hi)).trans len
  have hsj := (fit _ _ (List.mem_of_getElem? hj)).trans len
  simp [encE,PRFMAC.length_three] at hri hsj
  let t := (Prim.copy (7:Fin 42) 0).apply (inputStore 0 (encodeTuple ws))
  have ti := picked n 4 0 (by decide) (by decide) (by decide) i ws _ hi t
    (by simp [t,Prim.apply,inputStore]) (by simp [t,Prim.apply,inputStore]) (by simp [t,Prim.apply,inputStore]) len
  obtain ⟨l,hl⟩ := ti
  let t' := Function.update (Function.update t 4 (encE (r,false,u))) 0 l
  obtain ⟨m,hm⟩ := picked n 5 7 (by decide) (by decide) (by decide) j ws _ hj t'
    (by simp [t',t,Prim.apply,inputStore]) (by simp [t',t,Prim.apply,inputStore]) (by simp [t',t,Prim.apply,inputStore]) len
  rw [machine,run_pM _ (safe ..).1 (safe ..).2 _ _ len]
  simp only [prog,parse,run_seq,run_prim]
  change PMF.pure ((run (OAEPCandidateTape.code g n) _) 41)=_
  rw [hl,hm]
  rw [run_rdN (by decide : (1:Fin 42)≠4) (by decide) (by decide) r (encodeTuple [[false],u]) _ _
    (by simp [t',encE,encodeTuple_cons]) (by simp [t',t,Prim.apply,inputStore]) (by omega)]
  rw [run_rdN (by decide : (2:Fin 42)≠5) (by decide) (by decide) s (encodeTuple [[false],v]) _ _
    (by simp [encE,encodeTuple_cons]) (by simp [t',t,Prim.apply,inputStore]) (by omega)]
  rw [run_rdN (by decide : (6:Fin 42)≠5) (by decide) (by decide) [false] (encodeTuple [v]) _ _
    (by simp [encodeTuple_cons]) (by simp [t',t,Prim.apply,inputStore]) (by simp;omega)]
  rw [run_rdN (by decide : (3:Fin 42)≠5) (by decide) (by decide) v [] _ _
    (by simp [encodeTuple_single]) (by simp [t',t,Prim.apply,inputStore]) (by omega)]
  cases g <;> simp [OAEPCandidateTape.code,OAEPCandidateTape.layout,run_seq,run_prim,Prim.apply,run_putW,
    run_mvL (by decide : (41 : Fin 42)≠1),run_mvL (by decide : (41 : Fin 42)≠2),
    run_dropL,t',t,inputStore,OAEPCandidateTape.join,OAEPTranscriptInverse.oaep,
    OAEPTranscriptInverse.plus,OAEPData.word,OTP.xorWord,
    List.take_of_length_le (show (s.drop b).length≤n by simp;omega),
    List.take_of_length_le (show (carryOp OTP.xorOp (r.drop a) v).2.length≤n by rw [length_carryOp];simp;omega)]
theorem uniform : ∃ K d : ℕ,∀ (g : Bool) (n i j a b : ℕ),
    (machine g n i j a b).cost≤K*(1+n+i+j+a+b)^d := by
  refine ⟨KM*200^2,4,?_⟩
  intro g n i j a b
  let X := 1+n+i+j+a+b
  have lin : X≤X^2 := Nat.le_self_pow (by decide) _
  have small : i+1≤X ∧ j+1≤X ∧ 8*n+13≤13*X := by dsimp [X];omega
  have pickI := (count n 4 0 i).trans (Nat.mul_le_mul small.1 small.2.2)
  have pickJ := (count n 5 7 j).trans (Nat.mul_le_mul small.2.1 small.2.2)
  have total : n+pcount (prog g n i j a b)+1≤200*X^2 := by
    have eq : X*(13*X)=13*X^2 := by ring
    rw [eq] at pickI pickJ
    cases g <;> simp only [prog,parse,OAEPCandidateTape.code,OAEPCandidateTape.layout,ite_true,
      Bool.false_eq_true,ite_false,pcount,pcount_rdN,pcount_dropL,pcount_putW,pcount_mvL,
      List.length_replicate] <;> dsimp [X] at * <;> omega
  apply (cost_pM_le _ (safe ..).1 _).trans
  calc _ ≤ KM*(200*X^2)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left total _)
       _ = _ := by change _= _ * X^4;ring
end Foundations.OAEPCachePair
