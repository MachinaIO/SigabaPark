import Definitions.Def_Foundations_MerkleTree_WordPattern
import Definitions.Def_Foundations_PKEHeaderRelay
import Definitions.Def_Foundations_Impl_EtM

/-! §12.7. Recognize canonical associated-data encryption and decryption
queries on tapes before forwarding. The recognizer rejects truncated fields,
trailing fields, incorrect header widths and inadmissible message lengths. -/
namespace Foundations.PKE.HeaderAdmission
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing
open MerkleTree.MTP.Pattern
abbrev W := List Bool

def shape (ns : List ℕ) := tuple (ns.map fun n => List.replicate n none)
theorem shape_iff (ns : List ℕ) (x : W) : fits (shape ns) x = true ↔
    ∃ ws : List W, ws.map List.length=ns ∧ x=encodeTuple ws := by
  induction ns generalizing x with
  | nil =>
    cases x <;> simp [shape,tuple,fits,encodeTuple_nil]
  | cons n ns ih =>
    change fits (frame (List.replicate n none) ++ shape ns) x = true ↔ _
    rw [frame_iff]
    constructor
    · rintro ⟨w,t,hw,ht,rfl⟩
      obtain ⟨ws,hs,rfl⟩ := (ih _).1 ht
      exact ⟨w::ws,by simp [(wild_iff ..).1 hw,hs],rfl⟩
    · rintro ⟨_|⟨w,ws⟩,hw,rfl⟩
      · simp at hw
      · obtain ⟨ha,hb⟩ := List.cons.inj hw
        exact ⟨w,encodeTuple ws,(wild_iff ..).2 ha,(ih _).2 ⟨ws,hb,rfl⟩,rfl⟩

def encPatterns (p : Params) (D : ℕ) := (p.msgLens.sort (· ≤ ·)).map fun n => shape [n,n,D]
def decPatterns (Q D : ℕ) := (List.range (Q+1)).map fun n => shape [n,D]

theorem enc_law (p : Params) (D : ℕ) (x : W) :
    ((encPatterns p D).any fun pat => fits pat x) = (HeaderRelay.admit p D x).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [encPatterns,List.any_map,Function.comp_def,List.any_eq_true,Finset.mem_sort,shape_iff]
  constructor
  · rintro ⟨n,hn,ws,hl,rfl⟩
    obtain _|⟨m,_|⟨v,_|⟨d,_|⟨_,_⟩⟩⟩⟩ := ws <;> simp at hl
    obtain ⟨hm,hv,hd⟩ := hl
    have h₀ : IsMsg p m := by change m.length ∈ p.msgLens; rwa [hm]
    have h₁ : IsMsg p v := by change v.length ∈ p.msgLens; rwa [hv]
    simp [HeaderRelay.admit,show decodeArgs 3 (encodeTuple [m,v,d])=_ from CPACipher.decodeArgs_encodeTuple [m,v,d],h₀,h₁,hm,hv,hd]
  · cases hh : HeaderRelay.admit p D x with
    | none => simp [hh]
    | some a =>
      obtain ⟨m,v,d⟩ := a
      obtain ⟨hm,hv,he,hd⟩ := HeaderRelay.admissible p D hh
      intro _
      unfold HeaderRelay.admit at hh
      cases hx : decodeArgs 3 x with
      | none => simp [hx] at hh
      | some ws =>
        obtain _|⟨m',_|⟨v',_|⟨d',_|⟨_,_⟩⟩⟩⟩ := ws <;> simp [hx] at hh
        obtain ⟨_,rfl,rfl,rfl⟩ := hh
        exact ⟨_,hm,_,by simp [he,hd],(EtM.decodeArgs_some hx).2.symm⟩

theorem dec_law (Q D : ℕ) (x : W) (hx : x.length≤Q) :
    ((decPatterns Q D).any fun pat => fits pat x) = (HeaderRelay.decFields D x).isSome := by
  apply Bool.eq_iff_iff.mpr
  simp only [decPatterns,List.any_map,Function.comp_def,List.any_eq_true,List.mem_range,shape_iff]
  constructor
  · rintro ⟨n,_,ws,hl,rfl⟩
    obtain _|⟨c,_|⟨d,_|⟨_,_⟩⟩⟩ := ws <;> simp at hl
    simp [HeaderRelay.decFields,show decodeArgs 2 (encodeTuple [c,d])=_ from CPACipher.decodeArgs_encodeTuple [c,d],hl.2]
  · unfold HeaderRelay.decFields
    cases h : decodeArgs 2 x with
    | none => simp
    | some ws =>
      obtain _|⟨c,_|⟨d,_|⟨_,_⟩⟩⟩ := ws <;> simp
      intro hd
      have he := (EtM.decodeArgs_some h).2.symm
      have hh := he ▸ hx
      simp [ElGamalR.length_encodeTuple] at hh
      exact ⟨c.length,by omega,[c,d],by simp [hd],he⟩

def scan : List Pat → Prog 42
  | [] => nop 22
  | p::ps => probe p ⨾ .ifBit 22 (nop 22) (scan ps)

theorem scan_law (ps : List Pat) (s : Store 42) (h : s 21=[]) (f : s 22=[]) :
    run (scan ps) s = Function.update s 22 (if ps.any (fun p => fits p (s 0)) then [true] else []) := by
  induction ps with
  | nil => simp [scan,run_nop,← f]
  | cons p ps ih =>
    rw [scan,run_seq,run_probe _ _ h f,run_ifBit]
    cases hh : fits p (s 0) <;> simp [hh,hd,run_nop,f,show Function.update s 22 []=s from f ▸ Function.update_eq_self ..,ih]

theorem scan_flags (ps : List Pat) : (scan ps).LoopFree ∧ (scan ps).CoinFree := by
  induction ps with
  | nil => exact ⟨trivial,rfl⟩
  | cons p ps ih =>
    have h := cf_test p
    exact ⟨⟨⟨trivial,lf_test p,trivial⟩,trivial,ih.1⟩,
      by simpa [scan,probe,nop,CoinFree,coinFreeB] using And.intro h ih.2⟩

theorem scan_cost (ps : List Pat) : (scan ps).pcount ≤ 5*(ps.map List.length).sum+9*ps.length+1 := by
  induction ps with
  | nil => simp [scan,nop,pcount]
  | cons p ps ih =>
    have := pc_test p
    simp [scan,probe,nop,pcount] <;> omega

end Foundations.PKE.HeaderAdmission
