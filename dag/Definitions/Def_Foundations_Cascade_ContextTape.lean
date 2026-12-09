import Definitions.Def_Foundations_Cascade_ForwardPacket
import Definitions.Def_Foundations_NMAC_FreshTable

/-! # Persistent cascade simulator tapes

The packet contains the sampled level and node ordinal followed by the
prefix-free history and the node table. The history uses the same three
fields as the fresh-answer writer. The node table uses the lookup machine's
tagged records. Only the initial state has an empty representation.
-/
namespace Foundations.Cascade.ContextTape
open SigabaNeo SigabaNeo.Tape.Prog NMAC LazyChildren LazySim
open CacheLookup RedLookup GGM NodeDispatch ForwardPacket

private theorem entry_inj : Function.Injective encE := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simpa [encE,encodeTuple_injective.eq_iff] using h

private theorem table_inj : Function.Injective tableWord :=
  fun _ _ h => (List.map_injective_iff.mpr entry_inj) (encodeTuple_injective h)

private theorem pack_inj : Function.Injective payload := by
  rintro (u|(_|a)) (v|(_|b)) h <;> simp_all [payload,table_inj.eq_iff,children]
  exact (List.map_injective_iff.mpr (fun ⟨a,b⟩ ⟨c,d⟩ h => by simpa using h)) h

private theorem nodes_inj : Function.Injective encoded := by
  intro a b h
  unfold encoded tagged nodes at h
  simp only [List.map_map] at h
  apply (List.map_injective_iff.mpr _ ) h
  rintro ⟨u,v⟩ ⟨u',v'⟩ hh
  simpa only [Function.comp_apply,Prod.mk.injEq,encodeTuple_injective.eq_iff,pack_inj.eq_iff] using hh

private theorem hist_inj (T : ℕ) : Function.Injective (FreshTable.enc T) := by
  intro a b h
  have hc : FreshTable.cache a=FreshTable.cache b :=
    (List.cons.inj (encodeTuple_injective h)).1
  apply (List.map_injective_iff.mpr _) (table_inj hc)
  rintro ⟨u,v⟩ ⟨u',v'⟩ hh
  simpa [encodeTuple_injective.eq_iff] using hh

def code (T : ℕ) (ctx : Context) := encodeTuple [unary ctx.1.1,unary ctx.1.2,
  FreshTable.enc T ctx.2.1,tableWord (encoded ctx.2.2)]

theorem code_inj (T : ℕ) : Function.Injective (code T) := by
  have hu : Function.Injective unary := fun a b h => by simpa [unary] using congrArg List.length h
  rintro ⟨⟨w,i⟩,hist,ns⟩ ⟨⟨w',i'⟩,hist',ns'⟩ hh
  simpa [code,encodeTuple_injective.eq_iff,hu.eq_iff,(hist_inj T).eq_iff,
    table_inj.eq_iff,nodes_inj.eq_iff,and_assoc] using hh

/-- Used only to state the law of resumption on correctly encoded words. -/
noncomputable def read (T : ℕ) := Function.invFun (code T)

theorem read_code (T : ℕ) : Function.LeftInverse (read T) (code T) :=
  Function.leftInverse_invFun (code_inj T)

def persistent (T : ℕ) : PrivateState.Private → Word
  | none => []
  | some ctx => code T ctx

theorem phase_separation (T : ℕ) (st : PrivateState.Private) (answer mid : Word) :
    persistent T st ≠ encodeTuple [answer,mid] := by
  cases st with
  | none =>
    change encodeTuple [] ≠ encodeTuple [answer,mid]
    simp [encodeTuple_injective.eq_iff]
  | some ctx => simp [persistent,code,encodeTuple_injective.eq_iff]

def bound (p : PrefixFreePRF.Params) (T I : ℕ) := 2*(p.maxBlocks+I+FreshTable.bound p T+
  T*(2*nodeBound p.maxBlocks p.blockLen p.outLen T+1))+5

theorem code_length (p : PrefixFreePRF.Params) (T I : ℕ) (ctx : Context)
    (hw : ctx.1.1≤p.maxBlocks) (hi : ctx.1.2≤I)
    (hh : Cap.Good p T ctx.2.1) (hn : NodesOK p.maxBlocks p.blockLen p.outLen T ctx.2.2) :
    (code T ctx).length+1 ≤ bound p T I := by
  have ht : (encoded ctx.2.2).length≤T := by simpa [encoded,tagged,nodes] using hn.1
  have ht' := (length_tableWord _ _ (node_entries hn)).trans (Nat.mul_le_mul_right _ ht)
  have hh' := FreshTable.enc_length p T _ hh
  rw [code,PRFMAC.length_four]
  simp only [unary,List.length_replicate]
  unfold encoded
  unfold bound
  omega

theorem host_step (s k n ell s' t1 t2 T : ℕ) (f : Impl PRF.sig)
    (V : Word → Word) (o : Fin 1) (q : Word) (st : PrivateState.Private) :
    (prepare ell t1 t2 n (code T) q st).bind (fun z =>
      localStep s k n ell s' T f q (ForwardReduction.hostAnswer n V z.1) (read T z.2)) =
      BoundedDispatch.oracle s k n ell s' t1 t2 T f V (o,q) st :=
  step _ _ _ _ _ _ _ _ _ _ _ (read_code T) _ _ _ _

end Foundations.Cascade.ContextTape
