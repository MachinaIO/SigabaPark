import Definitions.Def_Foundations_PKEPublicComparison

/-! Boneh–Shoup §12.7, pp. 501–502, Definition 12.7. This standard-model
construction uses a fixed-width header inside the ordinary CCA plaintext.
Left and right messages receive the same header, preserving admissible length.
The simulator records ciphertext/header pairs. A repeated ciphertext with a
different header receives canonical rejection even though the ordinary CCA
oracle prohibits submitting that ciphertext again. -/
namespace Foundations.PKE.AuthenticatedHeader
open SigabaNeo Cslib
abbrev Word := List Bool
def pack (d m : Word) := d ++ m
def unpack (p : Params) (d : Word) (w : Word) : Word :=
  match w with
  | true :: z => if z.take d.length = d ∧ IsMsg p (z.drop d.length)
    then encResult (some (z.drop d.length)) else encResult none
  | _ => encResult none

theorem open_same (p : Params) (d m : Word) (hm : IsMsg p m) :
    unpack p d (encResult (some (pack d m))) = encResult (some m) := by
  simp [unpack,encResult,pack,hm]

theorem open_other (p : Params) (d d' m : Word) (hw : d.length=d'.length) (hn : d≠d') :
    unpack p d' (encResult (some (pack d m))) = encResult none := by
  simp [unpack,encResult,pack,← hw,hn]

variable (p src : Params) (I : Impl sig)

theorem decrypt_fixed {m d pk sk c : Word} (hc : Correct src I)
    (hk : (pk,sk) ∈ (keyGen src I).support) (hm : IsMsg src (pack d m))
    (hct : c ∈ (enc src I pk (pack d m)).support) :
    dec src I sk c = PMF.pure (encResult (some (pack d m))) := by
  calc
    _ = (dec src I sk c).map id := (PMF.map_id _).symm
    _ = _ := Glue.map_eq_pure_of_support _ _ _ fun _ h =>
      PublicComparison.decrypt_support src I hc hk hm hct h

abbrev Log := List (Word × Word)
def Witnessed (src : Params) (I : Impl sig) (pk : Word) (width : ℕ) (log : Log) : Prop :=
  ∀ c d, (c,d) ∈ log → d.length=width ∧ ∃ m, IsMsg src (pack d m) ∧
    c ∈ (enc src I pk (pack d m)).support

noncomputable def decrypt (d sk c : Word) := (dec src I sk c).map (unpack p d)
noncomputable def actual (log : Log) (d sk c : Word) :=
  if (c,d) ∈ log then PMF.pure [] else decrypt p src I d sk c
noncomputable def simulated (log : Log) (d sk c : Word) :=
  if (c,d) ∈ log then PMF.pure [] else
    if c ∈ log.map Prod.fst then PMF.pure (encResult none) else decrypt p src I d sk c

theorem decrypt_query {width : ℕ} {log : Log} {d sk pk c : Word}
    (hc : Correct src I) (hk : (pk,sk) ∈ (keyGen src I).support)
    (hw : d.length=width) (hl : Witnessed src I pk width log) :
    simulated p src I log d sk c = actual p src I log d sk c := by
  unfold simulated actual
  split_ifs with hp hc'
  · rfl
  · obtain ⟨⟨_,d'⟩, hmem, rfl⟩ := List.mem_map.mp hc'
    obtain ⟨hw',m,hm,hm'⟩ := hl _ _ hmem
    have hne : d' ≠ d := fun h => hp (h ▸ hmem)
    rw [decrypt,decrypt_fixed src I hc hk hm hm', PMF.pure_map,open_other _ _ _ _ (hw'.trans hw.symm) hne]
  · rfl

theorem correct {pk sk d m : Word} (hc : Correct src I)
    (hk : (pk,sk) ∈ (keyGen src I).support) (hs : IsMsg src (pack d m)) (hm : IsMsg p m) :
    (enc src I pk (pack d m)).bind (fun c => decrypt p src I d sk c) = PMF.pure (encResult (some m)) := by
  rw [← PMF.bind_const (enc src I pk (pack d m)) (PMF.pure (encResult (some m)))]
  apply Probability.PMF.bind_congr_on_support
  intro c h
  rw [decrypt,decrypt_fixed src I hc hk hs h,PMF.pure_map,open_same _ _ _ hm]

end Foundations.PKE.AuthenticatedHeader
