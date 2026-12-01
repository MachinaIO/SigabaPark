import Definitions.Def_Foundations_MerklePrefixOracle

/-! # An adaptive Merkle key-oracle distinguisher
Inline the prefix-query routine into an arbitrary adaptive client. The host
receives the actual padded labels from the runtime path, and the client sees
the ordered tuple of their answers. A short path obeys the native PRF
challenger's input-length check. -/
namespace Foundations.MerklePrefixDistinguisher
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog Cslib Turing MerklePrefixOracle
open Yao.HostPoint (base)
def checked (D : ℕ) (h : W → W) (z : W) := if z.length=D+1 then h z else []
theorem interpreted (D l : ℕ) (h : W → W) (js : List ℕ) (q acc st : W) :
    ProbOracleComp.runWith (PRF.evalOracle (D+1) (fun z => PMF.pure (h z))) (effects D l js (base q acc st)) () =
      PMF.pure (base q (acc++answers D l (checked D h) js q) st,()) := by
  induction js generalizing acc with
  | nil => simp [effects,answers,ProbOracleComp.runWith_pure,encodeTuple_nil]
  | cons j js ih =>
    by_cases eq : (point D j q).length=D+1 <;>
      simp [effects,effect,Yao.HostBatch.effect,ProbOracleComp.runWith_bind,ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query,show (base q acc st) 0=q from rfl,PRF.evalOracle,checked,eq,
        PMF.pure_map,Yao.HostBatch.append_base,ih,answers,encodeTuple_cons,List.append_assoc]

def cap (d l : ℕ) := (d-1)*(2*l+1)
noncomputable def machine (w d l : ℕ) (A : Machine 1) :=
  let H:=batch (d*w) l A.time (widths w d)
  InlineFwd.fwdMachine (fun _ : Fin 1 => H) A [] H.time (cap d l)
noncomputable def client (w d l : ℕ) (h : W → W) (q : Fin 1 × W) (u : Unit) :=
  PMF.pure (answers (d*w) l (checked (d*w) h) (widths w d) q.2,u)

theorem length_reply (w d l : ℕ) (f : W → W) (q : W) :
    (answers (d*w) l f (widths w d) q).length≤cap d l := by
  apply (Glue.length_encodeTuple_le _ l (by
    intro z hz;obtain ⟨j,_,rfl⟩:=List.mem_map.mp hz;exact List.length_take_le ..)).trans
  simp [cap,widths]

theorem execution (w d l : ℕ) (h : W → W) (A : Machine 1) (x : W) :
    (machine w d l A).runWith (PRF.evalOracle (d*w+1) (fun z => PMF.pure (h z))) x () =
      A.runWith (client w d l h) x () := by
  let O:=PRF.evalOracle (d*w+1) (fun z => PMF.pure (h z))
  let J:=fun (q : Fin 1 × W) (s : Unit × Unit) =>
    (client w d l h q s.2).map (fun z => (z.1,(),z.2))
  have main : (machine w d l A).runWith O x ()=(A.runWith J x ((),())).map fun z => (z.1,z.2.2) := by
    apply InlineFwd.runWith_fwdMachine _ A [] _ _ O (fun _ : Unit => []) (fun _ => True) _
    · intro _;rfl
    · rintro i q ⟨⟩ hq _
      have r:=actual O w d l A.time q [] [] hq (by simp) (by simp)
      change Relay.FwdRuns O _ (base q [] []) (fun t => (J (i,q) ((),t)).map _)
      have e : (fun u : Unit => ProbOracleComp.runWith O (effects (d*w) l (widths w d) (base q [] [])) u) =
          (fun t => (J (i,q) ((),t)).map fun r => (Inline.layout q r.1 ([] : W) (m:=3),r.2.2)) := by
        funext u;cases u;rw [show O=PRF.evalOracle (d*w+1) (fun z => PMF.pure (h z)) from rfl,interpreted]
        simp [J,client,base,PMF.pure_map]
      rw [←e];exact r
    · intro i q s t hq _ z hz
      have eq : z=(answers (d*w) l (checked (d*w) h) (widths w d) q,(),t) := by simpa [J,client,PMF.pure_map] using hz
      exact ⟨trivial,eq ▸ length_reply ..⟩
    · trivial
    · rfl
  have eq:=ProbOracleComp.runWith_map_state (client w d l h) J (fun t : Unit => ((),t))
    (fun _ _ => rfl) (A.machine.runOracle A.time x) ()
  change (A.runWith _ x ()).map _=A.runWith _ x ((),()) at eq
  rw [main,←eq,PMF.map_comp];exact PMF.map_id _
end Foundations.MerklePrefixDistinguisher
