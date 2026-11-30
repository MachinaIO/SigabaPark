import Definitions.Def_Foundations_SigChallengeIDLaws

open Foundations SigabaNeo Foundations.SigChallengeID

theorem solution
    (p : ID.Params) (n N : ℕ) (pw : Word) (G S V : Machine) (hv : V.Deterministic)
    (atk : ID.Attack) (s : ID.GameState) (vk sk commitment : Word) :
    let I := implementation p n N pw G S V hv
    ID.oracle p I atk vk sk (4,commitment) s =
      if ID.mayOpenVerifier atk s then
        (uniformWord n).map (fun c =>
          (encodeTuple [unary s.verifiers.length,c],
            { s with verifiers := s.verifiers ++ [some (c,s.impersonating)],
                     attempts := if s.impersonating then s.attempts+1 else s.attempts }))
      else PMF.pure ([],s) := by
  intro I
  by_cases enabled : ID.mayOpenVerifier atk s = true
  · simp (config := {decide := true}) only [ID.oracle,enabled,if_true,ite_true,ite_false,
      Prod.fst,Prod.snd]
    rw [show ID.verify1 p I vk commitment = _ from uniform_challenge p n N pw G S V hv vk commitment,
      PMF.map_comp]
    rfl
  · simp (config := {decide := true}) [ID.oracle,enabled]
