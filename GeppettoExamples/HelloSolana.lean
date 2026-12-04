/-
  Examples.HelloSolana
  Pinocchio-style minimal lazy entrypoint that logs a greeting without parsing accounts.
-/
import Geppetto

namespace GeppettoExamples.HelloSolana

open LeanSVM
open Geppetto

def entrypoint (input : Ptr) : SolanaM Unit := do
  let _ ← Geppetto.Entrypoint.lazyHeader input
  Geppetto.Log.msg "Hello, Solana from Geppetto!"

end GeppettoExamples.HelloSolana
