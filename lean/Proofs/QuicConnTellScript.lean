import Proofs.QuicConnTellRecordStep
import Proofs.QuicConnTellWalkResult
import Expected.QuicConnTellAllLog

namespace Quic.ConnTell.Registered
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Profile)
open Quic.Baseline

inductive Script where
  | steps (events : List Event)
  | query (j : NoticeSite)
  | notify (j : NoticeSite) (count key : Nat)
  | traversal (q : Request) (c : Cursor) (xs : List Stream) (tx : Nat → List Nat) (top : StreamFree.Shape)
  | seq (first second : Script)

structure Space (p : Profile) (slots : List (Nat × Address)) : Prop where
  action : ActionSpace p slots
  shared : CopySpace p slots
  visit : VisitSpace p slots

end Quic.ConnTell.Registered
