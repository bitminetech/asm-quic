import Expected.QuicConnTellVisitEdit
import Expected.QuicConnTellLookupCall

namespace Quic.ConnTell.Registered
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamTell.Registered (Matches)

def bottom (S : Type) : Children S := ⟨Empty,fun _ _ _ => False,fun _ _ _ _ => False⟩

abbrev WalkEvent := Sum StreamAtLog (Sum VisitLog Empty)
abbrev WalkLog := List (Observation WalkEvent)
def walkWeight : WalkEvent → Nat := Sum.elim List.length (Sum.elim visitWeight Empty.elim)

def visitBudget (n : Nat) (x : Stream) (tx : Nat → List Nat) :=
  883 + 40*n + 2424*(tx x.index).length + 5014*x.queue.length + 8*(payload x).length

def walkBudget (tx : Nat → List Nat) : Nat → List Stream → Nat
  | _, [] => 2
  | n, x :: xs => (30 + visitBudget n x tx) + walkBudget tx (n+1) xs

/-- Each state of the traversal uses the actual arena left by its predecessor. -/
def Chain (p : Profile) (b : Buffers) (calls : Calls p) (z : VisitLinks p)
    (tx : Nat → List Nat) (q : Request) :
    Cursor → List Nat → List Stream → Bytes → Bytes → Prop
  | _, _, [], m, t => Matches b.extent (localBytes b t) (localBytes b m)
  | c, prior, x::xs, m, t =>
    let out := StreamTell.reference (call q x) (prepare c x)
    ∃ mid, VisitEffect p b calls z prior x xs tx q c m mid ∧
      Chain p b calls z tx q (advance out) (if out.freed then prior else prior ++ [x.index]) xs mid t

end Quic.ConnTell.Registered
