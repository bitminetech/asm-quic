import Expected.QuicTPReadRegions

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)

/-- The exact postcondition for one call in a pair. Both calls share the
    observable instruction and nested call trace and the same return code. -/
structure Completed {S : Type} (cpu : Engine S) (p : Profile) (b : Buffers) (c : Children S)
    (mem : S → Bytes) (abi : S → Prop) (result : S → Address → Prop)
    (initial : S) (log : List (Observation c.Log)) (status : Nat) (t : S) : Prop where
  route : Route cpu p b c log initial t
  first : First cpu p b c initial t
  unique : ∀ u, First cpu p b c initial u → t = u
  restored : abi t
  returned : result t (BitVec.ofNat 64 status)
  kept : ∀ v : Address, untouched p b v → mem t v.toNat = mem initial v.toNat
  rollback : status ≠ 0 → ∀ v : Address, ¬ (b.scratch p).Contains v → mem t v.toNat = mem initial v.toNat
  exactBytes : outcome (view (mem initial) b.connection) (view (mem t) b.connection)
    (incomingWire b (mem initial)) status

end Quic.TPRead.Registered
