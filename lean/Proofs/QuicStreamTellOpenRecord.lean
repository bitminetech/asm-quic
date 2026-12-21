import Proofs.QuicStreamTellLift
import Proofs.QuicStreamTellListWrite

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (subvalid subinside written)
open Quic.Put24.Contract (Profile)

theorem recordField {b : Buffers} {p : Profile} {record : Address} {n d : Nat}
    (g : Geometry p b) (dst : inside b.list record n) (aligned : record.toNat % 8 = 0)
    (fit : d + 8 ≤ n) (multiple : d % 8 = 0) :
    inside b.list (record + BitVec.ofNat 64 d) 8 ∧ (record + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have v := subvalid g.list dst
  exact ⟨subinside dst (inside_offset v fit (by decide)),
    by have e := offset_nat v fit (by decide)
       dsimp only at e
       rw [e,Nat.add_mod,aligned,multiple]⟩

def openedHandles (m : HeapAlloc.Bytes) (record : Address) (q : Request) :=
  written (written m (record+16) q.stream) (record+24) q.connection

end Quic.StreamTell.Registered
