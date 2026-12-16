import Expected.QuicRecordGoneSites
import Expected.QuicRefLostContract

namespace Quic.RecordGone.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
variable {pr : Profile} {l : Load pr}

/-- The handler's executable region is part of the same installation.
    The record loop, arena and stack are disjoint from handler code. -/
structure Installed (pr : Profile) (p : Buffers) (r : Region) : Prop where
  valid : r.Valid
  arena : p.ram.Disjoint r
  stack : (p.stackRead pr).Disjoint r
  caller : (p.code pr).Disjoint r

def ackBuffers (p : Buffers) (d : Children l) : RefAcked.Registered.Buffers :=
  ⟨(d.load .ack).actualEntry,p.state,p.arg pr,p.childSP pr,continuation (d.load .ack),p.extent⟩

def lossBuffers (p : Buffers) (d : Children l) : RefLost.Registered.Buffers :=
  ⟨(d.load .loss).actualEntry,p.state,p.arg pr,p.childSP pr,continuation (d.load .loss),p.extent⟩

end Quic.RecordGone.Registered