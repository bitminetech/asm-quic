import Expected.QuicDetectLossSites

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
variable {pr : Profile} {l : Load pr}

/-- The handler's executable region is part of the same installation.
    The detector, arena and stack are disjoint from handler code. -/
structure Installed (pr : Profile) (p : Buffers) (r : Region) : Prop where
  valid : r.Valid
  arena : p.ram.Disjoint r
  stack : (p.stackRead pr).Disjoint r
  caller : (p.code pr).Disjoint r

def workStart (pr : Profile) := localStart pr - 16
def Buffers.work (p : Buffers) (pr : Profile) := p.frameBase pr + BitVec.ofNat 64 (workStart pr)

def Buffers.lookupOut (p : Buffers) (pr : Profile) := p.work pr + 8

def retireBuffers (p : Buffers) (d : Children l) : RecordGone.Registered.Buffers :=
  ⟨(d.load .retire).actualEntry,p.state,p.work pr,p.childSP pr,continuation (d.load .retire),p.extent⟩

end Quic.DetectLoss.Registered
