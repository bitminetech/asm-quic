import Expected.QuicDropSpaceRecordsBaseline
import Expected.QuicDiscardSpaceInput
import Expected.QuicDiscardSpaceSites

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.DropSpaceRecords (Request decode ring readWord Layout)
open Quic.Put24.Contract (Load Profile)

variable {pr : Profile} {l : Load pr}

def recordBuffers (p : Buffers) (d : Children l) : DropSpaceRecords.Registered.Buffers :=
  ⟨(d.load .records).actualEntry,p.state,p.extent,p.request,p.childSP pr,
    continuation (d.load .records)⟩

def recordInput (p : Buffers) (d : Children l) (m raw : Bytes) : DropSpaceRecords.Registered.Input :=
  let q := decode raw
  ⟨recordBuffers p d,mark m q,raw,q,ring m q⟩

def recordLayout (p : Buffers) (d : Children l) {m : Bytes} {q : Request}
    (a : Loan m p.extent q) : Layout q (ring m q) :=
  ⟨p.ram,p.input,(recordBuffers p d).stack pr,128 * (ring m q).capacity,
    readWord m 920,a.index⟩

/-- Borrow the parent's node, request and child stack for the retirement call. -/
def recordLoan (p : Buffers) (d : Children l) (exec : Address → Prop) :
    DropSpaceRecords.Registered.Loan :=
  let b := recordBuffers p d
  let readable := fun v => p.ram.Contains v ∨ p.input.Contains v ∨ (b.stack pr).Contains v
  let exclusive := fun v => p.ram.Contains v ∨ (b.frame pr).Contains v
  ⟨readable,exclusive,readable,exec,[]⟩

end Quic.DiscardSpace.Registered
