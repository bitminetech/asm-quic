import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64StatusSites

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

def statusLog (b : Buffers) : List Event :=
  [⟨b.entry+308,4,[]⟩]

theorem statusScope (e : Loaded l a) : Scoped os.profile a.b (statusLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 308)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


variable {fit : representable a.b.q} {es : ReaderLog}

structure CheckedReader {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Arm64.State) (code : Address) : Prop where
  exitAt : ExitAt a t (if code = 0 then 312 else 488)
  memory : ∃ prior, Setup os.profile a.b fit (bytes a.initial.mem) prior (saved a.initial) (stagedReader a.b.q fit) ∧
    LengthPair os.profile a.b fit prior ∧
    ReaderEffect a.b fit (bytes a.initial.mem) prior (bytes t.mem) code
  arena : reg t 27 = a.b.arena
  stream : reg t 20 = a.b.stream
  request : reg t 22 = a.b.request
  packet : reg t 23 = a.b.packet
  output : reg t 21 = a.b.output
  report : reg t 25 = a.b.report
  count : reg t 26 = lengthValue a.b.q fit
  total : reg t 24 = frameSize a.b.q fit

theorem checkReader (e : Loaded l a) (res : ReturnedReader a fit s es) :
    ∃ t, Path engine os.profile a.b (statusLog a.b) s t ∧ CheckedReader a fit t (reg s 0) := by
  have h := res.exitAt
  have path : Path engine os.profile a.b (statusLog a.b) s (inst308 s) :=
    at_inst308 e h.frame h.live h.pc
  rw [inst308] at path
  by_cases zero : reg s 0 = 0
  · have next : s.pc+4 = a.b.entry+312 := by rw [h.pc,BitVec.add_assoc];rfl
    rw [if_pos zero,next] at path
    refine ⟨_,path,?_,res.memory,res.arena,res.stream,res.request,res.packet,res.output,res.report,res.count,res.total⟩
    rw [if_pos zero]
    exact ⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩
  · have next : s.pc+180 = a.b.entry+488 := by rw [h.pc,BitVec.add_assoc];rfl
    rw [if_neg zero,next] at path
    refine ⟨_,path,?_,res.memory,res.arena,res.stream,res.request,res.packet,res.output,res.report,res.count,res.total⟩
    rw [if_neg zero]
    exact ⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩

end Quic.StreamFrame.ARM64
