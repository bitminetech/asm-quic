import Proofs.QuicStreamFrameMark
import Expected.QuicStreamFrameARM64MarkCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64ThroughAdd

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

variable {fit : representable a.b.q}

structure AtMark {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (s : Arm64.State) : Prop where
  frame : Framed a s
  record : Recorded os.profile a.b fit (bytes a.initial.mem) (bytes s.mem)
  keep : Retained os.profile a.b fit (bytes s.mem) (saved a.initial)
  pc : s.pc = a.b.child .mark
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  link : reg s 30 = resume a.b .elicit
  report : reg s 25 = a.b.report
  count : reg s 26 = lengthValue a.b.q fit
  total : reg s 24 = frameSize a.b.q fit
  flags : reg s 0 = a.b.packet+40
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18

def markEntryLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+452,4,[]⟩,callEvent b .elicit]

theorem markEntryScope (e : Loaded l a) : Scoped os.profile a.b (markEntryLog os.profile a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 452) (by rw [size os];decide) (by decide) noAccess)
    (callScope e .elicit)

theorem enterMark (e : Loaded l a) (h : AfterAdd a fit s) :
    ∃ t, Path engine os.profile a.b (markEntryLog os.profile a.b) s t ∧ AtMark a fit t := by
  have act := h.exitAt
  let u := inst452 s
  let t := invoke a.b .elicit u
  have pc : s.pc = a.b.entry+452 := act.pc
  have next : u.pc = a.b.entry+456 := by
    change s.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl
  have pre := at_inst452 e act.frame act.live pc
  change Path engine os.profile a.b [⟨a.b.entry+452,4,[]⟩] s u at pre
  have path := invokePath .elicit (s := u) e act.frame next act.live
  have flags : reg t 0 = a.b.packet+40 := by
    change reg s 23+40 = _
    rw [h.packet]
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl];simp
  exact ⟨t,pre.append path,act.frame,h.record,h.keep,rfl,act.live,act.sp.trans top.symm,rfl,
    h.report,h.count,h.total,flags,act.ambient⟩

theorem AtMark.flagWord (h : AtMark a fit s) (e : Loaded l a) :
    s.mem.read64 (a.b.packet+40) = a.b.q.gate.packetFlags.toBitVec :=
  (Quic.TPWrite.ARM64.read_word _ _ (subvalid e.geometry.record e.geometry.flagRange)).trans
    (h.record.flags e.geometry e.fields (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok))

end Quic.StreamFrame.ARM64
