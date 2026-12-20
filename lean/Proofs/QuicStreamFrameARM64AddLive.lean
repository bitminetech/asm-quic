import Proofs.QuicStreamFrameAddArea
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64RefAll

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

structure AtAdd {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (s : Arm64.State) : Prop where
  frame : Framed a s
  stage : Staging os.profile a.b fit (bytes a.initial.mem) (bytes s.mem) (saved a.initial)
  pair : RefPair os.profile a.b fit (bytes s.mem)
  pc : s.pc = a.b.child .append
  live : s.status = .Running
  sp : s.sp = childSP os.profile a.b
  link : reg s 30 = resume a.b .addRef
  packet : reg s 23 = a.b.packet
  report : reg s 25 = a.b.report
  count : reg s 26 = lengthValue a.b.q fit
  total : reg s 24 = frameSize a.b.q fit
  first : reg s 0 = a.b.packet
  second : reg s 1 = localPtr os.profile a.b 64
  ambient : s.vregs = a.initial.vregs ∧ reg s 18 = reg a.initial 18

theorem enterAdd (e : Loaded l a) (h : BeforeAdd a fit s) :
    let t := invoke a.b .addRef s
    Path engine os.profile a.b [callEvent a.b .addRef] s t ∧ AtAdd a fit t := by
  intro t
  have act := h.exitAt
  have path := invokePath .addRef e act.frame act.pc act.live
  have top : childSP os.profile a.b = a.b.fp os.profile := by
    rw [childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  exact ⟨path,act.frame,h.stage,h.pair,rfl,act.live,act.sp.trans top.symm,rfl,
    h.packet,h.report,h.count,h.total,h.first,h.second,act.ambient⟩

theorem AtAdd.usedWord (h : AtAdd a fit s) (e : Loaded l a) :
    s.mem.read64 (a.b.packet+48) = a.b.q.gate.referenceCount.toBitVec :=
  (Quic.TPWrite.ARM64.read_word _ _ (subvalid e.geometry.record e.geometry.usedRange)).trans
    (h.stage.ready.used e.geometry e.fields (fun _ ok => Quic.TPWrite.ARM64.read_word _ _ ok))

end Quic.StreamFrame.ARM64
