import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64AddRun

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

variable {fit : representable a.b.q} {t : Arm64.State}

structure AfterAdd {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Arm64.State) : Prop where
  exitAt : ExitAt a t 452
  record : Recorded os.profile a.b fit (bytes a.initial.mem) (bytes t.mem)
  keep : Retained os.profile a.b fit (bytes t.mem) (saved a.initial)
  packet : reg t 23 = a.b.packet
  report : reg t 25 = a.b.report
  count : reg t 26 = lengthValue a.b.q fit
  total : reg t 24 = frameSize a.b.q fit

theorem AtAdd.back (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a)
    (run : AddRef.ARM64.Run (a.b.child .append) s t) : AfterAdd a fit t := by
  have g := e.geometry
  have grant := h.granted e z
  obtain ⟨write,frame⟩ := h.effect e z run
  have saved := h.stage.keep.packet g frame
  have record := h.stage.ready.append g write frame
  have abi : AddRef.ARM64.returned := (addVerified os).callingConvention.2
  obtain ⟨pc,ambient,regs⟩ := abi _ _ _ grant run
  have f : Framed a t := by
    apply h.frame.extend
    rw [run.memory grant,AddRef.ARM64.afterCount,AddRef.ARM64.afterHigh,AddRef.ARM64.afterLow,
      h.location e,show AddRef.ARM64.packet s = a.b.packet from h.first]
    have cell {v : Address} (area : inside a.b.record v 8) (m : Arm64.Memory) (w : Address) :
        Quic.StreamAdvance.ARM64.MemoryFrame (Writable os.profile a.b) m (m.write64 v w) :=
      Quic.StreamAdvance.ARM64.MemoryFrame.word _ _ _ (fun _ hi => .inl (offset_in g.record area hi))
    have gate := h.stage.ready.wire.reach.1
    exact ((cell (g.slotLow gate) _ _).trans (cell (g.slotHigh gate) _ _)).trans (cell g.usedRange _ _)
  have sp : t.sp = a.b.fp os.profile := by
    have eq := congrArg Arm64.State.sp ambient
    change t.sp = s.sp at eq
    rw [eq,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl];simp
  have live : t.status = .Running := (congrArg Arm64.State.status ambient).trans h.live
  have vec : t.vregs = a.initial.vregs := (congrArg Arm64.State.vregs ambient).trans h.ambient.1
  refine ⟨⟨f,live,pc.trans h.link,sp,⟨vec,?_⟩,saved.bank⟩,record,saved,?_,?_,?_,?_⟩
  · exact (regs 18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.ambient.2
  · exact (regs 23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.packet
  · exact (regs 25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.report
  · exact (regs 26 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.count
  · exact (regs 24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.total

end Quic.StreamFrame.ARM64
