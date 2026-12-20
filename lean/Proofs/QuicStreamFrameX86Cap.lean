import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86AfterPut

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

def capLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+116,8,[(.write,Field.cap p b,8)]⟩]

theorem capScope (e : Loaded l a) : Scoped os.profile a.b (capLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 116)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,Field.cap os.profile a.b,8)) (show writes os.profile a.b (Field.cap os.profile a.b) 8
        from Field.capWrite g))) ?_
  exact .empty

theorem setCap (e : Loaded l a) (fit : representable a.b.q)
    (h : Active a s 116) :
    ∃ t, Path engine os.profile a.b (capLog os.profile a.b) s t ∧
      Active a t 124 ∧ Staged a fit .streamID t := by
  have g := e.geometry
  have cap : s.regs.rsp = Field.cap os.profile a.b := by
    rw [h.sp,Field.cap,localPtr,show bodyStart os.profile = 0 by cases os <;> rfl]
    simp
  let t := inst116 s
  have r0 := at_inst116 e h.frame h.live h.pc
  have path : Path engine os.profile a.b (capLog os.profile a.b) s t := by
    have pc : s.rip = a.b.entry+116 := h.pc
    simpa [capLog,observe,Ea.addr,Ea.offset,Regs.get,pc,cap] using r0
  have pc : t.rip = a.b.entry+124 := by
    change s.rip+8 = _
    rw [h.pc,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := 8) (Field.capWrite g)
    (by rw [← cap];rfl)
  have bank := h.bank.setCapacity g (savedOutside a.initial os) mem
  exact ⟨t,path,⟨frame,pc,bank.tail,h.sp,h.arena,h.stream,h.request,h.packet,h.output,
    h.report,h.live,h.direction,h.ambient⟩,bank,by simp⟩

end Quic.StreamFrame.X86_64
