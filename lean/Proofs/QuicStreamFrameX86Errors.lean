import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86ExitAt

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

theorem smallExit (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 494) :
    ∃ t, Route engine os.profile a.b c ((smallLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 1 ∧
      t.mem = s.mem := by
  let u := inst494 s
  have r0 := at_inst494 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+499 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst499 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (smallLog a.b) s (inst499 u) := by
    simpa [smallLog,observe,h.pc,p1] using r0.append r1
  have target : u.rip+2+5 = a.b.entry+506 := by rw [p1];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+506) = true :=
    (e.executable _ (e.geometry.site (d := 506) (by rw [size os];decide))).2
  rw [inst499,target,Cpu.setRipChecked,if_pos canon] at path
  exact ⟨_,.block path (smallScope e),⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

theorem invalidExit (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 501) :
    ∃ t, Route engine os.profile a.b c ((invalidLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 2 ∧
      t.mem = s.mem := by
  let u := inst501 s
  have r0 := at_inst501 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+506 := by
    change s.rip+5 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (invalidLog a.b) s u := by
    simpa [invalidLog,observe,h.pc] using r0
  exact ⟨_,.block path (invalidScope e),⟨h.frame,h.live,p1,h.sp,h.ambient,h.bank⟩,rfl,rfl⟩

end Quic.StreamFrame.X86_64
