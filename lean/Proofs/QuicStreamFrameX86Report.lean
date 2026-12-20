import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86Errors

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

theorem reportExit (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 483)
    (ptr : s.regs.r14 = a.b.report) {x y : Address} (lo : s.regs.rax = x) (hi : s.regs.rdx = y) :
    ∃ t, Route engine os.profile a.b c ((reportLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 0 ∧ bytes t.mem = reported a.b (bytes s.mem) x y := by
  let u := inst483 s
  let v := inst486 u
  let w := inst490 v
  have g := e.geometry
  have r0 := at_inst483 e h.frame h.live h.pc
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,3,[(.write,s.regs.r14,8)]⟩] s u at r0
  rw [h.pc,ptr] at r0
  obtain ⟨fu,m1⟩ := store_at e h.frame (t := u) (w := x) (.inr (.inr (.inl g.firstCount)))
    (by rw [← lo,← ptr];rfl)
  have p1 : u.rip = a.b.entry+486 := by
    change s.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst486 e fu h.live p1
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r1
  change Path engine os.profile a.b [⟨u.rip,4,[(.write,s.regs.r14+8,8)]⟩] u v at r1
  rw [p1,ptr] at r1
  obtain ⟨fv,m2⟩ := store_at e fu (t := v) (w := y) (.inr (.inr (.inl g.lastCount)))
    (by rw [← hi,← ptr];rfl)
  have p2 : v.rip = a.b.entry+490 := by
    change u.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst490 e fv h.live p2
  have p3 : w.rip = a.b.entry+492 := by
    change v.rip+2 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst492 (s := w) e fv h.live p3
  have path : Path engine os.profile a.b (reportLog a.b) s (inst492 w) := by
    simpa [reportLog,observe,p2,p3] using r0.append (r1.append (r2.append r3))
  have target : w.rip+2+12 = a.b.entry+506 := by rw [p3];simp only [BitVec.add_assoc];rfl
  have canon : canonical (a.b.entry+506) = true :=
    (e.executable _ (g.site (d := 506) (by rw [size os];decide))).2
  rw [inst492,target,Cpu.setRipChecked,if_pos canon] at path
  have stored : bytes v.mem = reported a.b (bytes s.mem) x y := by
    rw [m2,m1];rfl
  exact ⟨_,.block path (reportScope e),
    ⟨fv,h.live,rfl,h.sp,h.ambient,h.bank.report g (savedBounds a) stored⟩,rfl,stored⟩

def blockedLog (b : Buffers) := deferLog b ++ reportLog b

theorem deferExit (e : Loaded l a) (c : Children Cpu) (h : ExitAt a s 479)
    (ptr : s.regs.r14 = a.b.report) :
    ∃ t, Route engine os.profile a.b c ((blockedLog a.b).map Observation.step) s t ∧
      Ready a t ∧ t.regs.rax = 0 ∧ bytes t.mem = reported a.b (bytes s.mem) 0 0 := by
  let u := inst479 s
  let v := inst481 u
  have r0 := at_inst479 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+481 := by
    change s.rip+2 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst481 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+483 := by
    change u.rip+2 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (deferLog a.b) s v := by
    simpa [deferLog,observe,h.pc,p1] using r0.append r1
  have f : ExitAt a v 483 := ⟨h.frame,h.live,p2,h.sp,h.ambient,h.bank⟩
  obtain ⟨t,run,ready,status,mem⟩ := reportExit e c f ptr (x := 0) (y := 0) rfl rfl
  rw [blockedLog,List.map_append]
  exact ⟨t,.append (.block path (deferScope e)) run,ready,status,mem⟩

end Quic.StreamFrame.X86_64
