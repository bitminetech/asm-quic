import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Errors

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

abbrev blockedLog := deferLog

theorem deferExit (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 468)
    (ptr : reg s 25 = a.b.report) :
    ∃ t, Route engine os.profile a.b c ((deferLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 0 ∧ bytes t.mem = reported a.b (bytes s.mem) 0 0 := by
  let u := inst468 s
  have g := e.geometry
  have first : writes os.profile a.b a.b.report 8 := .inr (.inr (.inl g.firstCount))
  have last : writes os.profile a.b (a.b.report+8) 8 := .inr (.inr (.inl g.lastCount))
  have r0 := at_inst468 e h.frame h.live h.pc
    (h.frame.write e _ _ (by rw [ptr];exact first))
    (h.frame.write e _ _ (by rw [ptr];exact last))
  change Path engine os.profile a.b [⟨a.b.entry+468,4,[(.write,reg s 25,16)]⟩] s u at r0
  rw [ptr] at r0
  let mid := {s with mem := s.mem.write64 a.b.report 0}
  obtain ⟨fm,m1⟩ := store_at e h.frame (t := mid) (w := 0) first rfl
  obtain ⟨fu,m2⟩ := store_at e fm (t := u) (w := 0) last
    (by dsimp only [mid];rw [← ptr];rfl)
  have p1 : u.pc = a.b.entry+472 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst472 e fu h.live p1
  let v := inst472 u
  have p2 : v.pc = a.b.entry+476 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst476 (s := v) e fu h.live p2
  have path : Path engine os.profile a.b (deferLog a.b) s (inst476 v) :=
    r0.append (r1.append r2)
  have target : v.pc+16 = a.b.entry+492 := by rw [p2,BitVec.add_assoc];rfl
  rw [inst476,target] at path
  have stored : bytes u.mem = reported a.b (bytes s.mem) 0 0 := by
    rw [m2,m1];rfl
  exact ⟨_,.block path (deferScope e),
    ⟨fu,h.live,rfl,h.sp,h.ambient,h.bank.report g (savedBounds a) stored⟩,rfl,stored⟩

theorem reportExit (e : Loaded l a) (c : Children Arm64.State) (h : ExitAt a s 460)
    (ptr : reg s 25 = a.b.report) {x y : Address}
    (lo : reg s 26 = x) (hi : reg s 24 = y) (status : reg s 0 = 0) :
    ∃ t, Route engine os.profile a.b c ((reportLog a.b).map Observation.step) s t ∧
      Ready a t ∧ reg t 0 = 0 ∧ bytes t.mem = reported a.b (bytes s.mem) x y := by
  let u := inst460 s
  have g := e.geometry
  have first : writes os.profile a.b a.b.report 8 := .inr (.inr (.inl g.firstCount))
  have last : writes os.profile a.b (a.b.report+8) 8 := .inr (.inr (.inl g.lastCount))
  have r0 := at_inst460 e h.frame h.live h.pc
    (h.frame.write e _ _ (by rw [ptr];exact first))
    (h.frame.write e _ _ (by rw [ptr];exact last))
  change Path engine os.profile a.b [⟨a.b.entry+460,4,[(.write,reg s 25,16)]⟩] s u at r0
  rw [ptr] at r0
  let mid := {s with mem := s.mem.write64 a.b.report x}
  obtain ⟨fm,m1⟩ := store_at e h.frame (t := mid) (w := x) first rfl
  obtain ⟨fu,m2⟩ := store_at e fm (t := u) (w := y) last
    (by dsimp only [mid];rw [← ptr,← lo,← hi];rfl)
  have p1 : u.pc = a.b.entry+464 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst464 e fu h.live p1
  have path : Path engine os.profile a.b (reportLog a.b) s (inst464 u) :=
    r0.append r1
  have target : u.pc+28 = a.b.entry+492 := by rw [p1,BitVec.add_assoc];rfl
  rw [inst464,target] at path
  have stored : bytes u.mem = reported a.b (bytes s.mem) x y := by
    rw [m2,m1];rfl
  exact ⟨_,.block path (reportScope e),
    ⟨fu,h.live,rfl,h.sp,h.ambient,h.bank.report g (savedBounds a) stored⟩,status,stored⟩

end Quic.StreamFrame.ARM64
