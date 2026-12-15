import Proofs.QuicCheckEventARM64Jump

namespace Quic.CheckEvent.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)


set_option linter.unusedSimpArgs false

theorem exitbad (h : At c (.last .bad) s) :
    ∃ t, Route c s ((blocks c.d.a).last .bad) t ∧ Finished (model os) c t 0 := by
  have pc : s.pc = atByte c.d.a.entry 280 := h.pc
  let q := set s 5 0
  have first : Route c s [ev c.d.a 280] q :=
    quiet (i := 70) (op := .moveWide .W64 .MOVZ (.gpr 5) 0 0)
      (by decide) pc h.running h.kept rfl rfl rfl
  have live : Live c q := h.toLive.setReg (r := 5) (by decide) (by decide) _
  have pq : q.pc = atByte c.d.a.entry 284 := by change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  obtain ⟨t,last,out⟩ := store (v := 0) live pq rfl
  exact ⟨_,first.append last,out⟩

theorem exitgood (h : At c (.last .good) s) :
    ∃ t, Route c s ((blocks c.d.a).last .good) t ∧ Finished (model os) c t 1 := by
  have pc : s.pc = atByte c.d.a.entry 272 := h.pc
  let q := set s 5 1
  have first : Route c s [ev c.d.a 272] q :=
    quiet (i := 68) (op := .moveWide .W64 .MOVZ (.gpr 5) 1 0)
      (by decide) pc h.running h.kept rfl rfl rfl
  have live : Live c q := h.toLive.setReg (r := 5) (by decide) (by decide) _
  have pq : q.pc = atByte c.d.a.entry 276 := by change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have jump := go276 live.kept live.running pq
  have ready : Live c (q.setPC (atByte c.d.a.entry 284)) := ⟨live.kept,live.running,live.sp,
    live.vec,live.saved,live.fp,live.lr,live.event,live.room,live.output⟩
  obtain ⟨t,last,out⟩ := store (v := 1) ready rfl rfl
  exact ⟨_,first.append (jump.append last),out⟩

theorem exitunknown (h : At c (.last .unknown) s) :
    ∃ t, Route c s ((blocks c.d.a).last .unknown) t ∧ Finished (model os) c t 0 := by
  have pc : s.pc = atByte c.d.a.entry 108 := h.pc
  have jump := go108 h.kept h.running pc
  have atNext : At c (.last .bad) (s.setPC (atByte c.d.a.entry 280)) := by
    exact ⟨⟨h.kept,h.running,h.sp,h.vec,h.saved,h.fp,h.lr,h.event,h.room,h.output⟩,rfl,True.intro⟩
  obtain ⟨t,last,out⟩ := exitbad atNext
  exact ⟨_,jump.append last,out⟩

theorem exitopened (h : At c (.last .opened) s) :
    ∃ t, Route c s ((blocks c.d.a).last .opened) t ∧ Finished (model os) c t 1 := by
  have pc : s.pc = atByte c.d.a.entry 208 := h.pc
  have jump := go208 h.kept h.running pc
  have atNext : At c (.last .good) (s.setPC (atByte c.d.a.entry 272)) := by
    exact ⟨⟨h.kept,h.running,h.sp,h.vec,h.saved,h.fp,h.lr,h.event,h.room,h.output⟩,rfl,True.intro⟩
  obtain ⟨t,last,out⟩ := exitgood atNext
  exact ⟨_,jump.append last,out⟩

theorem exitwritten (h : At c (.last .written) s) :
    ∃ t, Route c s ((blocks c.d.a).last .written) t ∧ Finished (model os) c t 1 := by
  have pc : s.pc = atByte c.d.a.entry 236 := h.pc
  have jump := go236 h.kept h.running pc
  have atNext : At c (.last .good) (s.setPC (atByte c.d.a.entry 272)) := by
    exact ⟨⟨h.kept,h.running,h.sp,h.vec,h.saved,h.fp,h.lr,h.event,h.room,h.output⟩,rfl,True.intro⟩
  obtain ⟨t,last,out⟩ := exitgood atNext
  exact ⟨_,jump.append last,out⟩

theorem exitclosed (h : At c (.last .closed) s) :
    ∃ t, Route c s ((blocks c.d.a).last .closed) t ∧ Finished (model os) c t 1 := by
  have pc : s.pc = atByte c.d.a.entry 248 := h.pc
  have jump := go248 h.kept h.running pc
  have atNext : At c (.last .good) (s.setPC (atByte c.d.a.entry 272)) := by
    exact ⟨⟨h.kept,h.running,h.sp,h.vec,h.saved,h.fp,h.lr,h.event,h.room,h.output⟩,rfl,True.intro⟩
  obtain ⟨t,last,out⟩ := exitgood atNext
  exact ⟨_,jump.append last,out⟩

end Quic.CheckEvent.ARM64
