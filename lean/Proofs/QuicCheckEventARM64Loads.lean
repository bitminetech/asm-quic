import Proofs.QuicCheckEventARM64Dispatch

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
theorem read8 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 8) :
    Route c s [load c.d.a 8 c.d.a.room 8] (set s 3 (num c.d.a.count)) := by
  have scope : CanRead os.profile c.d.a c.d.a.room 8 :=
    .inl ⟨rfl,.inl rfl⟩
  have value : s.mem.read64 c.d.a.room = (num c.d.a.count) := roomValue h
  have source : s.readReg64 (.gpr 1) = c.d.a.room := h.room
  have effective : s.readReg64 (.gpr 1) + 0 = c.d.a.room := by rw [source]; try simp
  refine tick (i := 2) (op := .ldr .W64 .X64 false (.gpr 3) (.Offset (.gpr 1) 0))
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · change (s.pc,some (s.readReg64 (.gpr 1) + 0,8),none) = _
    rw [pc,effective];rfl
  · rw [wordLoad _ _ _ _ _ (by rw [effective];exact h.kept.readable _ _ (c.read _ _ scope)),
      effective,value];rfl
  · intro v n eq
    change some (c.d.a.room,8) = some (v,n) at eq
    cases eq
    exact scope

theorem read20 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 20)
    (fits : 0 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 20 c.d.a.event 8] (set s 4 (field c 0)) := by
  have scope : CanRead os.profile c.d.a c.d.a.event 8 :=
    by simpa [atByte] using fieldRead c.d fits (by decide)
  have value : s.mem.read64 c.d.a.event = (field c 0) := by simpa [atByte] using fieldValue h fits
  have source : s.readReg64 (.gpr 0) = c.d.a.event := h.event
  have effective : s.readReg64 (.gpr 0) + 0 = c.d.a.event := by rw [source]; try simp
  refine tick (i := 5) (op := .ldr .W64 .X64 false (.gpr 4) (.Offset (.gpr 0) 0))
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · change (s.pc,some (s.readReg64 (.gpr 0) + 0,8),none) = _
    rw [pc,effective];rfl
  · rw [wordLoad _ _ _ _ _ (by rw [effective];exact h.kept.readable _ _ (c.read _ _ scope)),
      effective,value];rfl
  · intro v n eq
    change some (c.d.a.event,8) = some (v,n) at eq
    cases eq
    exact scope

theorem read48 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 48)
    (fits : 8 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 48 (c.d.a.event+8) 8] (set s 5 (field c 8)) := by
  have scope : CanRead os.profile c.d.a (c.d.a.event+8) 8 :=
    fieldRead c.d fits (by decide)
  have value : s.mem.read64 (c.d.a.event+8) = (field c 8) := fieldValue h fits
  have source : s.readReg64 (.gpr 0) = c.d.a.event := h.event
  have effective : s.readReg64 (.gpr 0) + 8 = (c.d.a.event+8) := by rw [source]; try simp
  refine tick (i := 12) (op := .ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 0) 8))
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · change (s.pc,some (s.readReg64 (.gpr 0) + 8,8),none) = _
    rw [pc,effective];rfl
  · rw [wordLoad _ _ _ _ _ (by rw [effective];exact h.kept.readable _ _ (c.read _ _ scope)),
      effective,value];rfl
  · intro v n eq
    change some ((c.d.a.event+8),8) = some (v,n) at eq
    cases eq
    exact scope

theorem read120 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 120)
    (fits : 56 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 120 (c.d.a.event+56) 8] (set s 5 (field c 56)) := by
  have scope : CanRead os.profile c.d.a (c.d.a.event+56) 8 :=
    fieldRead c.d fits (by decide)
  have value : s.mem.read64 (c.d.a.event+56) = (field c 56) := fieldValue h fits
  have source : s.readReg64 (.gpr 0) = c.d.a.event := h.event
  have effective : s.readReg64 (.gpr 0) + 56 = (c.d.a.event+56) := by rw [source]; try simp
  refine tick (i := 30) (op := .ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 0) 56))
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · change (s.pc,some (s.readReg64 (.gpr 0) + 56,8),none) = _
    rw [pc,effective];rfl
  · rw [wordLoad _ _ _ _ _ (by rw [effective];exact h.kept.readable _ _ (c.read _ _ scope)),
      effective,value];rfl
  · intro v n eq
    change some ((c.d.a.event+56),8) = some (v,n) at eq
    cases eq
    exact scope

theorem read172 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 172)
    (fits : 64 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 172 (c.d.a.event+64) 8] (set s 5 (field c 64)) := by
  have scope : CanRead os.profile c.d.a (c.d.a.event+64) 8 :=
    fieldRead c.d fits (by decide)
  have value : s.mem.read64 (c.d.a.event+64) = (field c 64) := fieldValue h fits
  have source : s.readReg64 (.gpr 0) = c.d.a.event := h.event
  have effective : s.readReg64 (.gpr 0) + 64 = (c.d.a.event+64) := by rw [source]; try simp
  refine tick (i := 43) (op := .ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 0) 64))
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · change (s.pc,some (s.readReg64 (.gpr 0) + 64,8),none) = _
    rw [pc,effective];rfl
  · rw [wordLoad _ _ _ _ _ (by rw [effective];exact h.kept.readable _ _ (c.read _ _ scope)),
      effective,value];rfl
  · intro v n eq
    change some ((c.d.a.event+64),8) = some (v,n) at eq
    cases eq
    exact scope

theorem read220 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 220)
    (fits : 24 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 220 (c.d.a.event+24) 8] (set s 5 (field c 24)) := by
  have scope : CanRead os.profile c.d.a (c.d.a.event+24) 8 :=
    fieldRead c.d fits (by decide)
  have value : s.mem.read64 (c.d.a.event+24) = (field c 24) := fieldValue h fits
  have source : s.readReg64 (.gpr 0) = c.d.a.event := h.event
  have effective : s.readReg64 (.gpr 0) + 24 = (c.d.a.event+24) := by rw [source]; try simp
  refine tick (i := 55) (op := .ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 0) 24))
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · change (s.pc,some (s.readReg64 (.gpr 0) + 24,8),none) = _
    rw [pc,effective];rfl
  · rw [wordLoad _ _ _ _ _ (by rw [effective];exact h.kept.readable _ _ (c.read _ _ scope)),
      effective,value];rfl
  · intro v n eq
    change some ((c.d.a.event+24),8) = some (v,n) at eq
    cases eq
    exact scope

theorem read260 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 260)
    (fits : 24 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 260 (c.d.a.event+24) 8] (set s 5 (field c 24)) := by
  have scope : CanRead os.profile c.d.a (c.d.a.event+24) 8 :=
    fieldRead c.d fits (by decide)
  have value : s.mem.read64 (c.d.a.event+24) = (field c 24) := fieldValue h fits
  have source : s.readReg64 (.gpr 0) = c.d.a.event := h.event
  have effective : s.readReg64 (.gpr 0) + 24 = (c.d.a.event+24) := by rw [source]; try simp
  refine tick (i := 65) (op := .ldr .W64 .X64 false (.gpr 5) (.Offset (.gpr 0) 24))
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · change (s.pc,some (s.readReg64 (.gpr 0) + 24,8),none) = _
    rw [pc,effective];rfl
  · rw [wordLoad _ _ _ _ _ (by rw [effective];exact h.kept.readable _ _ (c.read _ _ scope)),
      effective,value];rfl
  · intro v n eq
    change some ((c.d.a.event+24),8) = some (v,n) at eq
    cases eq
    exact scope

end Quic.CheckEvent.ARM64
