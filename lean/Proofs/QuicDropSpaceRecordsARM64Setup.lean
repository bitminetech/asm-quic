import Proofs.QuicDropSpaceRecordsARM64Save

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

theorem initialized (c : Call os) :
    ∃ t, Route c.a.b c.s (setup c.a.b) t ∧ Ready c 0 c.a.data t := by
  obtain ⟨s,pro,h,pc,x0,x1⟩ := saveAll c
  let b := c.a.b
  have text := h.mem.permits.image
  have req := c.valid.request
  unfold decode at req
  have ηq : c.a.q = Request.mk c.a.q.connection c.a.q.space := rfl
  have parts := Request.mk.inj (req.trans ηq)
  have connRead : s.mem.read64 (b.request+0) = w c.a.q.connection :=
    (h.mem.input.read c.fi (i := 0) (by simp [Buffers.input])).trans (congrArg w parts.1)
  have spaceRead : s.mem.read64 (b.request+8) = w c.a.q.space :=
    (h.mem.input.read c.fi (i := 8) (by simp [Buffers.input])).trans (congrArg w parts.2)
  let s8 := (set s 27 b.state).setPC (addr b.base 8)
  have e7 : Route b s [.fetch (addr b.base 7)] s8 := by
    refine tick (n := 7) (s := s) (i := .logicalShift .W64 .ORR (.gpr 27) .xzr (.gpr 0) .LSL 0) (by decide) text h.running pc
      (by decide +kernel) rfl ?_
    rw [move,x0]
    exact advanceEq (b := b) (n := 7) pc
  have src8 : reg s8 1 = b.request := x1
  have ok8 : s8.mem.canRead (reg s8 1+0) 8 = true := by
    rw [src8]
    exact h.mem.permits.requestRead _ (fits c.fi (i := 0) (n := 8) (by simp [Buffers.input]) (by decide))
  let s9 := (set s8 19 (w c.a.q.connection)).setPC (addr b.base 9)
  have e8 : Route b s8 [.fetch (addr b.base 8),.read (b.request+0) 8] s9 := by
    refine unitStep (n := 8) (s := s8) (i := .ldr .W64 .X64 false (.gpr 19) (.Offset (.gpr 1) 0)) (by decide) text h.running rfl
      (by decide +kernel) (by change [Event.fetch s8.pc,.read (reg s8 1+0) 8] = _;rw [src8];rfl) (by simp [readHere,writeHere]) ?_
    rw [loadAt _ _ _ _ ok8,src8,show s8.mem = s.mem from rfl,connRead]
    exact advanceEq (b := b) (n := 8) rfl
  let s10 := (set s9 19 (conn b c.a.q)).setPC (addr b.base 10)
  have e9 : Route b s9 [.fetch (addr b.base 9)] s10 := by
    refine tick (n := 9) (s := s9) (i := .addSubShift .W64 .ADD (.gpr 19) (.gpr 27) (.gpr 19) .LSL 0) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    rw [addRegs]
    exact advanceEq (b := b) (n := 9) rfl
  have src10 : reg s10 1 = b.request := x1
  have ok10 : s10.mem.canRead (reg s10 1+8) 8 = true := by
    rw [src10]
    exact h.mem.permits.requestRead _ (fits c.fi (i := 8) (n := 8) (by simp [Buffers.input]) (by decide))
  let s11 := (set s10 20 (w c.a.q.space)).setPC (addr b.base 11)
  have e10 : Route b s10 [.fetch (addr b.base 10),.read (b.request+8) 8] s11 := by
    refine unitStep (n := 10) (s := s10) (i := .ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 1) 8)) (by decide) text h.running rfl
      (by decide +kernel) (by change [Event.fetch s10.pc,.read (reg s10 1+8) 8] = _;rw [src10];rfl) (by simp [readHere,writeHere]) ?_
    rw [loadAt _ _ _ _ ok10,src10,show s10.mem = s.mem from rfl,spaceRead]
    exact advanceEq (b := b) (n := 10) rfl
  let s12 := (set s11 21 0).setPC (addr b.base 12)
  have e11 : Route b s11 [.fetch (addr b.base 11)] s12 := by
    refine tick (n := 11) (s := s11) (i := .moveWide .W64 .MOVZ (.gpr 21) 0 0) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    change (set s11 21 0).advancePC = _
    exact advanceEq (b := b) (n := 11) rfl

  exact ⟨s12,pro.append (e7.append (e8.append (e9.append (e10.append (e11))))),
    ⟨⟨⟨h.mem,h.sp,h.running,h.fixed,h.x18⟩,rfl,rfl,rfl⟩,rfl,rfl⟩⟩

end Quic.DropSpaceRecords.ARM64
