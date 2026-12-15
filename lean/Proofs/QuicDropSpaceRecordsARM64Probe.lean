import Proofs.QuicDropSpaceRecordsARM64Flags

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

theorem observeRow (h : Config c d s) (hi : i < c.a.r.count)
    (pc : s.pc = addr c.a.b.base 21) (idx : reg s 21 = w i)
    (slot : s.mem.read64 (fp c.a.b+104) = w (position c.a.r i)) :
    ∃ t, Route c.a.b s (probe c.a.b c.a.r i) t ∧ Seen c d i t ∧
      t.pc = addr c.a.b.base (if live (info d c.a.r i) then 27 else 12) := by
  let b := c.a.b
  have text := h.mem.permits.image
  have ok : s.mem.canRead (s.sp+104) 8 = true := by
    rw [h.sp];exact h.mem.permits.stackRead _ (c.ws (j := 13) (by decide))
  let s22 := (set s 0 (w (position c.a.r i))).setPC (addr b.base 22)
  have e21 : Route b s [.fetch (addr b.base 21),.read (fp b+104) 8] s22 := by
    refine unitStep (n := 21) (s := s) (i := .ldr .W64 .X64 false (.gpr 0) (.Offset .sp 104)) (by decide) text h.running pc
      (by decide +kernel) (by change [Event.fetch s.pc,.read (s.sp+104) 8] = _;rw [pc,h.sp]) (by simp [readHere,writeHere]) ?_
    rw [readStack s h.aligned ok,h.sp,slot]
    exact advanceEq (b := b) (n := 21) pc
  let s23 := (set s22 0 (offset b.state (position c.a.r i))).setPC (addr b.base 23)
  have e22 : Route b s22 [.fetch (addr b.base 22)] s23 := by
    refine tick (n := 22) (s := s22) (i := .addSubShift .W64 .ADD (.gpr 0) (.gpr 27) (.gpr 0) .LSL 0) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    rw [addRegs,show reg s22 27 = b.state from h.x27]
    exact advanceEq (b := b) (n := 22) rfl
  have inc : w i + (1 : BitVec 12).zeroExtend 64 = w (i+1) := by simp [w,BitVec.ofNat_add]
  let s24 := (set s23 21 (w (i+1))).setPC (addr b.base 24)
  have e23 : Route b s23 [.fetch (addr b.base 23)] s24 := by
    refine tick (n := 23) (s := s23) (i := .addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    rw [addImm,show s23.readReg64 (.gpr 21) = w i from idx,inc]
    exact advanceEq (b := b) (n := 23) rfl
  have loc : reg s24 0+16 = offset b.state (c.a.r.infoOffset i) := endpoint i b.state
  have room := c.valid.info hi
  have read : s24.mem.canRead (reg s24 0+16) 8 = true := by
    rw [loc];exact h.mem.permits.stateRead _ (c.fitsRAM room)
  let s25 := (set s24 22 (w (info d c.a.r i))).setPC (addr b.base 25)
  have e24 : Route b s24 [.fetch (addr b.base 24),.read (offset b.state (c.a.r.infoOffset i)) 8] s25 := by
    refine unitStep (n := 24) (s := s24) (i := .ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 0) 16)) (by decide) text h.running rfl
      (by decide +kernel) (by change [Event.fetch s24.pc,.read (reg s24 0+16) 8] = _;rw [loc];rfl) (by simp [readHere,writeHere]) ?_
    rw [loadAt _ _ _ _ read,loc,show s24.mem = s.mem from rfl,h.mem.load room]
    exact advanceEq (b := b) (n := 24) rfl
  let s26 := (s25.setPState (testFlags (reg s25 22 &&& 0x1000000))).setPC (addr b.base 26)
  have e25 : Route b s25 [.fetch (addr b.base 25)] s26 := by
    refine tick (n := 25) (s := s25) (i := .logicalImm .W64 .ANDS .xzr (.gpr 22) 0x1000000) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    rw [testImm]
    exact advanceEq (b := b) (n := 25) rfl
  let s27 := s26.setPC (addr b.base (if live (info d c.a.r i) then 27 else 12))
  have e26 : Route b s26 [.fetch (addr b.base 26)] s27 := by
    refine tick (n := 26) (s := s26) (i := .bCond .EQ (-56)) (by decide) text h.running rfl
      (by decide +kernel) rfl ?_
    exact branchZero b s26 26 (-56) _ rfl (by simp [addr,BitVec.add_assoc]) (liveMask _)

  exact ⟨s27,e21.append (e22.append (e23.append (e24.append (e25.append (e26))))),⟨⟨⟨⟨h.mem,h.sp,h.running,h.fixed,h.x18⟩,h.x19,h.x20,h.x27⟩,rfl⟩,rfl,rfl⟩,rfl⟩

end Quic.DropSpaceRecords.ARM64
