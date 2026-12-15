import Proofs.QuicDropSpaceRecordsARM64Flags

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

theorem clearRecord (h : Seen c d i s) (pc : s.pc = addr c.a.b.base 30)
    (hi : i < c.a.r.count) (isLive : live (info d c.a.r i) = true) :
    ∃ t, Route c.a.b s (clear c.a.b c.a.r i) t ∧
      Next c (writeWord d (c.a.r.infoOffset i) (retire (info d c.a.r i))) i t ∧
      reg t 22 = w (info d c.a.r i) ∧
      t.pc = addr c.a.b.base (if inFlight (info d c.a.r i) then 35 else 12) := by
  let b := c.a.b
  let row := info d c.a.r i
  have bound : row < 2^64 := readBound _ _
  have text := h.mem.permits.image
  let s31 := (set s 9 (w (retire row))).setPC (addr b.base 31)
  have e30 : Route b s [.fetch (addr b.base 30)] s31 := by
    refine tick (n := 30) (s := s) (i := .logicalImm .W64 .AND (.gpr 9) (.gpr 22) 0xfffffffffeffffff) (by decide) text h.running pc
      (by decide +kernel) rfl ?_
    rw [andImm,h.x22]
    have mask : w (info d c.a.r i) &&& 0xfffffffffeffffff = w (retire row) := retireMask bound isLive
    rw [mask]
    exact advanceEq (b := b) (n := 30) pc
  have loc : reg s31 0+16 = offset b.state (c.a.r.infoOffset i) := by
    rw [show reg s31 0 = offset b.state (position c.a.r i) from h.x0];exact endpoint i _
  have writable : s31.mem.canWrite (reg s31 0+16) 8 = true := by
    rw [loc];exact h.mem.permits.stateWrite _ (c.fitsRAM (c.valid.info hi))
  let s32 := (s31.setMem (s31.mem.write64 (offset b.state (c.a.r.infoOffset i)) (w (retire row)))).setPC (addr b.base 32)
  have e31 : Route b s31 [.fetch (addr b.base 31),.write (offset b.state (c.a.r.infoOffset i)) 8] s32 := by
    refine unitStep (n := 31) (s := s31) (i := .str .X64 (.gpr 9) (.Offset (.gpr 0) 16)) (by decide) text h.running rfl
      (by decide +kernel) (by change [Event.fetch s31.pc,.write (reg s31 0+16) 8] = _;rw [loc];rfl) (by simp [readHere,writeHere]) ?_
    have st : program.evalInst (.str .X64 (.gpr 9) (.Offset (.gpr 0) 16)) s31 =
        (s31.setMem (s31.mem.write64 (reg s31 0+16) (reg s31 9))).advancePC :=
      Quic.RecordAt.ARM64.wordStore 0 s31 9 0 16 writable
    rw [st,loc]
    exact advanceEq (b := b) (n := 31) rfl
  have small : retire row < 2^64 := by unfold retire;omega
  have cleared : Context c (writeWord d (c.a.r.infoOffset i) (retire row)) 12 s32.mem :=
    h.mem.store (by decide) (c.valid.info hi) small
  have updated := cleared.permits.image
  let s33 := (set s32 9 (w row >>> (24 : Nat))).setPC (addr b.base 33)
  have e32 : Route b s32 [.fetch (addr b.base 32)] s33 := by
    refine tick (n := 32) (s := s32) (i := .bitfield .W64 .UBFM (.gpr 9) (.gpr 22) 24 63) (by decide) updated h.running rfl
      (by decide +kernel) rfl ?_
    rw [shift,show reg s32 22 = w row from h.x22]
    exact advanceEq (b := b) (n := 32) rfl
  let s34 := (s33.setPState (testFlags (reg s33 9 &&& 4))).setPC (addr b.base 34)
  have text33 : ImageAt b.base s33.mem body := by
    rw [show s33.mem = s32.mem by simp only [s33,State.setPState,State.setPC,set,State.writeReg64]];exact updated
  have e33 : Route b s33 [.fetch (addr b.base 33)] s34 := by
    refine tick (n := 33) (s := s33) (i := .logicalImm .W64 .ANDS .xzr (.gpr 9) 4) (by decide) text33 h.running rfl
      (by decide +kernel) rfl ?_
    rw [testImm]
    exact advanceEq (b := b) (n := 33) rfl
  let s35 := s34.setPC (addr b.base (if inFlight row then 35 else 12))
  have text34 : ImageAt b.base s34.mem body := by
    rw [show s34.mem = s32.mem by simp only [s34,s33,State.setPState,State.setPC,set,State.writeReg64]];exact updated
  have e34 : Route b s34 [.fetch (addr b.base 34)] s35 := by
    refine tick (n := 34) (s := s34) (i := .bCond .EQ (-88)) (by decide) text34 h.running rfl
      (by decide +kernel) rfl ?_
    exact branchZero b s34 34 (-88) _ rfl (by simp [addr,BitVec.add_assoc]) (flightMask row)

  have last : Context c (writeWord d (c.a.r.infoOffset i) (retire row)) 12 s35.mem := by
    rw [show s35.mem = s32.mem by simp only [s35,s34,s33,State.setPState,State.setPC,set,State.writeReg64]];exact cleared
  exact ⟨s35,e30.append (e31.append (e32.append (e33.append (e34)))),⟨⟨⟨last,h.sp,h.running,h.fixed,h.x18⟩,h.x19,h.x20,h.x27⟩,h.idx⟩,h.x22,rfl⟩

end Quic.DropSpaceRecords.ARM64
