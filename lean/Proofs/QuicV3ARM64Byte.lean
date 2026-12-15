import Proofs.QuicV3ARM64Guard

namespace Quic.V3.ARM64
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
variable {vs : List Address} {i k j : Nat}

theorem byteLoadIndexed (base : Address) (s : State)
    (allowed : s.mem.canRead (reg s 0 + reg s 9) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 0) (.gpr 9) .UXTX 0)) s =
      set s 3 ((s.mem.read8 (reg s 0 + reg s 9)).zeroExtend 64) := by
  change s.mem.canRead (s.regs.read 0#5 + s.regs.read 9#5) 1 = true at allowed
  simp [set,reg,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,extendVal,MemWidth.bytes,Memory.readSized,allowed,State.readReg64,State.writeReg,
    State.writeReg64]

abbrev inputByte (c : Call os) (i : Nat) := c.s.mem.read8 (c.d.a.byte i)

theorem headByte (h : Loop c s vs k i) (pc : s.pc = atByte c.d.a.entry 20)
    (ok : i < c.d.a.stop) :
    let t := set s 3 ((inputByte c i).zeroExtend 64)
    Route c s [load c.d.a 20 (c.d.a.byte i) 1] t ∧
      Loop c t vs k i ∧ t.pc = atByte c.d.a.entry 24 := by
  have scope : CanRead os.profile c.d.a (c.d.a.byte i) 1 :=
    .inr ⟨rfl,i,h.low,ok,rfl⟩
  have addr : reg s 0 + reg s 9 = c.d.a.byte i := by rw [h.packet,h.pos];rfl
  have byte : s.mem.read8 (c.d.a.byte i) = inputByte c i :=
    h.kept.outside _ (packetCell c.d ok)
  refine ⟨?_,⟨h.toLive.setReg (by decide) _,h.len,h.low,h.high,
    h.packet,h.stop,h.output,h.left,h.pos⟩,?_⟩
  · refine tick (i := 5) (op := .ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 0) (.gpr 9) .UXTX 0))
      (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change (s.pc,some (reg s 0+reg s 9,1),none) = _
      rw [addr,pc];rfl
    · rw [byteLoadIndexed _ _ (by rw [addr];exact h.kept.readable _ _ (c.read _ _ scope)),addr,byte]
    · intro v n eq
      change some (c.d.a.byte i,1) = some (v,n) at eq
      cases eq;exact scope
  · change s.pc+4 = _
    rw [pc,atByte,BitVec.add_assoc];rfl

theorem tailByte (h : Loop c s vs k i) (pc : s.pc = atByte c.d.a.entry 68)
    (ok : i < c.d.a.stop) :
    let t := set s 3 ((inputByte c i).zeroExtend 64)
    Route c s [load c.d.a 68 (c.d.a.byte i) 1] t ∧
      Loop c t vs k i ∧ t.pc = atByte c.d.a.entry 72 := by
  have scope : CanRead os.profile c.d.a (c.d.a.byte i) 1 :=
    .inr ⟨rfl,i,h.low,ok,rfl⟩
  have addr : reg s 0 + reg s 9 = c.d.a.byte i := by rw [h.packet,h.pos];rfl
  have byte : s.mem.read8 (c.d.a.byte i) = inputByte c i :=
    h.kept.outside _ (packetCell c.d ok)
  refine ⟨?_,⟨h.toLive.setReg (by decide) _,h.len,h.low,h.high,
    h.packet,h.stop,h.output,h.left,h.pos⟩,?_⟩
  · refine tick (i := 17) (op := .ldr .W32 .B8 false (.gpr 3) (.RegOffset (.gpr 0) (.gpr 9) .UXTX 0))
      (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change (s.pc,some (reg s 0+reg s 9,1),none) = _
      rw [addr,pc];rfl
    · rw [byteLoadIndexed _ _ (by rw [addr];exact h.kept.readable _ _ (c.read _ _ scope)),addr,byte]
    · intro v n eq
      change some (c.d.a.byte i,1) = some (v,n) at eq
      cases eq;exact scope
  · change s.pc+4 = _
    rw [pc,atByte,BitVec.add_assoc];rfl

end Quic.V3.ARM64
