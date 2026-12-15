import Proofs.QuicCheckEventARM64Bounds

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
theorem addCarry (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64,BitVec.toNat_add,BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65),Nat.add_comm]


theorem addSub (base : Address) (s : State) (d b : BitVec 5) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .SUB (.gpr d) (.gpr b) imm false) s =
      set s d (reg s b - imm.zeroExtend 64) := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,set,reg,subCarry]

theorem op124 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 124) :
    Route c s [ev c.d.a 124] (set s 6 65536) := by
  refine quiet (i := 31) (op := .moveWide .W64 .MOVZ (.gpr 6) 1 16) (by decide) pc h.running h.kept rfl rfl ?_
  rfl

theorem op136 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 136)
    {x : Address} (hx : reg s 5 = x) :
    Route c s [ev c.d.a 136] (set s 5 (x+64)) := by
  refine quiet (i := 34) (op := .addSubImm .W64 .ADD (.gpr 5) (.gpr 5) 64 false) (by decide) pc h.running h.kept rfl rfl ?_
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,set,reg,addCarry,← show s.readReg64 (.gpr 5) = x from hx]

theorem op224 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 224)
    {x : Address} (hx : reg s 4 = x) :
    Route c s [ev c.d.a 224] (set s 6 (x-32)) := by
  refine quiet (i := 56) (op := .addSubImm .W64 .SUB (.gpr 6) (.gpr 4) 32 false) (by decide) pc h.running h.kept rfl rfl ?_
  rw [addSub,hx];rfl

theorem op264 (h : Live c s) (pc : s.pc = atByte c.d.a.entry 264)
    {x : Address} (hx : reg s 5 = x) :
    Route c s [ev c.d.a 264] (set s 5 (x >>> 62)) := by
  refine quiet (i := 66) (op := .bitfield .W64 .UBFM (.gpr 5) (.gpr 5) 62 63) (by decide) pc h.running h.kept rfl rfl ?_
  have sh (v : Word) : evalBitfield .W64 .UBFM v v 62 63 = v >>> 62 := by rfl
  simp [Program.evalInst,execInstWithSvc,State.readReg,State.writeReg,sh,set,← show s.readReg64 (.gpr 5) = x from hx]

end Quic.CheckEvent.ARM64
