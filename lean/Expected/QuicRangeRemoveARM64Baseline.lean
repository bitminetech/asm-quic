import Expected.QuicRangeRemoveBaseline
import Expected.QuicRangeRemoveARM64Bytes
import Expected.QuicRangeRemoveARM64Trace

namespace Quic.RangeRemove.ARM64

open Arm64 Quic.RangeRemove.Registered Quic.Baseline
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  core : CallEntry load.actualEntry s
  linked : Linked os.profile load s.mem.read8 ⟨s.readReg64 (.gpr 0), spaceSize⟩
  continuation : s.readReg64 (.gpr 30) = returnPC load
  extent : (Region.mk (s.readReg64 (.gpr 0)) spaceSize).Valid
  indexExtent : (Region.mk (s.readReg64 (.gpr 1)) 8).Valid
  leases : (Region.mk (s.readReg64 (.gpr 0)) spaceSize).Disjoint ⟨s.readReg64 (.gpr 1), 8⟩
  alignedState : (s.readReg64 (.gpr 0)).toNat % 8 = 0
  alignedIndex : (s.readReg64 (.gpr 1)).toNat % 8 = 0
  alignedStack : (s.sp).toNat % 16 = 0

def ordinary (base : BitVec 64) : List (BitVec 64) :=
  ((List.range 23).map (· * 4)).map (fun off => base + BitVec.ofNat 64 off)

def registered (os : OS) : Model os.profile where
  Initial := State
  Final := State
  Event := Event
  image := (words.flatMap Arm64.Program.wordToBytesLE).map UInt8.ofBitVec
  entry := LoadedEntry os
  run := fun load s events t => Traced load.actualEntry events s t
  publicKey := fun load s => ⟨load.actualEntry, s.readReg64 (.gpr 0), s.readReg64 (.gpr 1), s.sp, returnPC load,
    (count s).toNat, (index s).toNat⟩
  trace := fun load => callTrace load.actualEntry
  inputBytes := fun s => bytes s.mem
  outputBytes := fun s => bytes s.mem
  stateAddress := fun s => (s.readReg64 (.gpr 0)).toNat
  statusWord := fun t => t.readReg64 (.gpr 0)
  returned := fun load s t => t.pc = returnPC load ∧ t.sp = s.sp ∧ t.status = .Running ∧
        (∀ r : BitVec 5, 8 ≤ r.toNat → t.regs.read r = s.regs.read r)
  data := fun e => e.data.map (fun
    | .read addr => Data.read addr
    | .write addr => Data.write addr)
  stackRead := false
  stepBound := 124
  externalActions := fun load => actions (ordinary load.actualEntry) Event.pc

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.RangeRemove.ARM64
