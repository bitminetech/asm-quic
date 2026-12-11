import Expected.QuicRangesRemoveBaseline
import Expected.QuicRangesRemoveARM64Bytes
import Expected.QuicRangesRemoveARM64Trace

namespace Quic.RangesRemove.ARM64

open Arm64 Quic.RangesRemove.Registered Quic.Baseline
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxArm
  | .windows => .windowsArm
  | .macos => .macosArm

structure LoadedEntry (os : OS) (load : Load os.profile) (s : State) : Prop where
  core : CallEntry load.actualEntry s
  linked : Linked os.profile load s.mem.read8 ⟨s.readReg64 (.gpr 0), (listSize (capacity s).toNat)⟩
  continuation : s.readReg64 (.gpr 30) = returnPC load
  extent : (Region.mk (s.readReg64 (.gpr 0)) (listSize (capacity s).toNat)).Valid
  indexExtent : (Region.mk (s.readReg64 (.gpr 1)) 16).Valid
  leases : (Region.mk (s.readReg64 (.gpr 0)) (listSize (capacity s).toNat)).Disjoint ⟨s.readReg64 (.gpr 1), 16⟩
  alignedState : (s.readReg64 (.gpr 0)).toNat % 8 = 0
  alignedIndex : (s.readReg64 (.gpr 1)).toNat % 8 = 0
  alignedStack : (s.sp).toNat % 16 = 0

def ordinary (base : BitVec 64) : List (BitVec 64) :=
  ((List.range 21).map (· * 4)).map (fun off => base + BitVec.ofNat 64 off)

def registered (os : OS) : Model os.profile where
  Initial := State
  Final := State
  Event := Event
  image := (words.flatMap Arm64.Program.wordToBytesLE).map UInt8.ofBitVec
  entry := LoadedEntry os
  run := fun load s events t => Traced load.actualEntry events s t
  publicKey := fun load s => ⟨load.actualEntry, s.readReg64 (.gpr 0), s.readReg64 (.gpr 1), s.sp, returnPC load,
    (count s).toNat, (index s).toNat, (capacity s).toNat⟩
  trace := fun load => callTrace load.actualEntry
  inputBytes := fun s => bytes s.mem
  outputBytes := fun s => bytes s.mem
  stateAddress := fun s => (s.readReg64 (.gpr 0)).toNat
  statusWord := fun t => t.readReg64 (.gpr 0)
  returned := fun load s t => t.pc = returnPC load ∧ t.sp = s.sp ∧ t.status = .Running ∧
        (∀ r : BitVec 5, 9 ≤ r.toNat → t.regs.read r = s.regs.read r)
  data := fun e => e.data.map (fun
    | .read addr => Data.read addr 8
    | .write addr => Data.write addr 8
    | .readByte addr => Data.read addr 1
    | .writeByte addr => Data.write addr 1
    | .readPair addr => Data.read addr 16
    | .writePair addr => Data.write addr 16)
  stackRead := false
  stepBound := 54
  externalActions := fun load => actions (ordinary load.actualEntry) Event.pc

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.RangesRemove.ARM64
