import Expected.QuicRangesRemoveBaseline
import Expected.QuicRangesRemoveX86Bytes
import Expected.QuicRangesRemoveX86Trace

namespace Quic.RangesRemove.X86_64

open X86 Quic.RangesRemove.Registered Quic.Baseline
open Quic.Put24.Contract (Load Profile)

inductive OS where | linux | windows | macos

def OS.profile : OS → Profile
  | .linux => .linuxX86
  | .windows => .windowsX86
  | .macos => .macosX86

structure LoadedEntry (os : OS) (load : Load os.profile) (s : Cpu) : Prop where
  core : CallEntry load.actualEntry s
  linked : Linked os.profile load s.mem.read ⟨s.regs.rdi, (listSize (capacity s).toNat)⟩
  continuation : returnAddress s = returnPC load
  extent : (Region.mk (s.regs.rdi) (listSize (capacity s).toNat)).Valid
  indexExtent : (Region.mk (s.regs.rsi) 16).Valid
  leases : (Region.mk (s.regs.rdi) (listSize (capacity s).toNat)).Disjoint ⟨s.regs.rsi, 16⟩
  alignedState : (s.regs.rdi).toNat % 8 = 0
  alignedIndex : (s.regs.rsi).toNat % 8 = 0
  stackExtent : (Region.mk s.regs.rsp 8).Valid
  alignedStack : (s.regs.rsp).toNat % 16 = 8

def ordinary (base : BitVec 64) : List (BitVec 64) :=
  (offsets).map (addr base)

def registered (os : OS) : Model os.profile where
  Initial := Cpu
  Final := Cpu
  Event := Event
  image := image
  entry := LoadedEntry os
  run := fun load s events t => Traced load.actualEntry events s t
  publicKey := fun load s => ⟨load.actualEntry, s.regs.rdi, s.regs.rsi, s.regs.rsp, returnPC load,
    (count s).toNat, (index s).toNat, (capacity s).toNat⟩
  trace := fun load => callTrace load.actualEntry
  inputBytes := fun s => bytes s.mem
  outputBytes := fun s => bytes s.mem
  stateAddress := fun s => (s.regs.rdi).toNat
  statusWord := fun t => t.regs.rax
  returned := fun load s t => t.rip = returnPC load ∧ t.regs.rsp = s.regs.rsp+8 ∧ t.ms = none ∧
        (∀ r, preserved r → t.regs.get r = s.regs.get r)
  data := fun e => e.data.map (fun
    | .read addr => Data.read addr 8
    | .write addr => Data.write addr 8
    | .readByte addr => Data.read addr 1
    | .writeByte addr => Data.write addr 1)
  stackRead := true
  stepBound := 74
  externalActions := fun load => actions (ordinary load.actualEntry) Event.pc

def LinuxExpected : Prop := Equal (requirements (registered .linux))
def WindowsExpected : Prop := Equal (requirements (registered .windows))
def MacosExpected : Prop := Equal (requirements (registered .macos))

end Quic.RangesRemove.X86_64
