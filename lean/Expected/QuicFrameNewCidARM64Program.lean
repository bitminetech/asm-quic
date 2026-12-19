import Expected.QuicFrameNewCidLinked
import Expected.QuicHeapFreeARM64

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameNewCid.Registered

abbrev reg := Quic.HeapFree.ARM64.reg
abbrev bytes := Quic.HeapFree.ARM64.bytes

def words : List (BitVec 32) :=
  armSites.map fun i =>
    armImage[i + 3]!.toBitVec ++ armImage[i + 2]!.toBitVec ++
      armImage[i + 1]!.toBitVec ++ armImage[i]!.toBitVec

def program (base : Address) : Program := Program.ofWords base words

def HasImage (base : Address) (m : Memory) : Prop :=
  ∀ i : Fin words.length,
    let pc := base + BitVec.ofNat 64 (4 * i.val)
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]

def observe (base : Address) (site : Nat) (s : State) : Event :=
  ⟨base + BitVec.ofNat 64 (4 * site), 4, match site with
    | 0 => [(.write, s.sp - 112, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 8 => [(.read, reg s 1, 16)]
    | 9 => [(.read, reg s 1 + 16, 8)]
    | 10 => [(.write, s.sp + 64, 8)]
    | 16 => [(.read, reg s 0 + reg s 9, 1)]
    | 28 => [(.read, reg s 0 + reg s 9, 1)]
    | 32 => [(.write, reg s 2, 8)]
    | 37 => [(.read, s.sp + 72, 8)]
    | 38 => [(.read, s.sp + 64, 8)]
    | 44 => [(.read, reg s 20 + reg s 9, 1)]
    | 56 => [(.read, reg s 19 + 104, 8)]
    | 58 => [(.read, reg s 19 + 224, 8)]
    | 59 => [(.read, reg s 19 + 216, 8)]
    | 63 => [(.read, reg s 19 + 136, 8)]
    | 64 => [(.read, reg s 19 + 192, 8)]
    | 82 => [(.read, reg s 19 + 72, 8)]
    | 84 => [(.write, reg s 19 + 72, 8)]
    | 88 => [(.read, reg s 19 + 160, 16)]
    | 89 => [(.write, reg s 8, 16)]
    | 90 => [(.read, reg s 19 + 176, 16)]
    | 91 => [(.write, reg s 8 + 16, 16)]
    | 92 => [(.read, reg s 19 + 192, 16)]
    | 93 => [(.write, reg s 8 + 32, 16)]
    | 94 => [(.read, reg s 19 + 208, 8)]
    | 95 => [(.write, reg s 8 + 48, 8)]
    | 109 => [(.write, reg s 19 + 192, 8)]
    | 119 => [(.write, reg s 8, 8)]
    | 120 => [(.write, reg s 8 + 8, 8)]
    | 121 => [(.write, reg s 8 + 16, 8)]
    | 122 => [(.write, reg s 8 + 24, 8)]
    | 123 => [(.write, reg s 8 + 32, 8)]
    | 126 => [(.read, reg s 20 + reg s 9, 1)]
    | 127 => [(.write, reg s 8 + reg s 9, 1)]
    | 135 => [(.read, reg s 20 + reg s 9, 1)]
    | 136 => [(.write, reg s 8 + reg s 9, 1)]
    | 140 => [(.write, reg s 19 + 216, 16)]
    | 146 => [(.write, reg s 21, 16)]
    | 150 => [(.read, s.sp + 48, 16)]
    | 151 => [(.read, s.sp + 32, 16)]
    | 152 => [(.read, s.sp + 16, 16)]
    | 153 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.FrameNewCid.ARM64
