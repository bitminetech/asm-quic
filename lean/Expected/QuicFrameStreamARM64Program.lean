import Expected.QuicFrameStreamLinked
import Expected.QuicHeapFreeARM64

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FrameStream.Registered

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
    | 9 => [(.read, reg s 1 + 16, 16)]
    | 10 => [(.write, s.sp + 64, 8)]
    | 19 => [(.read, reg s 0 + reg s 9, 1)]
    | 31 => [(.read, reg s 0 + reg s 9, 1)]
    | 35 => [(.write, reg s 2, 8)]
    | 41 => [(.read, s.sp + 88, 8)]
    | 46 => [(.write, s.sp + 88, 8)]
    | 50 => [(.write, s.sp + 96, 16)]
    | 57 => [(.write, reg s 21 + 8, 8)]
    | 60 => [(.read, s.sp + 48, 16)]
    | 61 => [(.read, s.sp + 32, 16)]
    | 62 => [(.read, s.sp + 16, 16)]
    | 63 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.FrameStream.ARM64
