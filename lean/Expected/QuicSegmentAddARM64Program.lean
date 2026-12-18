import Expected.QuicSegmentAddLinked
import Expected.QuicHeapFreeARM64

namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.SegmentAdd.Registered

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
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 9 => [(.read, reg s 1, 16)]
    | 10 => [(.read, reg s 1 + 16, 16)]
    | 16 => [(.read, reg s 24, 8)]
    | 19 => [(.read, reg s 9 + 8, 8)]
    | 20 => [(.read, reg s 9 + 16, 8)]
    | 39 => [(.write, s.sp + 96, 8)]
    | 44 => [(.read, s.sp + 104, 8)]
    | 47 => [(.write, reg s 9, 8)]
    | 48 => [(.write, reg s 9 + 8, 8)]
    | 50 => [(.write, reg s 9 + 16, 8)]
    | 51 => [(.write, reg s 24, 8)]
    | 54 => [(.read, reg s 22, 1)]
    | 55 => [(.write, reg s 9, 1)]
    | 65 => [(.write, reg s 19, 8)]
    | 67 => [(.read, s.sp + 80, 16)]
    | 68 => [(.read, s.sp + 64, 16)]
    | 69 => [(.read, s.sp + 48, 16)]
    | 70 => [(.read, s.sp + 32, 16)]
    | 71 => [(.read, s.sp + 16, 16)]
    | 72 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.SegmentAdd.ARM64
