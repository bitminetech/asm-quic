import Expected.QuicStreamDropRxARM64
import Expected.QuicRefLostLinked
import Expected.QuicHeapFreeARM64

namespace Quic.RefLost.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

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
    | 0 => [(.write, s.sp - 96, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 6 => [(.read, reg s 1, 16)]
    | 9 => [(.read, reg s 20, 1)]
    | 18 => [(.read, s.sp + 64, 8)]
    | 20 => [(.read, reg s 0, 8)]
    | 23 => [(.read, reg s 20 + 8, 8)]
    | 25 => [(.read, reg s 0 + 384, 8)]
    | 28 => [(.write, reg s 0 + 384, 8)]
    | 41 => [(.read, reg s 20 + 8, 8)]
    | 42 => [(.write, reg s 21 + 224, 8)]
    | 55 => [(.read, s.sp + 64, 8)]
    | 59 => [(.read, reg s 20 + 8, 8)]
    | 61 => [(.read, reg s 20 + 14, 2)]
    | 63 => [(.read, reg s 20 + 1, 1)]
    | 66 => [(.write, reg s 1, 16)]
    | 67 => [(.write, reg s 1 + 16, 8)]
    | 70 => [(.read, reg s 0 + 48, 8)]
    | 72 => [(.write, reg s 0 + 48, 8)]
    | 74 => [(.read, reg s 21 + 72, 8)]
    | 76 => [(.write, reg s 21 + 72, 8)]
    | 78 => [(.read, s.sp + 48, 16)]
    | 79 => [(.read, s.sp + 32, 16)]
    | 80 => [(.read, s.sp + 16, 16)]
    | 81 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.RefLost.ARM64
