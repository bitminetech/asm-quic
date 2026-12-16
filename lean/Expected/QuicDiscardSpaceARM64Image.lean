import Expected.QuicStreamDropRxARM64
import Expected.QuicDiscardSpaceImages
import Expected.QuicHeapFreeARM64

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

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
    | 8 => [(.read, reg s 1, 8)]
    | 14 => [(.read, s.sp + 96, 8)]
    | 16 => [(.read, reg s 21, 8)]
    | 20 => [(.write, reg s 21, 8)]
    | 24 => [(.read, reg s 21 + 368, 8)]
    | 25 => [(.write, s.sp + 96, 8)]
    | 29 => [(.read, reg s 21 + 392, 8)]
    | 30 => [(.write, s.sp + 96, 8)]
    | 34 => [(.write, reg s 21 + 368, 8)]
    | 35 => [(.write, reg s 21 + 392, 8)]
    | 36 => [(.write, reg s 21 + 376, 8)]
    | 37 => [(.write, reg s 21 + 384, 8)]
    | 38 => [(.write, reg s 21 + 40, 8)]
    | 40 => [(.write, reg s 21 + 48, 8)]
    | 41 => [(.write, reg s 21 + 56, 8)]
    | 42 => [(.write, reg s 21 + 64, 8)]
    | 43 => [(.write, reg s 19 + 2296, 8)]
    | 47 => [(.read, s.sp + 80, 16)]
    | 48 => [(.read, s.sp + 64, 16)]
    | 49 => [(.read, s.sp + 48, 16)]
    | 50 => [(.read, s.sp + 32, 16)]
    | 51 => [(.read, s.sp + 16, 16)]
    | 52 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.DiscardSpace.Machine.ARM64
