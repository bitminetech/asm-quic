import Expected.QuicOnOpenStreamLinked
import Expected.QuicHeapFreeARM64

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnOpenStream.Registered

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
    | 0 => [(.write, s.sp - 144, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 12 => [(.read, s.sp + 64, 8)]
    | 15 => [(.read, reg s 19 + 8, 8)]
    | 19 => [(.read, reg s 23 + 24, 8)]
    | 20 => [(.write, s.sp + 72, 8)]
    | 21 => [(.write, s.sp + 80, 8)]
    | 33 => [(.write, reg s 1, 16)]
    | 38 => [(.read, s.sp + 128, 8)]
    | 40 => [(.read, reg s 23 + 16, 8)]
    | 41 => [(.write, reg s 9 + 24, 8)]
    | 42 => [(.read, reg s 23 + 24, 8)]
    | 43 => [(.write, reg s 9 + 32, 8)]
    | 44 => [(.read, s.sp + 48, 16)]
    | 45 => [(.read, s.sp + 32, 16)]
    | 46 => [(.read, s.sp + 16, 16)]
    | 47 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.OnOpenStream.ARM64
