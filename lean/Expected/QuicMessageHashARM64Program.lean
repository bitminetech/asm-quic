import Expected.QuicMessageHashLinked
import Expected.QuicHeapFreeARM64

namespace Quic.MessageHash.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.MessageHash.Registered

abbrev reg := Quic.HeapFree.ARM64.reg
abbrev bytes := Quic.HeapFree.ARM64.bytes

def words : List (BitVec 32) :=
  armSites.map fun i =>
    armImage[i + 3]!.toBitVec ++ armImage[i + 2]!.toBitVec ++
      armImage[i + 1]!.toBitVec ++ armImage[i]!.toBitVec

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls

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
    | 10 => [(.write, reg s 20 + 728, 1)]
    | 12 => [(.write, reg s 9 + 1, 1)]
    | 13 => [(.write, reg s 9 + 2, 1)]
    | 15 => [(.write, reg s 20 + 731, 1)]
    | 19 => [(.write, s.sp + 96, 8)]
    | 21 => [(.write, s.sp + 104, 8)]
    | 27 => [(.read, s.sp + 104, 8)]
    | 29 => [(.read, s.sp + 96, 8)]
    | 32 => [(.read, reg s 1, 8)]
    | 33 => [(.write, reg s 0, 8)]
    | 37 => [(.read, reg s 1, 1)]
    | 38 => [(.write, reg s 0, 1)]
    | 42 => [(.write, reg s 20 + 720, 8)]
    | 43 => [(.read, s.sp + 80, 16)]
    | 44 => [(.read, s.sp + 64, 16)]
    | 45 => [(.read, s.sp + 48, 16)]
    | 46 => [(.read, s.sp + 32, 16)]
    | 47 => [(.read, s.sp + 16, 16)]
    | 48 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.MessageHash.ARM64
