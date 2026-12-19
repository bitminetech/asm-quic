import Expected.QuicCryptoOutLinked
import Expected.QuicHeapFreeARM64

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CryptoOut.Registered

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
    | 7 => [(.read, reg s 2, 8)]
    | 9 => [(.read, reg s 2 + 8, 8)]
    | 11 => [(.read, reg s 2 + 16, 8)]
    | 16 => [(.read, reg s 20, 8)]
    | 19 => [(.read, reg s 21, 8)]
    | 22 => [(.write, s.sp + 96, 8)]
    | 27 => [(.read, s.sp + 104, 8)]
    | 29 => [(.write, reg s 21, 8)]
    | 30 => [(.write, reg s 21 + 8, 8)]
    | 31 => [(.write, reg s 21 + 16, 8)]
    | 35 => [(.read, reg s 21 + 8, 8)]
    | 38 => [(.write, s.sp + 96, 8)]
    | 39 => [(.write, s.sp + 104, 8)]
    | 44 => [(.read, reg s 21, 8)]
    | 46 => [(.read, reg s 21 + 8, 8)]
    | 52 => [(.read, reg s 22 + reg s 11, 1)]
    | 53 => [(.write, reg s 9 + reg s 11, 1)]
    | 56 => [(.write, reg s 21 + 8, 8)]
    | 62 => [(.read, s.sp + 48, 16)]
    | 63 => [(.read, s.sp + 32, 16)]
    | 64 => [(.read, s.sp + 16, 16)]
    | 65 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.CryptoOut.ARM64
