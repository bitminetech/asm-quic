import Expected.QuicOnCRLinked
import Expected.QuicHeapFreeARM64

namespace Quic.OnCR.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.OnCR.Registered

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
    | 0 => [(.read, reg s 1 + 8, 8)]
    | 1 => [(.read, reg s 1, 8)]
    | 4 => [(.read, reg s 0 + reg s 1, 1)]
    | 14 => [(.read, reg s 0 + reg s 1, 1)]
    | 17 => [(.read, reg s 0 + reg s 11, 1)]
    | 32 => [(.read, reg s 0 + reg s 1, 1)]
    | 35 => [(.read, reg s 0 + reg s 11, 1)]
    | 38 => [(.read, reg s 0 + reg s 11, 1)]
    | 41 => [(.read, reg s 0 + reg s 11, 1)]
    | 51 => [(.read, reg s 0 + reg s 10, 1)]
    | 54 => [(.read, reg s 0 + reg s 11, 1)]
    | 59 => [(.read, reg s 0 + reg s 11, 1)]
    | 62 => [(.read, reg s 0 + reg s 11, 1)]
    | 86 => [(.read, reg s 0 + reg s 11, 1)]
    | 89 => [(.read, reg s 0 + reg s 11, 1)]
    | 98 => [(.read, reg s 0 + reg s 10, 1)]
    | 101 => [(.read, reg s 0 + reg s 11, 1)]
    | 117 => [(.write, reg s 2, 8)]
    | _ => []⟩

end Quic.OnCR.ARM64
