import Expected.QuicCertExtsLinked
import Expected.QuicHeapFreeARM64

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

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
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 10 => [(.read, reg s 1, 16)]
    | 11 => [(.write, s.sp + 40, 8)]
    | 12 => [(.write, s.sp + 48, 16)]
    | 16 => [(.write, s.sp, 16)]
    | 22 => [(.read, s.sp + 16, 16)]
    | 23 => [(.read, s.sp + 32, 8)]
    | 34 => [(.write, s.sp, 16)]
    | 40 => [(.read, s.sp + 16, 16)]
    | 41 => [(.read, s.sp + 32, 8)]
    | 49 => [(.write, s.sp, 16)]
    | 55 => [(.read, s.sp + 16, 16)]
    | 56 => [(.read, s.sp + 32, 8)]
    | 68 => [(.read, reg s 19 + reg s 9, 1)]
    | 82 => [(.read, reg s 9, 2)]
    | 83 => [(.read, reg s 9 + 2, 2)]
    | 90 => [(.read, reg s 10 + reg s 12, 1)]
    | 91 => [(.read, reg s 11 + reg s 12, 1)]
    | 100 => [(.write, s.sp, 16)]
    | 106 => [(.read, s.sp + 16, 16)]
    | 107 => [(.read, s.sp + 32, 8)]
    | 115 => [(.read, reg s 19 + reg s 4, 1)]
    | 121 => [(.write, s.sp, 16)]
    | 127 => [(.read, s.sp + 16, 16)]
    | 128 => [(.read, s.sp + 32, 8)]
    | 135 => [(.write, reg s 24, 2)]
    | 136 => [(.write, reg s 24 + 2, 2)]
    | 147 => [(.read, reg s 9, 1)]
    | 150 => [(.read, reg s 9 + 1, 1)]
    | 153 => [(.read, s.sp + 40, 8)]
    | 156 => [(.write, s.sp + 48, 16)]
    | 162 => [(.read, reg s 9, 1)]
    | 163 => [(.read, reg s 9 + 1, 1)]
    | 164 => [(.read, reg s 9 + 2, 1)]
    | 165 => [(.write, s.sp + 64, 1)]
    | 166 => [(.write, s.sp + 65, 1)]
    | 167 => [(.write, s.sp + 66, 1)]
    | 168 => [(.write, s.sp + 72, 8)]
    | 174 => [(.read, s.sp + 80, 8)]
    | 178 => [(.read, s.sp + 48, 16)]
    | 185 => [(.write, reg s 23, 16)]
    | 186 => [(.write, reg s 23 + 16, 8)]
    | 189 => [(.read, s.sp + 80, 16)]
    | 190 => [(.read, s.sp + 64, 16)]
    | 191 => [(.read, s.sp + 48, 16)]
    | 192 => [(.read, s.sp + 32, 16)]
    | 193 => [(.read, s.sp + 16, 16)]
    | 194 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.CertExts.ARM64
