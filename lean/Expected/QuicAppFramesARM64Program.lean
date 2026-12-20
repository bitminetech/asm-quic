import Expected.QuicAppFramesLinked
import Expected.QuicHeapFreeARM64

namespace Quic.AppFrames.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered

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
    | 12 => [(.read, reg s 1, 8)]
    | 14 => [(.read, reg s 1 + 16, 16)]
    | 19 => [(.write, s.sp + 8, 8)]
    | 20 => [(.read, reg s 19 + 72, 8)]
    | 26 => [(.write, s.sp + 48, 8)]
    | 33 => [(.read, s.sp + 56, 8)]
    | 36 => [(.write, reg s 21, 1)]
    | 37 => [(.read, reg s 19 + 72, 8)]
    | 39 => [(.write, reg s 19 + 72, 8)]
    | 41 => [(.write, s.sp + 32, 16)]
    | 47 => [(.read, reg s 19 + 72, 8)]
    | 54 => [(.write, s.sp + 48, 8)]
    | 61 => [(.read, s.sp + 56, 8)]
    | 64 => [(.write, reg s 21, 1)]
    | 65 => [(.read, reg s 19 + 2376, 8)]
    | 66 => [(.write, reg s 21, 8)]
    | 67 => [(.read, reg s 19 + 72, 8)]
    | 69 => [(.write, reg s 19 + 72, 8)]
    | 72 => [(.read, reg s 19 + 224, 8)]
    | 79 => [(.write, s.sp + 48, 8)]
    | 86 => [(.read, s.sp + 56, 8)]
    | 89 => [(.write, reg s 21, 1)]
    | 90 => [(.read, reg s 19 + 224, 8)]
    | 91 => [(.write, s.sp, 8)]
    | 96 => [(.read, s.sp + 16, 8)]
    | 98 => [(.read, reg s 9, 1)]
    | 99 => [(.write, reg s 21, 1)]
    | 103 => [(.write, reg s 19 + 224, 8)]
    | 105 => [(.write, s.sp + 32, 16)]
    | 111 => [(.read, reg s 19 + 72, 8)]
    | 118 => [(.write, s.sp + 48, 8)]
    | 125 => [(.read, s.sp + 56, 8)]
    | 128 => [(.write, reg s 21, 1)]
    | 129 => [(.read, reg s 19 + 2128, 8)]
    | 130 => [(.write, s.sp, 8)]
    | 135 => [(.read, s.sp + 16, 8)]
    | 137 => [(.read, reg s 9, 1)]
    | 138 => [(.write, reg s 21, 1)]
    | 141 => [(.read, reg s 19 + 72, 8)]
    | 143 => [(.write, reg s 19 + 72, 8)]
    | 145 => [(.write, s.sp + 32, 16)]
    | 151 => [(.read, reg s 19 + 72, 8)]
    | 158 => [(.write, s.sp + 48, 8)]
    | 165 => [(.read, s.sp + 56, 8)]
    | 168 => [(.write, reg s 21, 1)]
    | 169 => [(.read, reg s 19 + 2168, 8)]
    | 170 => [(.write, s.sp, 8)]
    | 175 => [(.read, s.sp + 16, 8)]
    | 177 => [(.read, reg s 9, 1)]
    | 178 => [(.write, reg s 21, 1)]
    | 181 => [(.read, reg s 19 + 72, 8)]
    | 183 => [(.write, reg s 19 + 72, 8)]
    | 185 => [(.write, s.sp + 32, 16)]
    | 191 => [(.read, reg s 19 + 2184, 8)]
    | 195 => [(.write, s.sp + 160, 8)]
    | 200 => [(.read, s.sp + 168, 8)]
    | 202 => [(.read, reg s 0 + 24, 8)]
    | 203 => [(.read, reg s 0 + 32, 8)]
    | 208 => [(.write, s.sp, 16)]
    | 209 => [(.read, reg s 26, 8)]
    | 211 => [(.write, s.sp + 16, 16)]
    | 213 => [(.write, s.sp + 32, 8)]
    | 220 => [(.read, s.sp + 40, 8)]
    | 224 => [(.write, reg s 28, 8)]
    | 227 => [(.read, s.sp + 80, 16)]
    | 228 => [(.read, s.sp + 64, 16)]
    | 229 => [(.read, s.sp + 48, 16)]
    | 230 => [(.read, s.sp + 32, 16)]
    | 231 => [(.read, s.sp + 16, 16)]
    | 232 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.AppFrames.ARM64
