import Expected.QuicStreamOutLinked
import Expected.QuicHeapFreeARM64

namespace Quic.StreamOut.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered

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
    | 12 => [(.read, reg s 1, 16)]
    | 15 => [(.read, reg s 1 + 24, 16)]
    | 18 => [(.write, s.sp + 80, 8)]
    | 20 => [(.write, s.sp, 8)]
    | 25 => [(.read, s.sp + 8, 8)]
    | 27 => [(.write, s.sp + 8, 8)]
    | 28 => [(.read, reg s 20 + 48, 8)]
    | 35 => [(.write, s.sp + 48, 8)]
    | 42 => [(.read, s.sp + 56, 8)]
    | 45 => [(.write, reg s 21, 1)]
    | 46 => [(.read, reg s 20 + 32, 8)]
    | 47 => [(.write, s.sp, 8)]
    | 52 => [(.read, s.sp + 16, 8)]
    | 54 => [(.read, reg s 9, 1)]
    | 55 => [(.write, reg s 21, 1)]
    | 58 => [(.read, reg s 20 + 64, 8)]
    | 59 => [(.write, s.sp, 8)]
    | 64 => [(.read, s.sp + 16, 8)]
    | 66 => [(.read, reg s 9, 1)]
    | 67 => [(.write, reg s 21, 1)]
    | 70 => [(.read, reg s 20 + 104, 8)]
    | 71 => [(.write, s.sp, 8)]
    | 76 => [(.read, s.sp + 16, 8)]
    | 78 => [(.read, reg s 9, 1)]
    | 79 => [(.write, reg s 21, 1)]
    | 82 => [(.read, reg s 20 + 48, 8)]
    | 84 => [(.write, reg s 20 + 48, 8)]
    | 86 => [(.write, s.sp + 32, 16)]
    | 94 => [(.read, reg s 20 + 48, 8)]
    | 101 => [(.write, s.sp + 48, 8)]
    | 108 => [(.read, s.sp + 56, 8)]
    | 111 => [(.write, reg s 21, 1)]
    | 112 => [(.read, reg s 20 + 32, 8)]
    | 113 => [(.write, s.sp, 8)]
    | 118 => [(.read, s.sp + 16, 8)]
    | 120 => [(.read, reg s 9, 1)]
    | 121 => [(.write, reg s 21, 1)]
    | 124 => [(.read, reg s 20 + 64, 8)]
    | 125 => [(.write, s.sp, 8)]
    | 130 => [(.read, s.sp + 16, 8)]
    | 132 => [(.read, reg s 9, 1)]
    | 133 => [(.write, reg s 21, 1)]
    | 136 => [(.read, reg s 20 + 48, 8)]
    | 138 => [(.write, reg s 20 + 48, 8)]
    | 140 => [(.write, s.sp + 32, 16)]
    | 148 => [(.read, reg s 20 + 48, 8)]
    | 157 => [(.write, s.sp + 48, 8)]
    | 164 => [(.read, s.sp + 56, 8)]
    | 167 => [(.write, reg s 21, 1)]
    | 168 => [(.read, reg s 20 + 32, 8)]
    | 169 => [(.write, s.sp, 8)]
    | 174 => [(.read, s.sp + 16, 8)]
    | 176 => [(.read, reg s 9, 1)]
    | 177 => [(.write, reg s 21, 1)]
    | 180 => [(.read, reg s 20 + 336, 8)]
    | 181 => [(.write, s.sp, 8)]
    | 186 => [(.read, s.sp + 16, 8)]
    | 188 => [(.read, reg s 9, 1)]
    | 189 => [(.write, reg s 21, 1)]
    | 193 => [(.write, s.sp + 32, 16)]
    | 201 => [(.read, reg s 20 + 48, 8)]
    | 203 => [(.write, reg s 20 + 48, 8)]
    | 204 => [(.read, reg s 20 + 48, 8)]
    | 207 => [(.read, reg s 20 + 128, 8)]
    | 210 => [(.read, reg s 20 + 136, 16)]
    | 217 => [(.read, reg s 20 + 136, 16)]
    | 219 => [(.write, reg s 20 + 136, 8)]
    | 224 => [(.write, s.sp, 16)]
    | 228 => [(.read, reg s 20 + 48, 8)]
    | 231 => [(.read, reg s 20 + 96, 16)]
    | 239 => [(.read, reg s 20 + 48, 8)]
    | 241 => [(.write, reg s 20 + 48, 8)]
    | 242 => [(.read, reg s 20 + 104, 8)]
    | 243 => [(.read, reg s 20 + 96, 8)]
    | 245 => [(.read, reg s 20 + 120, 8)]
    | 250 => [(.read, reg s 19 + 2112, 8)]
    | 251 => [(.read, reg s 19 + 2120, 8)]
    | 256 => [(.read, reg s 20 + 48, 8)]
    | 269 => [(.write, s.sp, 16)]
    | 270 => [(.write, s.sp + 16, 16)]
    | 272 => [(.read, reg s 26, 8)]
    | 273 => [(.write, s.sp + 32, 16)]
    | 276 => [(.write, s.sp + 48, 16)]
    | 285 => [(.read, s.sp + 64, 16)]
    | 291 => [(.read, s.sp + 8, 16)]
    | 292 => [(.read, reg s 20 + 104, 8)]
    | 294 => [(.write, reg s 20 + 104, 8)]
    | 295 => [(.read, reg s 19 + 2120, 8)]
    | 297 => [(.write, reg s 19 + 2120, 8)]
    | 301 => [(.read, reg s 20 + 48, 8)]
    | 303 => [(.write, reg s 20 + 48, 8)]
    | 304 => [(.read, s.sp + 80, 8)]
    | 306 => [(.write, reg s 28, 8)]
    | 309 => [(.read, s.sp + 80, 16)]
    | 310 => [(.read, s.sp + 64, 16)]
    | 311 => [(.read, s.sp + 48, 16)]
    | 312 => [(.read, s.sp + 32, 16)]
    | 313 => [(.read, s.sp + 16, 16)]
    | 314 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.StreamOut.ARM64
