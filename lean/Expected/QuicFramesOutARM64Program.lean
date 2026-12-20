import Expected.QuicFramesOutLinked
import Expected.QuicHeapFreeARM64

namespace Quic.FramesOut.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered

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
    | 0 => [(.write, s.sp - 128, 16)]
    | 2 => [(.write, s.sp + 16, 16)]
    | 3 => [(.write, s.sp + 32, 16)]
    | 4 => [(.write, s.sp + 48, 16)]
    | 5 => [(.write, s.sp + 64, 16)]
    | 6 => [(.write, s.sp + 80, 16)]
    | 9 => [(.read, reg s 1, 16)]
    | 13 => [(.read, reg s 2 + 32, 8)]
    | 14 => [(.read, reg s 1 + 16, 8)]
    | 19 => [(.read, reg s 19 + 8, 8)]
    | 22 => [(.read, reg s 26 + 72, 8)]
    | 24 => [(.read, reg s 26 + 40, 8)]
    | 25 => [(.read, reg s 26, 8)]
    | 31 => [(.read, reg s 26 + 48, 8)]
    | 32 => [(.read, reg s 27 + 208, 8)]
    | 36 => [(.write, s.sp, 16)]
    | 42 => [(.read, s.sp + 16, 8)]
    | 46 => [(.read, reg s 27 + 208, 8)]
    | 47 => [(.write, s.sp, 16)]
    | 48 => [(.write, s.sp + 16, 8)]
    | 53 => [(.read, s.sp + 24, 8)]
    | 57 => [(.write, reg s 26 + 40, 8)]
    | 59 => [(.write, reg s 26 + 48, 8)]
    | 60 => [(.read, reg s 26, 8)]
    | 62 => [(.write, reg s 26, 8)]
    | 64 => [(.read, reg s 19 + 72, 8)]
    | 77 => [(.write, reg s 21, 1)]
    | 79 => [(.write, reg s 21, 1)]
    | 80 => [(.write, reg s 21, 1)]
    | 81 => [(.write, reg s 21, 1)]
    | 84 => [(.write, reg s 21, 1)]
    | 86 => [(.read, reg s 19 + 80, 8)]
    | 87 => [(.write, s.sp + 32, 8)]
    | 89 => [(.write, s.sp + 40, 8)]
    | 90 => [(.write, s.sp + 64, 8)]
    | 97 => [(.read, s.sp + 64, 8)]
    | 99 => [(.read, s.sp + 48, 8)]
    | 101 => [(.read, reg s 1, 1)]
    | 102 => [(.write, reg s 0, 1)]
    | 105 => [(.write, reg s 0, 1)]
    | 107 => [(.read, reg s 19 + 72, 8)]
    | 110 => [(.write, reg s 21, 1)]
    | 114 => [(.write, s.sp + 192, 8)]
    | 118 => [(.read, s.sp + 200, 8)]
    | 120 => [(.read, reg s 0, 8)]
    | 126 => [(.write, s.sp + 192, 8)]
    | 130 => [(.read, s.sp + 200, 8)]
    | 132 => [(.read, reg s 0, 8)]
    | 137 => [(.read, reg s 19 + 72, 8)]
    | 139 => [(.write, reg s 19 + 72, 8)]
    | 141 => [(.read, reg s 26 + 384, 8)]
    | 142 => [(.read, reg s 26 + 376, 8)]
    | 146 => [(.write, s.sp + 80, 8)]
    | 153 => [(.read, s.sp + 88, 8)]
    | 158 => [(.read, reg s 26 + 384, 8)]
    | 159 => [(.read, reg s 26 + 376, 8)]
    | 164 => [(.write, reg s 21, 1)]
    | 165 => [(.write, s.sp + 80, 16)]
    | 168 => [(.write, s.sp + 32, 8)]
    | 170 => [(.write, s.sp + 40, 8)]
    | 171 => [(.write, s.sp + 64, 8)]
    | 178 => [(.read, s.sp + 64, 8)]
    | 180 => [(.read, s.sp + 48, 8)]
    | 182 => [(.read, reg s 1, 1)]
    | 183 => [(.write, reg s 0, 1)]
    | 186 => [(.read, s.sp + 80, 16)]
    | 188 => [(.write, s.sp, 8)]
    | 189 => [(.write, s.sp + 16, 8)]
    | 193 => [(.read, s.sp + 16, 8)]
    | 194 => [(.read, s.sp + 8, 1)]
    | 195 => [(.write, reg s 0, 1)]
    | 196 => [(.read, s.sp + 9, 1)]
    | 197 => [(.write, reg s 0 + 1, 1)]
    | 199 => [(.read, reg s 26 + 368, 8)]
    | 201 => [(.read, s.sp + 80, 16)]
    | 204 => [(.write, s.sp + 208, 8)]
    | 206 => [(.write, s.sp + 216, 8)]
    | 212 => [(.read, s.sp + 216, 8)]
    | 214 => [(.read, s.sp + 208, 8)]
    | 217 => [(.read, reg s 1, 8)]
    | 218 => [(.write, reg s 0, 8)]
    | 222 => [(.read, reg s 1, 1)]
    | 223 => [(.write, reg s 0, 1)]
    | 227 => [(.read, s.sp + 80, 16)]
    | 229 => [(.write, reg s 26 + 384, 8)]
    | 232 => [(.write, s.sp + 80, 16)]
    | 240 => [(.read, reg s 19 + 8, 8)]
    | 244 => [(.read, reg s 26, 8)]
    | 245 => [(.write, s.sp, 16)]
    | 248 => [(.write, s.sp + 16, 16)]
    | 255 => [(.read, s.sp + 32, 8)]
    | 257 => [(.read, reg s 23 + 40, 8)]
    | 260 => [(.read, reg s 26, 8)]
    | 265 => [(.read, reg s 19 + 72, 8)]
    | 271 => [(.write, s.sp + 80, 8)]
    | 278 => [(.read, s.sp + 88, 8)]
    | 281 => [(.write, reg s 21, 1)]
    | 284 => [(.read, reg s 19 + 72, 8)]
    | 286 => [(.write, reg s 19 + 72, 8)]
    | 287 => [(.read, reg s 26, 8)]
    | 289 => [(.write, reg s 26, 8)]
    | 291 => [(.write, reg s 25, 8)]
    | 294 => [(.read, s.sp + 80, 16)]
    | 295 => [(.read, s.sp + 64, 16)]
    | 296 => [(.read, s.sp + 48, 16)]
    | 297 => [(.read, s.sp + 32, 16)]
    | 298 => [(.read, s.sp + 16, 16)]
    | 299 => [(.read, s.sp, 16)]
    | _ => []⟩

end Quic.FramesOut.ARM64
