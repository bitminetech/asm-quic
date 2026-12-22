import Expected.QuicEqualImages
import Reference.QuicEqual

namespace Quic.Equal.Registered
open Quic.Baseline Quic.Put24.Contract

def littleEndian (bytes : List UInt8) : Nat :=
  bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0

private def signed (width value : Nat) : Int :=
  if value < 2 ^ (width - 1) then value else (value : Int) - 2 ^ width

private def jalDisplacement (word : Nat) : Int :=
  let immediate := ((word >>> 31) <<< 20) ||| (((word >>> 12) &&& 255) <<< 12) |||
    (((word >>> 20) &&& 1) <<< 11) ||| (((word >>> 21) &&& 1023) <<< 1)
  signed 21 immediate

def directDisplacement (p : Profile) (bytes : List UInt8) : Option Int :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    if bytes.length = 5 && bytes.head! == 0xe8 then
      some (5 + signed 32 (littleEndian bytes.tail)) else none
  | .linuxArm | .windowsArm | .macosArm =>
    let word := littleEndian bytes
    if bytes.length = 4 && word >>> 26 == 0x25 then
      some (4 * signed 26 (word &&& 0x3ffffff)) else none
  | .linuxRV =>
    let word := littleEndian bytes
    if bytes.length = 4 && word &&& 0xfff == 0xef then some (jalDisplacement word) else none

/-- Decode the unconditional transfer forms used by the two tail callers. -/
def tailDisplacement (p : Profile) (bytes : List UInt8) : Option Int :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    if bytes.length = 5 && bytes.head! == 0xe9 then
      some (5 + signed 32 (littleEndian bytes.tail)) else none
  | .linuxArm | .windowsArm | .macosArm =>
    let word := littleEndian bytes
    if bytes.length = 4 && word >>> 26 == 5 then
      some (4 * signed 26 (word &&& 0x3ffffff)) else none
  | .linuxRV =>
    let word := littleEndian bytes
    if bytes.length = 4 && word &&& 0xfff == 0x6f then some (jalDisplacement word) else none

/-- Recover the result-word displacement from the caller's continuation.
The next instruction either tests the result or subtracts one to form the
Finished error mask. Require the exact result load and subtraction for the latter. -/
def decodeResume (p : Profile) (first second : List UInt8) : Option Nat :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    if first == [0x48,0x8b,0x44,0x24,0x68] && second == [0x83,0xe8,0x01] then some 104
    else if second != [0x48, 0x85, 0xc0] then none else
      match first with
      | [0x48, 0x8b, 0x44, 0x24, off] => if off.toNat < 128 then some off.toNat else none
      | [0x48, 0x8b, 0x84, 0x24, b₀, b₁, b₂, b₃] =>
        if b₃.toNat < 128 then some (littleEndian [b₀,b₁,b₂,b₃]) else none
      | _ => none
  | .linuxArm | .windowsArm | .macosArm =>
    let load := littleEndian first
    let branch := littleEndian second
    if first == [0xe0,0x27,0x40,0xf9] && second == [0x00,0x04,0x00,0xd1] then some 72
    else if first.length = 4 && second.length = 4 &&
        load &&& 0xffc003ff == 0xf94003e0 && branch &&& 0xff00001f == 0xb4000000 then
      some (8 * ((load >>> 10) &&& 0xfff))
    else none
  | .linuxRV =>
    let load := littleEndian first
    let branch := littleEndian second
    if first == [0x6a,0x75] && second == [0x7d,0x15] then some 184
    else if first.length = 2 && load &&& 0xef83 == 0x6502 &&
        ((second.length = 2 && branch &&& 0xe383 == 0xc101) ||
          (second.length = 4 && branch &&& 0x01fff07f == 0x00050063)) then
      some ((((load >>> 2) &&& 7) <<< 6) ||| (((load >>> 12) &&& 1) <<< 5) |||
        (((load >>> 5) &&& 3) <<< 3))
    else none

def continuation {p : Profile} (load : Load p) : Address :=
  load.actualCall + BitVec.ofNat 64 p.callLength

def Linked (p : Profile) (load : Load p) (byte : Address → BitVec 8)
    (executable : Address → Nat → Prop) (countPointer output callerStack : Address) : Prop :=
  ∃ site ∈ incoming p, ∃ offset, decodeResume p site.first site.second = some offset ∧
    load.linkedCall = load.linkedEntry + BitVec.ofNat 64 site.offset ∧
    countPointer = callerStack + BitVec.ofNat 64 (offset - 8) ∧
    output = callerStack + BitVec.ofNat 64 offset ∧
    let bytes := site.call ++ site.first ++ site.second
    (Region.mk load.actualCall bytes.length).Valid ∧
    executable load.actualCall bytes.length ∧
    (Region.mk output 8).Disjoint ⟨load.actualCall, bytes.length⟩ ∧
    ∀ i (h : i < bytes.length),
      byte (load.actualCall + BitVec.ofNat 64 i) = bytes[i].toBitVec

/-- Both wrappers branch to the current image without changing the return address. -/
def TailRosterExpected : Prop :=
  ∀ p, (tailIncoming p).map TailSite.caller = [.bytesIs, .cidIs] ∧
    ∀ site ∈ tailIncoming p,
      tailDisplacement p site.jump = some (-(Int.ofNat site.offset)) ∧
      ∀ entry slide : Address, entry + BitVec.ofNat 64 site.offset + slide +
        BitVec.ofInt 64 (-(Int.ofNat site.offset)) = entry + slide

def RosterExpected : Prop :=
  ∀ p site, site ∈ incoming p →
    site.call.length = p.callLength ∧
    directDisplacement p site.call = some (-(Int.ofNat site.offset)) ∧
    ∃ offset, decodeResume p site.first site.second = some offset ∧ 8 ≤ offset

def ContinueExpected : Prop :=
  ∀ p (load : Load p) byte executable countPointer output stack (readWord : Address → Address),
    Linked p load byte executable countPointer output stack →
    ∃ site ∈ incoming p, ∃ offset, offset ≥ 8 ∧
      load.actualCall + BitVec.ofInt 64 (-(Int.ofNat site.offset)) = load.actualEntry ∧
      (continuation load = load.actualCall + BitVec.ofNat 64 site.call.length) ∧
      decodeResume p site.first site.second = some offset ∧
      readWord (stack + BitVec.ofNat 64 offset) = readWord output

end Quic.Equal.Registered
