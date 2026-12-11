import Expected.QuicStreamAtImages
import Reference.QuicStreamAt

namespace Quic.StreamAt.Registered
open Quic.Baseline Quic.Put24.Contract

def littleEndian (bytes : List UInt8) : Nat :=
  bytes.foldr (fun byte rest => byte.toNat + 256 * rest) 0

private def signed (width value : Nat) : Int :=
  if value < 2 ^ (width - 1) then value else (value : Int) - 2 ^ width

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
    let immediate := ((word >>> 31) <<< 20) ||| (((word >>> 12) &&& 255) <<< 12) |||
      (((word >>> 20) &&& 1) <<< 11) ||| (((word >>> 21) &&& 1023) <<< 1)
    if bytes.length = 4 && word &&& 0xfff == 0xef then some (signed 21 immediate) else none

structure Resume where
  stackOffset : Nat
  loadLength : Nat
  addLength : Nat
  deriving DecidableEq

/-- Decode the stack-relative load and state-base addition in the caller. -/
def decodeResume (p : Profile) (bytes : List UInt8) : Option Resume :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    match bytes with
    | [0x48, 0x8b, 0x44, 0x24, displacement, 0x49, 0x8d, 0x04, 0x07] =>
      if displacement.toNat < 128 then some ⟨displacement.toNat, 5, 4⟩ else none
    | _ => none
  | .linuxArm | .windowsArm | .macosArm =>
    let load := littleEndian (bytes.take 4)
    let add := littleEndian (bytes.drop 4)
    if bytes.length = 8 && load &&& 0xffc003ff == 0xf94003e0 && add == 0x8b000360 then
      some ⟨8 * ((load >>> 10) &&& 0xfff), 4, 4⟩ else none
  | .linuxRV =>
    let load := littleEndian (bytes.take 2)
    let add := littleEndian (bytes.drop 2)
    if bytes.length = 4 && load &&& 0xe003 == 0x6002 &&
        (load >>> 7) &&& 31 == 10 && add == 0x9566 then
      some ⟨(((load >>> 2) &&& 7) <<< 6) ||| (((load >>> 12) &&& 1) <<< 5) |||
        (((load >>> 5) &&& 3) <<< 3), 2, 2⟩ else none

def continueAt (resume : Resume) (pc stack state : Address) (readWord : Address → Address) :
    Address × Address :=
  let offset := readWord (stack + BitVec.ofNat 64 resume.stackOffset)
  (pc + BitVec.ofNat 64 (resume.loadLength + resume.addLength), state + offset)

def RosterExpected : Prop :=
  ∀ p site, site ∈ incoming p →
    directDisplacement p site.call = some (-(Int.ofNat site.offset)) ∧
    ∃ resume, decodeResume p site.continuation = some resume ∧
      resume.stackOffset = site.stackOffset ∧ resume.loadLength + resume.addLength = site.continuation.length

def ContinueExpected : Prop :=
  ∀ (p : Profile) (load : Load p) byte executable output stack
    (table index : Address) (layout : Layout table index) readWord,
    LinkedCall p load byte executable output stack →
    readWord output = result table index →
    ∃ site ∈ incoming p, ∃ resume, load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      load.actualCall + BitVec.ofInt 64 (-(Int.ofNat site.offset)) = load.actualEntry ∧
      decodeResume p site.continuation = some resume ∧
      continueAt resume (load.actualCall + BitVec.ofNat 64 p.callLength) stack layout.stateBase readWord =
        (load.actualCall + BitVec.ofNat 64 (p.callLength + site.continuation.length),
          layout.stateBase + result table index) ∧
      (layout.stateBase + result table index).toNat + stride ≤ layout.stateBase.toNat + layout.heapOffset

end Quic.StreamAt.Registered
