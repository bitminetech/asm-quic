import Expected.QuicConnIndexImages
import Reference.QuicConnIndex

namespace Quic.ConnIndex.Registered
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
  storeLength : Nat
  storeWidth : Nat
  fieldOffset : Nat
  deriving DecidableEq

/-- Decode the caller's result load and the subsequent slot-index store. -/
def decodeResume (p : Profile) (bytes : List UInt8) : Option Resume :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    match bytes with
    | [0x48,0x8b,0x44,0x24,off,0x66,0x89,0x43,field] =>
      if off.toNat < 128 && field.toNat < 128 then some ⟨off.toNat,5,4,2,field.toNat⟩ else none
    | [0x48,0x8b,0x44,0x24,off,0x49,0x89,0x45,field] =>
      if off.toNat < 128 && field.toNat < 128 then some ⟨off.toNat,5,4,8,field.toNat⟩ else none
    | _ => none
  | .linuxArm | .windowsArm | .macosArm =>
    let load := littleEndian (bytes.take 4)
    let store := littleEndian (bytes.drop 4)
    if bytes.length != 8 || load &&& 0xffc003ff != 0xf94003e0 then none else
    let offset := 8 * ((load >>> 10) &&& 0xfff)
    let field := (store >>> 10) &&& 0xfff
    if store &&& 0xffc003ff == 0x79000260 then some ⟨offset,4,4,2,field*2⟩
    else if store &&& 0xffc003ff == 0xf90002c0 then some ⟨offset,4,4,8,field*8⟩
    else none
  | .linuxRV =>
    let load := littleEndian (bytes.take 2)
    let store := littleEndian (bytes.drop 2)
    if bytes.length != 6 || load &&& 0xe003 != 0x6002 || (load >>> 7) &&& 31 != 10 then none else
    let offset := (((load >>> 2) &&& 7) <<< 6) ||| (((load >>> 12) &&& 1) <<< 5) |||
      (((load >>> 5) &&& 3) <<< 3)
    let field := (((store >>> 25) &&& 127) <<< 5) ||| ((store >>> 7) &&& 31)
    if store &&& 0x01fff07f == 0x00a49023 then some ⟨offset,2,4,2,field⟩
    else if store &&& 0x01fff07f == 0x00aa3023 then some ⟨offset,2,4,8,field⟩
    else none

def callerField : Caller → Nat × Nat
  | .connection => (2, 96)
  | .stream => (8, 8)

def continueAt (resume : Resume) (pc stack object : Address) (readWord : Address → Address) :
    Address × Address × Nat × Address :=
  let index := readWord (stack + BitVec.ofNat 64 resume.stackOffset)
  (pc + BitVec.ofNat 64 (resume.loadLength + resume.storeLength),
    object + BitVec.ofNat 64 resume.fieldOffset, resume.storeWidth,
    BitVec.ofNat 64 (index.toNat % 2^(8*resume.storeWidth)))

def RosterExpected : Prop :=
  ∀ p site, site ∈ incoming p →
    directDisplacement p site.call = some (-(Int.ofNat site.offset)) ∧
    ∃ resume, decodeResume p site.continuation = some resume ∧
      resume.stackOffset = (stackInputs p).2 ∧
      resume.loadLength + resume.storeLength = site.continuation.length ∧
      (resume.storeWidth, resume.fieldOffset) = callerField site.caller

def ContinueExpected : Prop :=
  ∀ (p : Profile) (load : Load p) byte executable slotPtr output stack
    (table slot : Address) (layout : Layout table slot) object readWord,
    LinkedCall p load byte executable slotPtr output stack →
    readWord output = result table slot →
    ∃ site ∈ incoming p, ∃ resume, load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      load.actualCall + BitVec.ofInt 64 (-(Int.ofNat site.offset)) = load.actualEntry ∧
      decodeResume p site.continuation = some resume ∧
      continueAt resume (load.actualCall + BitVec.ofNat 64 p.callLength) stack object readWord =
        (load.actualCall + BitVec.ofNat 64 (p.callLength + site.continuation.length),
          object + BitVec.ofNat 64 (callerField site.caller).2,
          (callerField site.caller).1, layout.index)

end Quic.ConnIndex.Registered
