import Expected.QuicStreamIndexImages
import Reference.QuicStreamIndex

namespace Quic.StreamIndex.Registered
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

structure Prepare where
  sourceRegister : Nat
  metadata : Nat
  slotCell : Nat
  outputCell : Nat
  deriving DecidableEq

/-- Decode the finite caller-preparation instruction forms. The arithmetic
    instruction subtracts the state base, then the store and address
    calculations use the same input cell. -/
def decodePrepare (p : Profile) (bytes : List UInt8) : Option Prepare :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    match bytes with
    | [rex,0x89,mov,0x4c,0x29,0xf8,0x48,0x89,0x44,0x24,cell,
       0x49,0x8d,0xbf,b0,b1,b2,b3,0x48,0x8d,0x74,0x24,slot,0x48,0x8d,0x54,0x24,out] =>
      if (rex == 0x48 || rex == 0x4c) && mov.toNat &&& 0xc7 == 0xc0 &&
          cell == slot && slot.toNat < 128 && out.toNat < 128 && b3.toNat < 128 then
        some ⟨((mov.toNat >>> 3) &&& 7) + 2*(rex.toNat &&& 4),
          littleEndian [b0,b1,b2,b3], slot.toNat, out.toNat⟩
      else none
    | _ => none
  | .linuxArm | .windowsArm | .macosArm =>
    let sub := littleEndian (bytes.take 4)
    let store := littleEndian ((bytes.drop 4).take 4)
    let table := littleEndian ((bytes.drop 8).take 4)
    let slot := littleEndian ((bytes.drop 12).take 4)
    let out := littleEndian (bytes.drop 16)
    let cell := 8*((store >>> 10) &&& 4095)
    if bytes.length == 20 && sub &&& 0xfffffc1f == 0xcb1b0009 &&
        store &&& 0xffc003ff == 0xf90003e9 && table &&& 0xffc003ff == 0x91000360 &&
        slot &&& 0xffc003ff == 0x910003e1 && out &&& 0xffc003ff == 0x910003e2 &&
        (slot >>> 10) &&& 4095 == cell then
      some ⟨(sub >>> 5) &&& 31, (table >>> 10) &&& 4095, cell, (out >>> 10) &&& 4095⟩
    else none
  | .linuxRV =>
    let sub := littleEndian (bytes.take 4)
    let store := littleEndian ((bytes.drop 4).take 2)
    let table := littleEndian ((bytes.drop 6).take 4)
    let slot := littleEndian ((bytes.drop 10).take 2)
    let out := littleEndian (bytes.drop 12)
    let cell := (((store >>> 7) &&& 7) <<< 6) ||| (((store >>> 10) &&& 7) <<< 3)
    let addSP := fun w => (((w >>> 7) &&& 15) <<< 6) ||| (((w >>> 11) &&& 3) <<< 4) |||
      (((w >>> 5) &&& 1) <<< 3) ||| (((w >>> 6) &&& 1) <<< 2)
    if bytes.length == 14 && sub &&& 0xfff07fff == 0x419002b3 &&
        store &&& 0xe07f == 0xe016 && table &&& 0xfffff == 0xc8513 &&
        table >>> 20 < 2048 && slot &&& 0xe01f == 0x000c && out &&& 0xe01f == 0x0010 &&
        addSP slot == cell then
      some ⟨(sub >>> 15) &&& 31, table >>> 20, cell, addSP out⟩
    else none

def streamRegister (p : Profile) (caller : Caller) : Nat :=
  match p, caller with
  | .linuxX86, .create | .windowsX86, .create | .macosX86, .create => 13
  | .linuxX86, _ | .windowsX86, _ | .macosX86, _ => 5
  | .linuxArm, .create | .windowsArm, .create | .macosArm, .create => 22
  | .linuxArm, _ | .windowsArm, _ | .macosArm, _ => 20
  | .linuxRV, .create => 20
  | .linuxRV, _ => 18

def Prepare.execute (prepare : Prepare) (base stack : Address) (register : Nat → Address) :
    Address × Address × Address × Address :=
  (base + BitVec.ofNat 64 prepare.metadata, stack + BitVec.ofNat 64 prepare.slotCell,
   stack + BitVec.ofNat 64 prepare.outputCell, register prepare.sourceRegister - base)

inductive Destination where
  | reg (number : Nat)
  | field (baseRegister offset : Nat)
  deriving DecidableEq

structure Resume where
  stackOffset : Nat
  destination : Destination
  deriving DecidableEq

/-- Decode the output word load and, where present, its full-width store. -/
def decodeResume (p : Profile) (bytes : List UInt8) : Option Resume :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    match bytes with
    | [0x48,0x8b,0x44,0x24,off,0x48,0x89,0x83,b0,b1,b2,b3] =>
      if off.toNat < 128 && b3.toNat < 128 then
        some ⟨off.toNat, .field 3 (littleEndian [b0,b1,b2,b3])⟩ else none
    | [0x4c,0x8b,0x6c,0x24,off] =>
      if off.toNat < 128 then some ⟨off.toNat, .reg 13⟩ else none
    | [0x48,0x8b,0x44,0x24,off,0x48,0x89,0x44,0x24,field] =>
      if off.toNat < 128 && field.toNat < 128 then some ⟨off.toNat, .field 4 field.toNat⟩ else none
    | _ => none
  | .linuxArm | .windowsArm | .macosArm =>
    let load := littleEndian (bytes.take 4)
    let reg := load &&& 31
    let offset := 8 * ((load >>> 10) &&& 0xfff)
    let store := littleEndian (bytes.drop 4)
    if load &&& 0xffc003e0 != 0xf94003e0 then none
    else if bytes.length == 4 then some ⟨offset, .reg reg⟩
    else if bytes.length == 8 && store &&& 0xffc0001f == (0xf9000000 ||| reg) then
      some ⟨offset, .field ((store >>> 5) &&& 31) (8*((store >>> 10) &&& 0xfff))⟩
    else none
  | .linuxRV =>
    let load := littleEndian (bytes.take 2)
    let reg := (load >>> 7) &&& 31
    let offset := (((load >>> 2) &&& 7) <<< 6) ||| (((load >>> 12) &&& 1) <<< 5) |||
      (((load >>> 5) &&& 3) <<< 3)
    let add := littleEndian ((bytes.drop 2).take 4)
    let store := littleEndian (bytes.drop 6)
    if load &&& 0xe003 != 0x6002 || reg == 0 then none
    else if bytes.length == 2 then some ⟨offset, .reg reg⟩
    else if bytes.length == 10 && add &&& 0xfff07fff == 0x7ff00f93 &&
        store &&& 0x01fff07f == (0x000fb023 ||| (reg <<< 20)) then
      let field := (((store >>> 25) &&& 127) <<< 5) ||| ((store >>> 7) &&& 31)
      if field < 2048 then some ⟨offset, .field ((add >>> 15) &&& 31) (2047+field)⟩ else none
    else none

def destination (p : Profile) (caller : Caller) : Destination :=
  match p, caller with
  | .linuxX86, .create | .windowsX86, .create | .macosX86, .create => .field 3 2184
  | .linuxX86, .free | .windowsX86, .free | .macosX86, .free => .reg 13
  | .linuxX86, .send | .windowsX86, .send | .macosX86, .send => .field 4 88
  | .linuxArm, .create | .windowsArm, .create | .macosArm, .create => .field 19 2184
  | .linuxArm, .free | .windowsArm, .free | .macosArm, .free => .reg 22
  | .linuxArm, .send | .windowsArm, .send | .macosArm, .send => .reg 25
  | .linuxRV, .create => .field 9 2184
  | .linuxRV, .free => .reg 20
  | .linuxRV, .send => .reg 23

def RosterExpected : Prop :=
  ∀ p site, site ∈ incoming p →
    directDisplacement p site.call = some (-(Int.ofNat site.offset)) ∧
    decodeResume p site.continuation = some ⟨site.stackOutput, destination p site.caller⟩ ∧
    decodePrepare p site.setup = some ⟨streamRegister p site.caller, Quic.StreamAt.metadataOffset,
      site.stackInput, site.stackOutput⟩

def PrepareExpected : Prop :=
  ∀ p (load : Load p) byte executable slotPtr output stack base slot (register : Nat → Address),
    LinkedCall p load byte executable slotPtr output stack →
    (∀ site ∈ incoming p, load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset →
      register (streamRegister p site.caller) = base + slot) →
    ∃ site ∈ incoming p, ∃ prepare,
      load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      decodePrepare p site.setup = some prepare ∧
      prepare.execute base stack register =
        (base + BitVec.ofNat 64 Quic.StreamAt.metadataOffset, slotPtr, output, slot)

def ContinueExpected : Prop :=
  ∀ (p : Profile) (load : Load p) byte executable slotPtr output stack
    (table slot : Address) (layout : Layout table slot) (readWord : Address → Address),
    LinkedCall p load byte executable slotPtr output stack →
    readWord output = result table slot →
    ∃ site ∈ incoming p, load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      load.actualCall + BitVec.ofInt 64 (-(Int.ofNat site.offset)) = load.actualEntry ∧
      decodeResume p site.continuation = some ⟨site.stackOutput, destination p site.caller⟩ ∧
      readWord (stack + BitVec.ofNat 64 site.stackOutput) = layout.index

end Quic.StreamIndex.Registered
