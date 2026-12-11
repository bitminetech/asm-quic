import Expected.QuicSlotImages
import Expected.QuicConnAtCall

namespace Quic.Slot.Registered

open Quic.Baseline Quic.Put24.Contract
open Quic.ConnAt.Registered (directDisplacement littleEndian)

structure Frame where
  size : Nat
  handle : Nat
  stride : Nat
  output : Nat
  deriving DecidableEq

def Frame.forProfile : Profile → Frame
  | .linuxX86 | .windowsX86 | .macosX86 => ⟨24, 0, 8, 16⟩
  | .linuxArm | .windowsArm | .macosArm => ⟨48, 16, 24, 32⟩
  | .linuxRV => ⟨32, 0, 8, 16⟩

structure Setup where
  frame : Frame
  tableField : Nat
  countField : Nat
  stride : Nat
  deriving DecidableEq

private def readLE (bytes : List UInt8) (offset width : Nat) : Nat :=
  littleEndian ((bytes.drop offset).take width)

def decodeSetup (p : Profile) (site : Site) : Option Setup :=
  let b := site.setup
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    if b.length = 47 ∧ readLE b 0 3 = 0xec8348 ∧ readLE b 4 9 = 0x082444c748243c8948 ∧
        readLE b 17 3 = 0xbf8d49 ∧ readLE b 24 3 = 0xb78d49 ∧
        b.drop 31 = [0x48, 0x8d, 0x54, 0x24, 0x08, 0x48, 0x89, 0xe1,
          0x4d, 0x89, 0xf8, 0x4c, 0x8d, 0x4c, 0x24, 0x10] then
      some ⟨⟨readLE b 3 1, 0, 8, 16⟩, readLE b 20 4, readLE b 27 4, readLE b 13 4⟩
    else none
  | .linuxArm | .windowsArm | .macosArm =>
    let stride := readLE b 8 4
    let table := readLE b 16 4
    let count := readLE b 20 4
    if b.length = 40 ∧ readLE b 0 8 = 0x910003fda9bd7bfd ∧
        stride &&& 0xffe0001f = 0xd2800006 ∧ readLE b 12 4 = 0xa9011be0 ∧
        table &&& 0xffc003ff = 0x91000360 ∧ count &&& 0xffc003ff = 0x91000361 ∧
        b.drop 24 = [0xe2, 0x63, 0x00, 0x91, 0xe3, 0x43, 0x00, 0x91,
          0xe4, 0x03, 0x1b, 0xaa, 0xe5, 0x83, 0x00, 0x91] then
      some ⟨⟨48, 16, 24, 32⟩, (table >>> 10) &&& 4095, (count >>> 10) &&& 4095,
        (stride >>> 5) &&& 65535⟩
    else none
  | .linuxRV =>
    let extra := if site.kind = .connection then 2 else 0
    let stride := readLE b (4 + extra) 4
    let table := readLE b (12 + extra) 4
    let count := readLE b (16 + extra) 4
    if b.length = 28 + extra ∧ readLE b 0 4 = 0xec061101 ∧
        (if extra = 2 then readLE b 4 2 = 0x6805 ∧ stride &&& 0xfffff = 0x80813
         else stride &&& 0xfffff = 0x813) ∧
        readLE b (8 + extra) 4 = 0xe442e02a ∧
        table &&& 0xfffff = 0xc8513 ∧ count &&& 0xfffff = 0xc8593 ∧
        b.drop (20 + extra) = [0x30, 0x00, 0x8a, 0x86, 0x66, 0x87, 0x1c, 0x08] then
      let scale := stride >>> 20
      some ⟨⟨32, 0, 8, 16⟩, table >>> 20, count >>> 20, scale⟩
    else none

def decodeContinuation (p : Profile) (bytes : List UInt8) : Option Frame :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    if bytes = [0x48, 0x8b, 0x44, 0x24, 0x10, 0x48, 0x85, 0xc0, 0x74, 0x03,
        0x4c, 0x01, 0xf8, 0x48, 0x83, 0xc4, 0x18, 0xc3] then some ⟨24, 0, 8, 16⟩ else none
  | .linuxArm | .windowsArm | .macosArm =>
    if bytes = [0xe0, 0x13, 0x40, 0xf9, 0x40, 0x00, 0x00, 0xb4, 0x60, 0x03,
        0x00, 0x8b, 0xfd, 0x7b, 0xc3, 0xa8, 0xc0, 0x03, 0x5f, 0xd6] then
      some ⟨48, 16, 24, 32⟩ else none
  | .linuxRV =>
    if bytes = [0x42, 0x65, 0x11, 0xc1, 0x66, 0x95, 0xe2, 0x60,
        0x05, 0x61, 0x82, 0x80] then some ⟨32, 0, 8, 16⟩ else none

def Site.bytes (site : Site) := site.setup ++ site.call ++ site.continuation

def LinkedCall (p : Profile) (load : Load p) (byte : Address → BitVec 8)
    (executable : Address → Nat → Prop) (kind : TableKind) (state stack table count stride handle output : Address) : Prop :=
  load.linkedEntry = linkedEntry p ∧
  table = state + BitVec.ofNat 64 kind.tableField ∧
  count = state + BitVec.ofNat 64 kind.countField ∧
  stride = stack + BitVec.ofNat 64 (Frame.forProfile p).stride ∧
  handle = stack + BitVec.ofNat 64 (Frame.forProfile p).handle ∧
  output = stack + BitVec.ofNat 64 (Frame.forProfile p).output ∧
  ∃ site ∈ incoming p, site.kind = kind ∧
    load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
    let start := load.actualCall - BitVec.ofNat 64 site.setup.length
    (Region.mk start site.bytes.length).Valid ∧ executable start site.bytes.length ∧
    (Region.mk output 8).Disjoint ⟨start, site.bytes.length⟩ ∧
    ∀ i (h : i < site.bytes.length), byte (start + BitVec.ofNat 64 i) = site.bytes[i].toBitVec

def RosterExpected : Prop :=
  ∀ p site, site ∈ incoming p →
    directDisplacement p site.call = some (-(Int.ofNat site.offset)) ∧
    decodeSetup p site = some ⟨Frame.forProfile p, site.kind.tableField,
      site.kind.countField, site.kind.stride⟩ ∧
    decodeContinuation p site.continuation = some (Frame.forProfile p)

def continueAt (frame : Frame) (state stack : Word) (readWord : Word → Word) : Word :=
  let offset := readWord (stack + BitVec.ofNat 64 frame.output)
  if offset = 0 then 0 else state + offset

def ContinueExpected : Prop :=
  ∀ (p : Profile) (load : Load p) byte executable kind state stack table count stride handle output readWord
    (offset : Word),
    LinkedCall p load byte executable kind state stack table count stride handle output →
    readWord output = offset →
    ∃ site ∈ incoming p, site.kind = kind ∧
      load.actualCall + BitVec.ofInt 64 (-(Int.ofNat site.offset)) = load.actualEntry ∧
      decodeContinuation p site.continuation = some (Frame.forProfile p) ∧
      continueAt (Frame.forProfile p) state stack readWord = pointer state offset

end Quic.Slot.Registered
