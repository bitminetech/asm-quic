import Expected.QuicSlotImages
import Expected.QuicConnAtCall

namespace Quic.Slot.Registered

open Quic.Baseline Quic.Put24.Contract
open Quic.ConnAt.Registered (directDisplacement littleEndian)

structure Frame where
  size : Nat
  stride : Nat
  deriving DecidableEq

def Frame.forProfile : Profile → Frame
  | .linuxX86 | .windowsX86 | .macosX86 => ⟨8, 0⟩
  | .linuxArm | .windowsArm | .macosArm => ⟨32, 16⟩
  | .linuxRV => ⟨16, 0⟩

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
    if b.length = 38 ∧ readLE b 0 4 = 0x08ec8348 ∧
        readLE b 4 9 = 0xf88949f18948d18949 ∧ readLE b 13 4 = 0x2404c748 ∧
        readLE b 21 6 = 0xb08d49e28948 ∧ readLE b 31 3 = 0xb88d49 then
      some ⟨⟨8, 0⟩, readLE b 34 4, readLE b 27 4, readLE b 17 4⟩
    else none
  | .linuxArm | .windowsArm | .macosArm =>
    let stride := readLE b 20 4
    let count := readLE b 32 4
    let table := readLE b 36 4
    if b.length = 40 ∧ readLE b 0 8 = 0x910003fda9be7bfd ∧
        readLE b 8 12 = 0xaa0003e4aa0103e3aa0203e5 ∧
        stride &&& 0xffe0001f = 0xd2800006 ∧ readLE b 24 8 = 0x910043e2f9000be6 ∧
        table &&& 0xffc003ff = 0x91000080 ∧ count &&& 0xffc003ff = 0x91000081 then
      some ⟨⟨32, 16⟩, (table >>> 10) &&& 4095, (count >>> 10) &&& 4095,
        (stride >>> 5) &&& 65535⟩
    else none
  | .linuxRV =>
    let extra := if site.kind = .connection then 2 else 0
    let stride := readLE b (10 + extra) 4
    let count := readLE b (18 + extra) 4
    let table := readLE b (22 + extra) 4
    if b.length = 26 + extra ∧ readLE b 0 10 = 0x872a86ae87b2e4061141 ∧
        (if extra = 2 then readLE b 10 2 = 0x6805 ∧ stride &&& 0xfffff = 0x80813 ∧
          stride >>> 31 = 1
         else stride &&& 0xfffff = 0x813 ∧ stride >>> 31 = 0) ∧
        readLE b (14 + extra) 4 = 0x860ae042 ∧
        table &&& 0x800fffff = 0x70513 ∧ count &&& 0x800fffff = 0x70593 then
      some ⟨⟨16, 0⟩, table >>> 20, count >>> 20, stride >>> 20⟩
    else none

def decodeContinuation (p : Profile) (bytes : List UInt8) : Option Frame :=
  match p with
  | .linuxX86 | .windowsX86 | .macosX86 =>
    if bytes = [0x48, 0x83, 0xc4, 0x08, 0xc3] then some ⟨8, 0⟩ else none
  | .linuxArm | .windowsArm | .macosArm =>
    if bytes = [0xfd, 0x7b, 0xc2, 0xa8, 0xc0, 0x03, 0x5f, 0xd6] then
      some ⟨32, 16⟩ else none
  | .linuxRV =>
    if bytes = [0xa2, 0x60, 0x41, 0x01, 0x82, 0x80] then some ⟨16, 0⟩ else none

def Site.bytes (site : Site) := site.setup ++ site.call ++ site.continuation

def LinkedCall (p : Profile) (load : Load p) (byte : Address → BitVec 8)
    (executable : Address → Nat → Prop) (kind : TableKind) (state stack table count stride handle output : Address) : Prop :=
  load.linkedEntry = linkedEntry p ∧
  table = state + BitVec.ofNat 64 kind.tableField ∧
  count = state + BitVec.ofNat 64 kind.countField ∧
  stride = stack + BitVec.ofNat 64 (Frame.forProfile p).stride ∧
  (Region.mk handle 8).Disjoint ⟨stack, (Frame.forProfile p).size⟩ ∧
  (Region.mk output 8).Disjoint ⟨stack, (Frame.forProfile p).size⟩ ∧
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

def ContinueExpected : Prop :=
  ∀ (p : Profile) (load : Load p) byte executable kind state stack table count stride handle output,
    LinkedCall p load byte executable kind state stack table count stride handle output →
    ∃ site ∈ incoming p, site.kind = kind ∧
      load.actualCall + BitVec.ofInt 64 (-(Int.ofNat site.offset)) = load.actualEntry ∧
      decodeContinuation p site.continuation = some (Frame.forProfile p)

end Quic.Slot.Registered
