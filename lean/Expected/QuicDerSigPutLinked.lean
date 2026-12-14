import Expected.QuicDerSigPutBaseline

namespace Quic.DerSigPut

open Quic.Baseline (Address)
open Quic.DerIntPut (Access address event readAt writeAt sites)
open Quic.Put24.Contract (Load Profile)

def linkedEntry : Profile → Address
  | .linuxX86 => 0x23a290
  | .windowsX86 => 0x1400160e0
  | .macosX86 => 0x10000bc10
  | .linuxArm => 0x24a820
  | .windowsArm => 0x140014980
  | .macosArm => 0x10000b6d0
  | .linuxRV => 0x50420

def linkedCalls : Profile → List Address
  | .linuxX86 => [0x23c2d3, 0x23c98b, 0x23d897]
  | .windowsX86 => [0x140018123, 0x1400187db, 0x1400196e7]
  | .macosX86 => [0x10000dc53, 0x10000e30b, 0x10000f217]
  | .linuxArm => [0x24c5fc, 0x24cb34, 0x24db3c]
  | .windowsArm => [0x14001675c, 0x140016c94, 0x140017c9c]
  | .macosArm => [0x10000d4ac, 0x10000d9e4, 0x10000e9ec]
  | .linuxRV => [0x51cf2, 0x521b8, 0x5301a]

def integerEntry : Profile → Address
  | .linuxX86 => 0x23a230
  | .windowsX86 => 0x140016080
  | .macosX86 => 0x10000bbb0
  | .linuxArm => 0x24a7a0
  | .windowsArm => 0x140014900
  | .macosArm => 0x10000b650
  | .linuxRV => 0x503c0

def integerCalls : Profile → List Address
  | .linuxX86 => [0x23a2ab, 0x23a2cc]
  | .windowsX86 => [0x1400160fb, 0x14001611c]
  | .macosX86 => [0x10000bc2b, 0x10000bc4c]
  | .linuxArm => [0x24a838, 0x24a858]
  | .windowsArm => [0x140014998, 0x1400149b8]
  | .macosArm => [0x10000b6e8, 0x10000b708]
  | .linuxRV => [0x5042e, 0x50442]

def imageX86_64 : List UInt8 :=
  [
    0x48, 0x83, 0xec, 0x28, 0x48, 0x89, 0x3c, 0x24, 0x48, 0x89, 0x74, 0x24,
    0x08, 0x48, 0x89, 0x54, 0x24, 0x10, 0x48, 0x83, 0xc6, 0x02, 0x48, 0x8d,
    0x54, 0x24, 0x18, 0xe8, 0x80, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x3c, 0x24,
    0x48, 0x83, 0xc7, 0x20, 0x48, 0x8b, 0x74, 0x24, 0x08, 0x48, 0x8b, 0x44,
    0x24, 0x18, 0x48, 0x8d, 0x74, 0x06, 0x02, 0x48, 0x8d, 0x54, 0x24, 0x20,
    0xe8, 0x5f, 0xff, 0xff, 0xff, 0x48, 0x8b, 0x44, 0x24, 0x18, 0x48, 0x03,
    0x44, 0x24, 0x20, 0x48, 0x8b, 0x74, 0x24, 0x08, 0xc6, 0x06, 0x30, 0x88,
    0x46, 0x01, 0x48, 0x83, 0xc0, 0x02, 0x48, 0x8b, 0x54, 0x24, 0x10, 0x48,
    0x89, 0x02, 0x31, 0xc0, 0x48, 0x83, 0xc4, 0x28, 0xc3
  ]

def offsetsX86_64 : List Nat :=
  [0, 4, 8, 13, 18, 22, 27, 32, 36, 40, 45, 50, 55, 60, 65, 70, 75, 80, 83, 86, 90, 95, 98, 100, 104]

def imageARM64 : List UInt8 :=
  [
    0xfd, 0x7b, 0xbc, 0xa9, 0xfd, 0x03, 0x00, 0x91, 0xe0, 0x07, 0x01, 0xa9,
    0xe2, 0x13, 0x00, 0xf9, 0x21, 0x08, 0x00, 0x91, 0xe2, 0xa3, 0x00, 0x91,
    0xda, 0xff, 0xff, 0x97, 0xe0, 0x0b, 0x40, 0xf9, 0x00, 0x80, 0x00, 0x91,
    0xe1, 0x0f, 0x40, 0xf9, 0xe3, 0x17, 0x40, 0xf9, 0x21, 0x08, 0x00, 0x91,
    0x21, 0x00, 0x03, 0x8b, 0xe2, 0xc3, 0x00, 0x91, 0xd2, 0xff, 0xff, 0x97,
    0xe0, 0x17, 0x40, 0xf9, 0xe3, 0x1b, 0x40, 0xf9, 0x00, 0x00, 0x03, 0x8b,
    0xe1, 0x0f, 0x40, 0xf9, 0x03, 0x06, 0x80, 0x52, 0x23, 0x00, 0x00, 0x39,
    0x20, 0x04, 0x00, 0x39, 0x00, 0x08, 0x00, 0x91, 0xe2, 0x13, 0x40, 0xf9,
    0x40, 0x00, 0x00, 0xf9, 0x00, 0x00, 0x80, 0xd2, 0xfd, 0x7b, 0xc4, 0xa8,
    0xc0, 0x03, 0x5f, 0xd6
  ]

def offsetsARM64 : List Nat :=
  [0, 4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 76, 80, 84, 88, 92, 96, 100, 104, 108]

def imageRISCV64 : List UInt8 :=
  [
    0x79, 0x71, 0x06, 0xf4, 0x2a, 0xe0, 0x2e, 0xe4, 0x32, 0xe8, 0x89, 0x05,
    0x30, 0x08, 0xef, 0xf0, 0x3f, 0xf9, 0x02, 0x65, 0x13, 0x05, 0x05, 0x02,
    0xa2, 0x65, 0xe2, 0x66, 0x89, 0x05, 0xb6, 0x95, 0x10, 0x10, 0xef, 0xf0,
    0xff, 0xf7, 0x62, 0x65, 0x82, 0x76, 0x36, 0x95, 0xa2, 0x65, 0x93, 0x06,
    0x00, 0x03, 0x23, 0x80, 0xd5, 0x00, 0xa3, 0x80, 0xa5, 0x00, 0x09, 0x05,
    0x42, 0x66, 0x08, 0xe2, 0x01, 0x45, 0xa2, 0x70, 0x45, 0x61, 0x82, 0x80
  ]

def offsetsRISCV64 : List Nat :=
  [0, 2, 4, 6, 8, 10, 12, 14, 18, 20, 24, 26, 28, 30, 32, 34, 38, 40, 42, 44, 46, 50, 54, 58, 60, 62, 64, 66, 68, 70]

def nestedReturn {profile : Profile} (l : Load profile) (offset : Nat) : Address :=
  address l.actualEntry offset

def integerKey (profile : Profile) (p : Public) (second : Bool)
    (returnOffset : Nat) : Quic.DerIntPut.Public :=
  let c := if second then p.s else p.r
  let stack := p.stackBase profile
  let lengthOffset := match profile with
    | .linuxX86 | .windowsX86 | .macosX86 => if second then 40 else 32
    | .linuxRV => if second then 32 else 24
    | _ => if second then 48 else 40
  ⟨p.integerEntry, address p.src (if second then 32 else 0),
    address p.dst (2 + if second then p.r.bytes else 0), address stack lengthOffset,
    stack, address p.entry returnOffset, c.skip, c.pad⟩

def traceX86 (p : Public) : List Access :=
  let b := p.entry
  let stack := p.stackBase .linuxX86
  let read := fun pc off => readAt b pc (address stack off) 8
  let write := fun pc off => writeAt b pc (address stack off) 8
  [event b 0, write 4 8, write 8 16, write 13 24, event b 18, event b 22, write 27 0] ++
  Quic.DerIntPut.traceX86 (integerKey .linuxX86 p false 32) ++
  [read 32 8, event b 36, read 40 16, read 45 32, event b 50, event b 55, write 60 0] ++
  Quic.DerIntPut.traceX86 (integerKey .linuxX86 p true 65) ++
  [read 65 32, read 70 40, read 75 16, writeAt b 80 p.dst 1, writeAt b 83 (address p.dst 1) 1,
    event b 86, read 90 24, writeAt b 95 p.written 8, event b 98, event b 100, read 104 48]

def traceArm (p : Public) : List Access :=
  let b := p.entry
  let stack := p.stackBase .linuxArm
  let read := fun pc off n => readAt b pc (address stack off) n
  let write := fun pc off n => writeAt b pc (address stack off) n
  [write 0 0 16, event b 4, write 8 16 16, write 12 32 8, event b 16, event b 20, event b 24] ++
  Quic.DerIntPut.traceArm (integerKey .linuxArm p false 28) ++
  [read 28 16 8, event b 32, read 36 24 8, read 40 40 8] ++ sites b [44, 48, 52, 56] ++
  Quic.DerIntPut.traceArm (integerKey .linuxArm p true 60) ++
  [read 60 40 8, read 64 48 8, event b 68, read 72 24 8, event b 76,
    writeAt b 80 p.dst 1, writeAt b 84 (address p.dst 1) 1, event b 88,
    read 92 32 8, writeAt b 96 p.written 8, event b 100, read 104 0 16, event b 108]

def traceRV (p : Public) : List Access :=
  let b := p.entry
  let stack := p.stackBase .linuxRV
  let read := fun pc off => readAt b pc (address stack off) 8
  let write := fun pc off => writeAt b pc (address stack off) 8
  [event b 0, write 2 40, write 4 0, write 6 8, write 8 16] ++ sites b [10, 12, 14] ++
  Quic.DerIntPut.traceRV (integerKey .linuxRV p false 18) ++
  [read 18 0, event b 20, read 24 8, read 26 24] ++ sites b [28, 30, 32, 34] ++
  Quic.DerIntPut.traceRV (integerKey .linuxRV p true 38) ++
  [read 38 24, read 40 32, event b 42, read 44 8, event b 46,
    writeAt b 50 p.dst 1, writeAt b 54 (address p.dst 1) 1, event b 58,
    read 60 16, writeAt b 62 p.written 8, event b 64, read 66 40, event b 68, event b 70]

end Quic.DerSigPut

namespace Quic.DerSigPut

open Quic.Baseline (Address)
open Quic.DerIntPut (address)
open Quic.Put24.Contract (Load Profile)

def integerDistance : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 128
  | _ => 96

def nestedEntry {profile : Profile} (l : Load profile) : Address :=
  l.actualEntry - BitVec.ofNat 64 (integerDistance profile)

def nestedSite (profile : Profile) (second : Bool) : Nat :=
  match profile with
  | .linuxX86 | .windowsX86 | .macosX86 => if second then 60 else 27
  | .linuxRV => if second then 34 else 14
  | _ => if second then 56 else 24

structure Linked {profile : Profile} (wrapper : Load profile) (first second : Load profile) : Prop where
  wrapperIdentity : wrapper.linkedEntry = linkedEntry profile ∧
    wrapper.linkedCall ∈ linkedCalls profile
  firstIdentity : first.linkedEntry = integerEntry profile ∧
    first.linkedCall = address (linkedEntry profile) (nestedSite profile false)
  secondIdentity : second.linkedEntry = integerEntry profile ∧
    second.linkedCall = address (linkedEntry profile) (nestedSite profile true)
  firstEntry : first.actualEntry = nestedEntry wrapper
  secondEntry : second.actualEntry = nestedEntry wrapper
  firstCall : first.actualCall = address wrapper.actualEntry (nestedSite profile false)
  secondCall : second.actualCall = address wrapper.actualEntry (nestedSite profile true)
  slides : first.slide = wrapper.slide ∧ second.slide = wrapper.slide

end Quic.DerSigPut
