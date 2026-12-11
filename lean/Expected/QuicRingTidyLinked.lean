import Expected.QuicPut24Contract

namespace Quic.RingTidy.Linked

open Quic.Put24.Contract Quic.Baseline

structure Site where
  offset : Nat
  instruction : BitVec 40
  continuation : List UInt8

def entry : Profile → Address
  | .linuxX86 => 0x23f330
  | .linuxArm => 0x24f030
  | .linuxRV => 0x53ea0
  | .windowsX86 => 0x14001ad30
  | .windowsArm => 0x140018c80
  | .macosX86 => 0x100010a40
  | .macosArm => 0x10000fd90

/-- Call sites in order for space discard, acknowledgment and loss timeout. -/
def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨293, 0xfffffed6e8, [0x48, 0x83, 0xc4, 0x48]⟩,
     ⟨1315, 0xfffffad8e8, [0xe8, 0x33, 0x03, 0, 0]⟩,
     ⟨2625, 0xfffff5bae8, [0xe8, 0x15, 0xfe, 0xff, 0xff]⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨276, 0x97ffffbb, [0xfb, 0x73, 0x45, 0xa9]⟩,
     ⟨1360, 0x97fffeac, [0xcb, 0, 0, 0x94]⟩,
     ⟨2688, 0x97fffd60, [0x7f, 0xff, 0xff, 0x97]⟩]
  | .linuxRV =>
    [⟨238, 0xf13ff0ef, [0x82, 0x60]⟩,
     ⟨1152, 0xb81ff0ef, [0xef, 0, 0xc0, 0x2d]⟩,
     ⟨2272, 0xf20ff0ef, [0xef, 0xf0, 0xdf, 0xe7]⟩]

def callBytes (profile : Profile) (site : Site) : List UInt8 :=
  (List.range profile.callLength).map fun i => UInt8.ofBitVec ((site.instruction >>> (8 * i)).setWidth 8)

def isDirectCall (profile : Profile) (site : Site) : Bool :=
  let x := site.instruction
  match profile with
  | .linuxX86 | .windowsX86 | .macosX86 => x.extractLsb' 0 8 == 0xe8
  | .linuxArm | .windowsArm | .macosArm => x.extractLsb' 26 6 == 0b100101
  | .linuxRV => x.extractLsb' 0 12 == 0x0ef

def displacement (profile : Profile) (site : Site) : Address :=
  let x := site.instruction
  match profile with
  | .linuxX86 | .windowsX86 | .macosX86 => (x.extractLsb' 8 32).signExtend 64 + 5
  | .linuxArm | .windowsArm | .macosArm => (x.extractLsb' 0 26).signExtend 64 <<< (2 : Nat)
  | .linuxRV =>
    ((x.extractLsb' 31 1) ++ (x.extractLsb' 12 8) ++ (x.extractLsb' 20 1) ++
      (x.extractLsb' 21 10) ++ 0#1).signExtend 64

def TargetsExpected : Prop :=
  ∀ profile, ((incoming profile).all fun site =>
    isDirectCall profile site && (BitVec.ofNat 64 site.offset + displacement profile site == 0)) = true

def LinkedCall (p : Profile) (load : Load p) (site : Site) (readByte : Address → BitVec 8) : Prop :=
  load.linkedEntry = entry p ∧ site ∈ incoming p ∧
    load.linkedCall = entry p + BitVec.ofNat 64 site.offset ∧
    ∀ i (bound : i < (callBytes p site ++ site.continuation).length),
      readByte (load.actualCall + BitVec.ofNat 64 i) = (callBytes p site ++ site.continuation)[i].toBitVec

def LoadedTargetExpected : Prop :=
  ∀ (p : Profile) (load : Load p) site bytes, LinkedCall p load site bytes →
    load.actualCall + displacement p site = load.actualEntry

end Quic.RingTidy.Linked
