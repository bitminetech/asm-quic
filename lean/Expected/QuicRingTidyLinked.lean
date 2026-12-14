import Expected.QuicPut24Contract

namespace Quic.RingTidy.Linked

open Quic.Put24.Contract Quic.Baseline

structure Site where
  offset : Nat
  instruction : BitVec 40
  continuation : List UInt8

def entry : Profile → Address
  | .linuxX86 => 0x242710
  | .linuxArm => 0x252680
  | .linuxRV => 0x56db0
  | .windowsX86 => 0x14001e560
  | .windowsArm => 0x14001c7e0
  | .macosX86 => 0x100014090
  | .macosArm => 0x100013530

/-- Call sites in order for space discard, acknowledgment and loss timeout. -/
def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨313, 0xfffffec2e8, [0x31, 0xc0]⟩,
     ⟨1766, 0xfffff915e8, [0x48, 0x83, 0x7b, 0x10, 0x00]⟩,
     ⟨3590, 0xfffff1f5e8, [0x48, 0x89, 0xdf]⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨296, 0x97ffffb6, [0x00, 0x00, 0x80, 0xd2]⟩,
     ⟨1768, 0x97fffe46, [0x69, 0x0a, 0x40, 0xf9]⟩,
     ⟨3532, 0x97fffc8d, [0xe0, 0x03, 0x13, 0xaa]⟩]
  | .linuxRV =>
    [⟨258, 0xeffff0ef, [0x01, 0x45]⟩,
     ⟨1484, 0xa35ff0ef, [0x83, 0xb2, 0x04, 0x01]⟩,
     ⟨2970, 0xc66ff0ef, [0x26, 0x85]⟩]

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
