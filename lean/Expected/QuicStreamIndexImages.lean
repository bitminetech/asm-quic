import Expected.QuicPut24Contract

namespace Quic.StreamIndex.Registered

open Quic.Baseline Quic.Put24.Contract

inductive Caller where | create | free | send
  deriving DecidableEq

structure Site where
  caller : Caller
  offset : Nat
  setup : List UInt8
  call : List UInt8
  continuation : List UInt8
  stackInput : Nat
  stackOutput : Nat

private def le (n value : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (value >>> (8 * i))

def linkedEntry : Profile → Address
  | .linuxX86 => 0x237ea0
  | .windowsX86 => 0x1400138e0
  | .macosX86 => 0x1000095f0
  | .linuxArm => 0x247fd0
  | .windowsArm => 0x140011c60
  | .macosArm => 0x100008d70
  | .linuxRV => 0x4e090

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨.create, 38432,
      le 28 0x2824548d482024748d48000003a0bf8d492024448948f8294ce8894c,
      le 5 0xffff69dbe8, le 12 0x000008888389482824448b48, 32, 40⟩,
     ⟨.free, 38622,
      le 28 0x2824548d482024748d48000003a0bf8d492024448948f8294ce88948,
      le 5 0xffff691de8, le 5 0x28246c8b4c, 32, 40⟩,
     ⟨.send, 57597,
      le 28 0x2824548d482024748d48000003a0bf8d492024448948f8294ce88948,
      le 5 0xffff1efee8, le 9 0x284689492824448b48, 32, 40⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨.create, 39672,
      le 20 0x9101a3e2910183e1910e8360f90033e9cb1b02c9,
      le 4 0x97ffd942, le 8 0xf9044660f94037e0, 96, 104⟩,
     ⟨.free, 39872,
      le 20 0x9101a3e2910183e1910e8360f90033e9cb1b0289,
      le 4 0x97ffd910, le 4 0xf94037f6, 96, 104⟩,
     ⟨.send, 59320,
      le 20 0x910023e2910003e1910e8360f90003e9cb1b0289,
      le 4 0x97ffc612, le 4 0xf94007f9, 0, 8⟩]
  | .linuxRV =>
    [⟨.create, 33206,
      le 14 0x18b0188c3a0c8513f896419a02b3,
      le 4 0xe4bf70ef, le 10 0x08afb4a37ff48f937566, 112, 120⟩,
     ⟨.free, 33380,
      le 14 0x18b0188c3a0c8513f896419902b3,
      le 4 0xd9df70ef, le 2 0x7a66, 112, 120⟩,
     ⟨.send, 50108,
      le 14 0x18b0188c3a0c8513f896419902b3,
      le 4 0xc45f30ef, le 2 0x7be6, 112, 120⟩]

def LinkedCall (p : Profile) (load : Load p) (byte : Address → BitVec 8)
    (executable : Address → Nat → Prop) (slot output callerStack : Address) : Prop :=
  load.linkedEntry = linkedEntry p ∧
    ∃ site ∈ incoming p, load.linkedCall = linkedEntry p + BitVec.ofNat 64 site.offset ∧
      slot = callerStack + BitVec.ofNat 64 site.stackInput ∧
      output = callerStack + BitVec.ofNat 64 site.stackOutput ∧
      let bytes := site.setup ++ site.call ++ site.continuation
      let base := load.actualCall - BitVec.ofNat 64 (site.setup).length
      (Region.mk base bytes.length).Valid ∧ executable base bytes.length ∧
      (Region.mk output 8).Disjoint ⟨base, bytes.length⟩ ∧
      ∀ i (h : i < bytes.length),
        byte (base + BitVec.ofNat 64 i) = bytes[i].toBitVec

def image : Profile → List UInt8
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [0x48,0x8b,0x06,0x48,0x2b,0x07,0x48,0x69,0xc0,0xe9,0xa2,0x0b,0x00,
     0x48,0xc1,0xe8,0x1c,0x48,0x89,0x02,0x31,0xc0,0xc3]
  | .linuxArm | .windowsArm | .macosArm =>
    [0xf9400023, 0xf9400004, 0xcb040063, 0xd2945d25, 0xf2a00165,
     0x9b057c63, 0xd35cfc63, 0xf9000043, 0xd2800000, 0xd65f03c0].flatMap (le 4)
  | .linuxRV =>
    [0x94,0x61,0x18,0x61,0x99,0x8e,0xb7,0xa7,0x0b,0x00,0x93,0x87,0x97,0x2e,0xb3,0x86,0xf6,0x02,
     0xf1,0x82,0x14,0xe2,0x01,0x45,0x82,0x80]

def fetchPadding : Profile → List UInt8
  | .linuxRV => [0x13, 0x00]
  | _ => []

end Quic.StreamIndex.Registered
