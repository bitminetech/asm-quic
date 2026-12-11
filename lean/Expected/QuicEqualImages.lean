import Expected.QuicPut24Contract

namespace Quic.Equal.Registered
open Quic.Baseline Quic.Put24.Contract

/-- Direct incoming call and the first two continuation instructions for
each linked runner from assembly revision 9cbb4d5dc8be037edd467c6d1676f2b3247967cc. -/
structure Site where
  offset : Nat
  call : List UInt8
  first : List UInt8
  second : List UInt8

private def le (n value : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (value >>> (8 * i))

def linkedEntry : Profile → Address
  | .linuxX86 => 0x237880
  | .windowsX86 => 0x1400132c0
  | .macosX86 => 0x100008fd0
  | .linuxArm => 0x2478e0
  | .windowsArm => 0x140011570
  | .macosArm => 0x100008680
  | .linuxRV => 0x4dab0

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨0x6a05, le 5 0xffff95f6e8, le 5 0x4824448b48, le 3 0xc08548⟩,
     ⟨0x8610, le 5 0xffff79ebe8, le 5 0x3824448b48, le 3 0xc08548⟩,
     ⟨0xb8d7, le 5 0xffff4724e8, le 8 0x8824848b48, le 3 0xc08548⟩,
     ⟨0xbb9f, le 5 0xffff445ce8, le 5 0x2824448b48, le 3 0xc08548⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨0x7114, le 4 0x97ffe3bb, le 4 0xf94017e0, le 4 0xb40000a0⟩,
     ⟨0x8b38, le 4 0x97ffdd32, le 4 0xf9403fe0, le 4 0xb4fffb80⟩,
     ⟨0xc0ac, le 4 0x97ffcfd5, le 4 0xf94037e0, le 4 0xb40007c0⟩,
     ⟨0xc300, le 4 0x97ffcf40, le 4 0xf94007e0, le 4 0xb4000ac0⟩]
  | .linuxRV =>
    [⟨0x5f20, le 4 0x8e0fa0ef, le 2 0x656a, le 2 0xc511⟩,
     ⟨0x7386, le 4 0xc7bf80ef, le 2 0x652a, le 2 0xc901⟩,
     ⟨0x7446, le 4 0xbbbf80ef, le 2 0x652a, le 2 0xdd49⟩,
     ⟨0xa31c, le 4 0xce5f50ef, le 2 0x656e, le 2 0xc561⟩,
     ⟨0xa502, le 4 0xafff50ef, le 2 0x7566, le 4 0x12050063⟩]

def textSize : Profile → Nat
  | .linuxRV => 44
  | _ => 68

def sites : Profile → List (Nat × Nat)
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [(0, 3), (3, 6), (9, 3), (12, 2), (14, 3), (17, 4), (21, 3), (24, 3), (27, 3), (30, 3), (33, 3), (36, 2), (38, 5), (43, 4), (47, 3), (50, 3), (53, 6), (59, 6), (65, 2), (67, 1)]
  | .linuxArm | .windowsArm | .macosArm => (List.range 17).map (fun i => (4 * i, 4))
  | .linuxRV =>
    [(0, 2), (2, 2), (4, 2), (6, 4), (10, 4), (14, 4), (18, 2), (20, 2), (22, 2), (24, 2), (26, 2), (28, 4), (32, 2), (34, 2), (36, 2), (38, 2), (40, 2), (42, 2)]

end Quic.Equal.Registered
