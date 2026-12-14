import Expected.QuicPut24Contract

namespace Quic.Equal.Registered
open Quic.Baseline Quic.Put24.Contract

inductive DirectCaller where
  | onFin
  | onRetry
  | packetIn
  deriving DecidableEq

/-- Direct incoming call and the first two continuation instructions for
each linked runner from assembly revision a9e70b6d91d8ad93ff56689f778dd22e27629100. -/
structure Site where
  caller : DirectCaller
  offset : Nat
  call : List UInt8
  first : List UInt8
  second : List UInt8

inductive TailCaller where
  | cidIs
  | bytesIs
  deriving DecidableEq

structure TailSite where
  caller : TailCaller
  offset : Nat
  jump : List UInt8

private def le (n value : Nat) : List UInt8 :=
  (List.range n).map fun i => UInt8.ofNat (value >>> (8 * i))

def linkedEntry : Profile → Address
  | .linuxX86 => 0x238060
  | .linuxArm => 0x248240
  | .linuxRV => 0x4e310
  | .windowsX86 => 0x140013eb0
  | .windowsArm => 0x1400123a0
  | .macosX86 => 0x1000099e0
  | .macosArm => 0x1000090f0

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨.onFin, 0x7d76, le 5 0xffff8285e8, le 5 0x6824448b48, le 3 0xc08548⟩,
     ⟨.onRetry, 0xda0a, le 5 0xffff25f1e8, le 8 0x8824848b48, le 3 0xc08548⟩,
     ⟨.packetIn, 0xddea, le 5 0xffff2211e8, le 5 0x2824448b48, le 3 0xc08548⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨.onFin, 0x7db4, le 4 0x97ffe093, le 4 0xf94027e0, le 4 0xb4000120⟩,
     ⟨.onRetry, 0xd91c, le 4 0x97ffc9b9, le 4 0xf94037e0, le 4 0xb4000c00⟩,
     ⟨.packetIn, 0xdc28, le 4 0x97ffc8f6, le 4 0xf94007e0, le 4 0xb4000ce0⟩]
  | .linuxRV =>
    [⟨.onFin, 0x6a8e, le 4 0xd72f90ef, le 2 0x756a, le 2 0xcd11⟩,
     ⟨.onRetry, 0xb778, le 4 0x889f40ef, le 2 0x656e, le 4 0x12050c63⟩,
     ⟨.packetIn, 0xb9f4, le 4 0xe0cf40ef, le 2 0x7566, le 4 0x14050b63⟩]

def tailIncoming : Profile → List TailSite
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨.bytesIs, 0x1cf6, le 5 0xffffe305e9⟩,
     ⟨.cidIs, 0x5e18, le 5 0xffffa1e3e9⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨.bytesIs, 0x2030, le 4 0x17fff7f4⟩,
     ⟨.cidIs, 0x6064, le 4 0x17ffe7e7⟩]
  | .linuxRV =>
    [⟨.bytesIs, 0x1c2c, le 4 0xbd4fe06f⟩,
     ⟨.cidIs, 0x53d0, le 4 0xc31fa06f⟩]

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
