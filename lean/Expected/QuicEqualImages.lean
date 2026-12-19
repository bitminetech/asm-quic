import Expected.QuicPut24Contract

namespace Quic.Equal.Registered
open Quic.Baseline Quic.Put24.Contract

inductive DirectCaller where
  | onFin
  | onRetry
  | packetIn
  deriving DecidableEq

/-- Direct incoming call and the first two continuation instructions for
each linked runner, relative to the checked symbol address. -/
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

def incoming : Profile → List Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    [⟨.onFin, 0x7ca6, le 5 0xffff8355e8, le 5 0x6824448b48, le 3 0xc08548⟩,
     ⟨.onRetry, 0xdb0a, le 5 0xffff24f1e8, le 8 0x0000008824848b48, le 3 0xc08548⟩,
     ⟨.packetIn, 0xdee6, le 5 0xffff2115e8, le 5 0x2824448b48, le 3 0xc08548⟩]
  | .linuxArm | .windowsArm | .macosArm =>
    [⟨.onFin, 0x7c94, le 4 0x97ffe0db, le 4 0xf94027e0, le 4 0xb4000120⟩,
     ⟨.onRetry, 0xd9ac, le 4 0x97ffc995, le 4 0xf94037e0, le 4 0xb4000c00⟩,
     ⟨.packetIn, 0xdcb0, le 4 0x97ffc8d4, le 4 0xf94007e0, le 4 0xb4000d40⟩]
  | .linuxRV =>
    [⟨.onFin, 0x69be, le 4 0xe42f90ef, le 2 0x756a, le 2 0xcd11⟩,
     ⟨.onRetry, 0xb7f8, le 4 0x809f40ef, le 2 0x656e, le 4 0x12050c63⟩,
     ⟨.packetIn, 0xba74, le 4 0xd8cf40ef, le 2 0x7566, le 4 0x16050063⟩]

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
