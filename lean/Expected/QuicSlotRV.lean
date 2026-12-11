import Expected.QuicSlotImages
import Models.RISCV64StableRAM

noncomputable section
namespace Quic.Slot.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

inductive Encoding where
  | short (half : BitVec 16)
  | long (word : BitVec 32)

def Encoding.bytes : Encoding → List UInt8
  | .short w => [UInt8.ofNat w.toNat, UInt8.ofNat (w >>> (8 : Nat)).toNat]
  | .long w => [UInt8.ofNat w.toNat, UInt8.ofNat (w >>> (8 : Nat)).toNat,
      UInt8.ofNat (w >>> (16 : Nat)).toNat, UInt8.ofNat (w >>> (24 : Nat)).toNat]

def decodedSites : List (Nat × Encoding × instruction) :=
  [(0, .short 0x6294, .C_LD (0, c 5, c 5)),
   (2, .long 0x0005b803, .LOAD (0, r 11, r 16, false, 8)),
   (6, .long 0x02069893, .SHIFTIOP (32, r 13, r 17, .SLLI)),
   (10, .long 0x0208d893, .SHIFTIOP (32, r 17, r 17, .SRLI)),
   (14, .long 0x0308f463, .BTYPE (40, r 16, r 17, .BGEU)),
   (18, .long 0x00063803, .LOAD (0, r 12, r 16, false, 8)),
   (22, .long 0x030888b3, .MUL (r 16, r 17, r 17, ⟨.Low, .Signed, .Signed⟩)),
   (26, .long 0x00053803, .LOAD (0, r 10, r 16, false, 8)),
   (30, .short 0x98c2, .C_ADD (r 17, r 16)),
   (32, .long 0x01170833, .RTYPE (r 17, r 14, r 16, .ADD)),
   (36, .long 0x00086283, .LOAD (0, r 16, r 5, true, 4)),
   (40, .short 0x9281, .C_SRLI (32, c 5)),
   (42, .long 0x00d29663, .BTYPE (12, r 13, r 5, .BNE)),
   (46, .long 0x00486283, .LOAD (4, r 16, r 5, true, 4)),
   (50, .long 0x00029363, .BTYPE (6, r 0, r 5, .BNE)),
   (54, .short 0x4881, .C_LI (0, r 17)),
   (56, .long 0x0117b023, .STORE (0, r 17, r 15, 8)),
   (60, .short 0x4501, .C_LI (0, r 10)),
   (62, .short 0x8082, .C_JR (r 1))]

def decodeEncoding : Encoding → SailM instruction
  | .short half => encdec_compressed_backwards half
  | .long word => encdec_backwards word

def DecodeExpected : Prop :=
  decodedSites.flatMap (fun (_, code, _) => code.bytes) = Registered.image .linuxRV ∧
  decodedSites.map (fun (off, code, _) => (off, code.bytes.length)) =
    Registered.retireSites .linuxRV ∧
  ∀ m : RAMMachine,
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    (currentlyEnabled .Ext_M).run m = .ok true m →
    (currentlyEnabled .Ext_Zmmul).run m = .ok true m →
    decodedSites.map (fun (_, code, _) => (decodeEncoding code).run m) =
      decodedSites.map (fun (_, _, ast) => .ok ast m)

end Quic.Slot.RISCV64
