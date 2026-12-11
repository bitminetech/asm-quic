import Models.QuicOnAckPortableLinks
import Models.RISCV64LinuxRAM

noncomputable section
namespace Quic.OnAck.RISCV64

open LeanRV64D LeanRV64D.Functions

def readByte (offset : Nat) : Nat := Linked.Portable.riscv64Image.read offset

def half (offset : Nat) : BitVec 16 :=
  BitVec.ofNat 16 (Linked.readLE readByte offset 2)

def word (offset : Nat) : BitVec 32 :=
  BitVec.ofNat 32 (Linked.readLE readByte offset 4)

def compressedSites : List (Nat × instruction) :=
  [(0x1c, .C_MV (.Regidx 25, .Regidx 10)),
    (0x1e, .C_LD (0, .Cregidx 3, .Cregidx 1)),
    (0x20, .C_ADD (.Regidx 9, .Regidx 25)),
    (0x26, .C_MV (.Regidx 19, .Regidx 12))]

def baseSites : List (Nat × instruction) :=
  [(0x22, .LOAD (8, .Regidx 11, .Regidx 18, false, 8)),
    (0x28, .LOAD (16, .Regidx 11, .Regidx 20, false, 8)),
    (0x2c, .LOAD (24, .Regidx 11, .Regidx 21, false, 8))]

end Quic.OnAck.RISCV64
