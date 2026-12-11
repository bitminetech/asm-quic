import Expected.QuicStreamHandleImages
import Expected.QuicHandleRV

noncomputable section

namespace Quic.StreamHandle.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private abbrev r : BitVec 5 → regidx := .Regidx

def words : List (BitVec 32) :=
  [0xfe010113, 0x00113c23, 0x40a582b3, 0x00513023, 0x16000293, 0x00513423,
   0x00060713, 0x3a050593, 0x00810613, 0x00010693, 0xe79ff0ef, 0x01813083,
   0x02010113, 0x00008067]

def instruction : Nat → instruction
  | 0 => .ITYPE (-32, r 2, r 2, .ADDI)
  | 1 => .STORE (24, r 1, r 2, 8)
  | 2 => .RTYPE (r 10, r 11, r 5, .SUB)
  | 3 => .STORE (0, r 5, r 2, 8)
  | 4 => .ITYPE (352, r 0, r 5, .ADDI)
  | 5 => .STORE (8, r 5, r 2, 8)
  | 6 => .ITYPE (0, r 12, r 14, .ADDI)
  | 7 => .ITYPE (928, r 10, r 11, .ADDI)
  | 8 => .ITYPE (8, r 2, r 12, .ADDI)
  | 9 => .ITYPE (0, r 2, r 13, .ADDI)
  | 10 => .JAL (-392, r 1)
  | 11 => .LOAD (24, r 2, r 1, false, 8)
  | 12 => .ITYPE (32, r 2, r 2, .ADDI)
  | _ => .JALR (0, r 1, r 0)

def DecodeExpected : Prop :=
  ∀ (s : RAMMachine) (i : Fin 14),
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (encdec_backwards words[i.val]!).run s = .ok (instruction i) s

end Quic.StreamHandle.RISCV64
