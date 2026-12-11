import Expected.QuicOnAckRVEntry

noncomputable section
namespace Quic.OnAck.RISCV64.Caller

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

inductive Link where
  | initial
  | retirementRebound

def Link.callWord : Link → BitVec 32
  | .initial => 0xbd7fc0ef
  | .retirementRebound => 0xba7fc0ef

def Link.displacement : Link → BitVec 21
  | .initial => -13354#21
  | .retirementRebound => -13402#21

/-- Nine instructions from the accepted parser tail plus the final JAL.
The literals are little-endian values taken from the Linux linked intervals. -/
def compressed : List (Nat × BitVec 16 × instruction) :=
  [(0, 0x018c, .C_ADDI4SPN (.Cregidx 3, 48)),
   (26, 0x8566, .C_MV (.Regidx 10, .Regidx 25)),
   (28, 0x8656, .C_MV (.Regidx 12, .Regidx 21))]

def base (link : Link) : List (Nat × BitVec 32 × instruction) :=
  [(2, 0x419482b3, .RTYPE (.Regidx 25, .Regidx 9, .Regidx 5, .SUB)),
   (6, 0x0055b023, .STORE (0, .Regidx 5, .Regidx 11, 8)),
   (10, 0x0145b423, .STORE (8, .Regidx 20, .Regidx 11, 8)),
   (14, 0x0185b823, .STORE (16, .Regidx 24, .Regidx 11, 8)),
   (18, 0x058d3283, .LOAD (88, .Regidx 26, .Regidx 5, false, 8)),
   (22, 0x0055bc23, .STORE (24, .Regidx 5, .Regidx 11, 8)),
   (30, link.callWord, .JAL (link.displacement, .Regidx 1))]

def DecodeExpected : Prop :=
  ∀ (link : Link) (s : RAMMachine),
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (compressed.map fun (_, word, _) => (encdec_compressed_backwards word).run s) =
      (compressed.map fun (_, _, i) => .ok i s) ∧
    ((base link).map fun (_, word, _) => (encdec_backwards word).run s) =
      ((base link).map fun (_, _, i) => .ok i s)

def CompressionExpected : Prop :=
  execute_C_ADDI4SPN (.Cregidx 3) 48 = .ExecuteAs (.ITYPE (192, .Regidx 2, .Regidx 11, .ADDI)) ∧
  execute_C_MV (.Regidx 10) (.Regidx 25) = .ExecuteAs (.RTYPE (.Regidx 25, .Regidx 0, .Regidx 10, .ADD)) ∧
  execute_C_MV (.Regidx 12) (.Regidx 21) = .ExecuteAs (.RTYPE (.Regidx 21, .Regidx 0, .Regidx 12, .ADD))

end Quic.OnAck.RISCV64.Caller
