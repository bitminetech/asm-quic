import Expected.QuicSetLossTimerRFCArtifact
import Expected.QuicSetLossTimerRISCV64

noncomputable section
namespace Quic.SetLossTimer.RFC9002.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def bytes : List UInt8 := Artifact.image .linuxRV

def offsets : List Nat :=
  [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 32, 34, 36, 40, 44, 46, 48, 50, 54, 56, 60, 64, 66, 70, 74, 78, 82, 86, 90, 94, 98, 100, 104, 108, 112, 116, 120, 124, 128, 132, 136, 138, 140, 142, 144, 146, 150, 152, 154, 156, 160, 164, 166, 170, 174, 178, 182, 184, 186, 188, 190, 192, 196, 198, 200, 202, 204, 208, 210, 214, 216, 220, 222, 226, 228, 230, 232, 236, 238, 242, 246, 250, 254, 258, 262, 266, 270, 274, 276, 280, 282, 284, 286, 288, 290, 294, 296, 298, 300, 302, 304, 308, 310, 314, 316, 320, 322, 324, 328, 332, 334, 336, 338, 340, 342, 344, 346]

def halfword (off : Nat) : BitVec 16 := bytes[off + 1]!.toBitVec ++ bytes[off]!.toBitVec

def instructionWidth (off : Nat) : Nat :=
  if (halfword off &&& 3) = 3 then 4 else 2

def WidthsExpected : Prop :=
  (offsets.zip (offsets.drop 1 ++ [bytes.length])).all
    (fun (offset, next) => offset + instructionWidth offset == next) = true

def wordAt (off : Nat) : BitVec 32 := halfword (off + 2) ++ halfword off
def lowCredit : instruction := .MUL (.Regidx 6, .Regidx 5, .Regidx 7, ⟨.Low, .Signed, .Signed⟩)
def highCredit : instruction := .MUL (.Regidx 6, .Regidx 5, .Regidx 28, ⟨.High, .Unsigned, .Unsigned⟩)

def CreditDecodeExpected : Prop :=
  ∀ s : RAMMachine,
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    (currentlyEnabled .Ext_M).run s = .ok true s →
    (currentlyEnabled .Ext_Zmmul).run s = .ok true s →
    (encdec_backwards (wordAt 100)).run s = .ok lowCredit s ∧
    (encdec_backwards (wordAt 104)).run s = .ok highCredit s

end Quic.SetLossTimer.RFC9002.RISCV64
