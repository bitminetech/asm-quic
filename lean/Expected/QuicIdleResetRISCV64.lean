import Expected.QuicIdleResetLinked
import Models.RISCV64StableRAM

namespace Quic.IdleReset.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

abbrev r : BitVec 5 → regidx := .Regidx

def mulLow : mul_op := ⟨.Low, .Signed, .Signed⟩

def words : List (BitVec 32 × instruction) :=
  [(0xfc010113, .ITYPE (-64, r 2, r 2, .ADDI)),
   (0x00113023, .STORE (0, r 1, r 2, 8)),
   (0x00a13423, .STORE (8, r 10, r 2, 8)),
   (0x00b13823, .STORE (16, r 11, r 2, 8)),
   (0x00c13c23, .STORE (24, r 12, r 2, 8)),
   (0x7ff50693, .ITYPE (2047, r 10, r 13, .ADDI)),
   (0x1116b283, .LOAD (273, r 13, r 5, false, 8)),
   (0x7f853303, .LOAD (2040, r 10, r 6, false, 8)),
   (0x106253b7, .UTYPE (67109, r 7, .LUI)),
   (0xdd338393, .ITYPE (-557, r 7, r 7, .ADDI)),
   (0x00d39393, .SHIFTIOP (13, r 7, r 7, .SLLI)),
   (0xe3538393, .ITYPE (-459, r 7, r 7, .ADDI)),
   (0x00d39393, .SHIFTIOP (13, r 7, r 7, .SLLI)),
   (0x7ef38393, .ITYPE (2031, r 7, r 7, .ADDI)),
   (0x0063e863, .BTYPE (16, r 6, r 7, .BLTU)),
   (0x3e800393, .ITYPE (1000, r 0, r 7, .ADDI)),
   (0x02730333, .MUL (r 7, r 6, r 6, mulLow)),
   (0x0080006f, .JAL (8, r 0)),
   (0xfff00313, .ITYPE (-1, r 0, r 6, .ADDI)),
   (0x00028863, .BTYPE (16, r 0, r 5, .BEQ)),
   (0x00030463, .BTYPE (8, r 0, r 6, .BEQ)),
   (0x0062f463, .BTYPE (8, r 6, r 5, .BGEU)),
   (0x00028313, .ITYPE (0, r 5, r 6, .ADDI)),
   (0x06030063, .BTYPE (96, r 0, r 6, .BEQ)),
   (0x02613023, .STORE (32, r 6, r 2, 8)),
   (0x00200293, .ITYPE (2, r 0, r 5, .ADDI)),
   (0x02513423, .STORE (40, r 5, r 2, 8)),
   (0x02810593, .ITYPE (40, r 2, r 11, .ADDI)),
   (0x03010613, .ITYPE (48, r 2, r 12, .ADDI)),
   (0xcbdff0ef, .JAL (-836, r 1)),
   (0x02051e63, .BTYPE (60, r 0, r 10, .BNE)),
   (0x03013303, .LOAD (48, r 2, r 6, false, 8)),
   (0x02013383, .LOAD (32, r 2, r 7, false, 8)),
   (0x006302b3, .RTYPE (r 6, r 6, r 5, .ADD)),
   (0x0262e663, .BTYPE (44, r 6, r 5, .BLTU)),
   (0x006282b3, .RTYPE (r 6, r 5, r 5, .ADD)),
   (0x0262e263, .BTYPE (36, r 6, r 5, .BLTU)),
   (0x0072f463, .BTYPE (8, r 7, r 5, .BGEU)),
   (0x00038293, .ITYPE (0, r 7, r 5, .ADDI)),
   (0x01013583, .LOAD (16, r 2, r 11, false, 8)),
   (0x0005b303, .LOAD (0, r 11, r 6, false, 8)),
   (0x006282b3, .RTYPE (r 6, r 5, r 5, .ADD)),
   (0x0062e663, .BTYPE (12, r 6, r 5, .BLTU)),
   (0xfff00313, .ITYPE (-1, r 0, r 6, .ADDI)),
   (0x00629863, .BTYPE (16, r 6, r 5, .BNE)),
   (0xffe00293, .ITYPE (-2, r 0, r 5, .ADDI)),
   (0x0080006f, .JAL (8, r 0)),
   (0xfff00293, .ITYPE (-1, r 0, r 5, .ADDI)),
   (0x00813503, .LOAD (8, r 2, r 10, false, 8)),
   (0x7ff50693, .ITYPE (2047, r 10, r 13, .ADDI)),
   (0x1056b4a3, .STORE (265, r 5, r 13, 8)),
   (0x01813603, .LOAD (24, r 2, r 12, false, 8)),
   (0x00063283, .LOAD (0, r 12, r 5, false, 8)),
   (0x04028463, .BTYPE (72, r 0, r 5, .BEQ)),
   (0x106253b7, .UTYPE (67109, r 7, .LUI)),
   (0xdd338393, .ITYPE (-557, r 7, r 7, .ADDI)),
   (0x00d39393, .SHIFTIOP (13, r 7, r 7, .SLLI)),
   (0xe3538393, .ITYPE (-459, r 7, r 7, .ADDI)),
   (0x00d39393, .SHIFTIOP (13, r 7, r 7, .SLLI)),
   (0x7ef38393, .ITYPE (2031, r 7, r 7, .ADDI)),
   (0x0253e263, .BTYPE (36, r 5, r 7, .BLTU)),
   (0x3e800393, .ITYPE (1000, r 0, r 7, .ADDI)),
   (0x027282b3, .MUL (r 7, r 5, r 5, mulLow)),
   (0x01013583, .LOAD (16, r 2, r 11, false, 8)),
   (0x0005b303, .LOAD (0, r 11, r 6, false, 8)),
   (0x006282b3, .RTYPE (r 6, r 5, r 5, .ADD)),
   (0x0062e663, .BTYPE (12, r 6, r 5, .BLTU)),
   (0xfff00313, .ITYPE (-1, r 0, r 6, .ADDI)),
   (0x00629863, .BTYPE (16, r 6, r 5, .BNE)),
   (0xffe00293, .ITYPE (-2, r 0, r 5, .ADDI)),
   (0x0080006f, .JAL (8, r 0)),
   (0xfff00293, .ITYPE (-1, r 0, r 5, .ADDI)),
   (0x1256b4a3, .STORE (297, r 5, r 13, 8)),
   (0x00000513, .ITYPE (0, r 0, r 10, .ADDI)),
   (0x00013083, .LOAD (0, r 2, r 1, false, 8)),
   (0x04010113, .ITYPE (64, r 2, r 2, .ADDI)),
   (0x00008067, .JALR (0, r 1, r 0))]

def bytes (word : BitVec 32) : List UInt8 :=
  (List.range 4).map fun i => UInt8.ofBitVec ((word >>> (8 * i)).setWidth 8)

structure DecodeFeatures (s : RAMMachine) : Prop where
  noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  mul : (currentlyEnabled .Ext_M).run s = .ok true s
  zmmul : (currentlyEnabled .Ext_Zmmul).run s = .ok true s

def DecodeExpected : Prop :=
  words.flatMap (bytes ∘ Prod.fst) = Linked.byteImage .linuxRV ∧
    ∀ s, DecodeFeatures s →
      ∀ row ∈ words, (encdec_backwards row.1).run s = .ok row.2 s

end Quic.IdleReset.RISCV64
