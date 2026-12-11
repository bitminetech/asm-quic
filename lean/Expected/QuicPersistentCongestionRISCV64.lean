import Models.RISCV64WordRAM
import Expected.QuicPersistentCongestionReference
import Requirements.QuicCCLost

noncomputable section
namespace Quic.PersistentCongestion.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.CCLost (Apart AlignedExtent connectionSize relativeAddress TraceEvent)

private abbrev r : BitVec 5 → regidx := .Regidx

inductive Encoding where
  | short (word : BitVec 16)
  | wide (word : BitVec 32)

def image : List UInt8 :=
  [0x05,0x63, 0x13,0x03,0x83,0x8e, 0x2a,0x93, 0x83,0x32,0x03,0x00,
   0x13,0xd3,0xe2,0x03, 0x63,0x17,0x03,0x06, 0x8a,0x02, 0x13,0x03,0x80,0x3e,
   0x63,0xf3,0x62,0x00, 0x9a,0x82, 0x05,0x63, 0x13,0x03,0x03,0x8e, 0x2a,0x93,
   0x03,0x33,0x03,0x00, 0xb3,0x83,0x62,0x00, 0x63,0xe7,0x53,0x04, 0x05,0x63,
   0x13,0x03,0x03,0x83, 0x2a,0x93, 0x03,0x33,0x03,0x00, 0xb3,0x82,0x63,0x00,
   0x63,0xed,0x72,0x02, 0xb3,0x83,0x52,0x00, 0x63,0xe9,0x53,0x02, 0x33,0x83,0x53,0x00,
   0x63,0x65,0x73,0x02, 0x83,0xb2,0x05,0x00, 0x63,0x71,0x53,0x02, 0x05,0x63,
   0x13,0x03,0x83,0x8b, 0x2a,0x93, 0x83,0x32,0x83,0x01, 0x85,0x63, 0x93,0x83,0x03,0x96,
   0x23,0x30,0x73,0x00, 0x23,0x38,0x03,0x00, 0x23,0x30,0x53,0x02, 0x01,0x45, 0x82,0x80]

def fetchImage : List UInt8 := image ++ [0x01,0x00]

def instructions : List (Nat × Encoding × instruction) :=
  [(0, .short 0x6305, .C_LUI (1,r 6)),
   (2, .wide 0x8e830313, .ITYPE (0x8e8,r 6,r 6,.ADDI)),
   (6, .short 0x932a, .C_ADD (r 6,r 10)),
   (8, .wide 0x00033283, .LOAD (0,r 6,r 5,false,8)),
   (12, .wide 0x03e2d313, .SHIFTIOP (62,r 5,r 6,.SRLI)),
   (16, .wide 0x06031763, .BTYPE (110,r 0,r 6,.BNE)),
   (20, .short 0x028a, .C_SLLI (2,r 5)),
   (22, .wide 0x3e800313, .ITYPE (1000,r 0,r 6,.ADDI)),
   (26, .wide 0x0062f363, .BTYPE (6,r 6,r 5,.BGEU)),
   (30, .short 0x829a, .C_MV (r 5,r 6)),
   (32, .short 0x6305, .C_LUI (1,r 6)),
   (34, .wide 0x8e030313, .ITYPE (0x8e0,r 6,r 6,.ADDI)),
   (38, .short 0x932a, .C_ADD (r 6,r 10)),
   (40, .wide 0x00033303, .LOAD (0,r 6,r 6,false,8)),
   (44, .wide 0x006283b3, .RTYPE (r 6,r 5,r 7,.ADD)),
   (48, .wide 0x0453e763, .BTYPE (78,r 5,r 7,.BLTU)),
   (52, .short 0x6305, .C_LUI (1,r 6)),
   (54, .wide 0x83030313, .ITYPE (0x830,r 6,r 6,.ADDI)),
   (58, .short 0x932a, .C_ADD (r 6,r 10)),
   (60, .wide 0x00033303, .LOAD (0,r 6,r 6,false,8)),
   (64, .wide 0x006382b3, .RTYPE (r 6,r 7,r 5,.ADD)),
   (68, .wide 0x0272ed63, .BTYPE (58,r 7,r 5,.BLTU)),
   (72, .wide 0x005283b3, .RTYPE (r 5,r 5,r 7,.ADD)),
   (76, .wide 0x0253e963, .BTYPE (50,r 5,r 7,.BLTU)),
   (80, .wide 0x00538333, .RTYPE (r 5,r 7,r 6,.ADD)),
   (84, .wide 0x02736563, .BTYPE (42,r 7,r 6,.BLTU)),
   (88, .wide 0x0005b283, .LOAD (0,r 11,r 5,false,8)),
   (92, .wide 0x02537163, .BTYPE (34,r 5,r 6,.BGEU)),
   (96, .short 0x6305, .C_LUI (1,r 6)),
   (98, .wide 0x8b830313, .ITYPE (0x8b8,r 6,r 6,.ADDI)),
   (102, .short 0x932a, .C_ADD (r 6,r 10)),
   (104, .wide 0x01833283, .LOAD (24,r 6,r 5,false,8)),
   (108, .short 0x6385, .C_LUI (1,r 7)),
   (110, .wide 0x96038393, .ITYPE (0x960,r 7,r 7,.ADDI)),
   (114, .wide 0x00733023, .STORE (0,r 7,r 6,8)),
   (118, .wide 0x00033823, .STORE (16,r 0,r 6,8)),
   (122, .wide 0x02533023, .STORE (32,r 5,r 6,8)),
   (126, .short 0x4501, .C_LI (0,r 10)),
   (128, .short 0x8082, .C_JR (r 1))]

def offsets : List Nat := instructions.map Prod.fst

def halfword (site : Nat) : BitVec 16 := fetchImage[site+1]!.toBitVec ++ fetchImage[site]!.toBitVec

def decodeAt (site : Nat) : SailM instruction :=
  if isRVC (halfword site) then encdec_compressed_backwards (halfword site)
  else encdec_backwards (halfword (site+2) ++ halfword site)

def DecodeExpected : Prop :=
  ∀ s : RAMMachine,
    (currentlyEnabled .Ext_Zca).run s = .ok true s →
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s →
    ∀ row ∈ instructions, (decodeAt row.1).run s = .ok row.2.2 s

/-- Compressed instructions use their standard RV64 base operations where
the pinned model's compressed ExecuteAs dispatcher does not provide them. -/
def executeSite : instruction → SailM ExecutionResult
  | .C_LUI (imm,dst) => execute_UTYPE (imm.signExtend 20) dst .LUI
  | .C_ADD (dst,src) => execute_RTYPE src dst dst .ADD
  | .C_SLLI (imm,dst) => execute_SHIFTIOP imm dst dst .SLLI
  | .C_MV (dst,src) => execute_RTYPE src (r 0) dst .ADD
  | .C_LI (imm,dst) => execute_ITYPE (imm.signExtend 12) (r 0) dst .ADDI
  | .C_JR src => execute_JALR 0 src (r 0)
  | .ITYPE (imm,src,dst,.ADDI) => execute_ITYPE imm src dst .ADDI
  | .RTYPE (rhs,lhs,dst,.ADD) => execute_RTYPE rhs lhs dst .ADD
  | .SHIFTIOP (imm,src,dst,.SRLI) => execute_SHIFTIOP imm src dst .SRLI
  | .LOAD (imm,src,dst,false,8) => execute_LOAD imm src dst false 8
  | .STORE (imm,src,dst,8) => execute_STORE imm src dst 8
  | .BTYPE (imm,rhs,lhs,.BNE) => execute_BTYPE imm rhs lhs .BNE
  | .BTYPE (imm,rhs,lhs,.BGEU) => execute_BTYPE imm rhs lhs .BGEU
  | .BTYPE (imm,rhs,lhs,.BLTU) => execute_BTYPE imm rhs lhs .BLTU
  | _ => pure (.Illegal_Instruction ())

end Quic.PersistentCongestion.RISCV64
