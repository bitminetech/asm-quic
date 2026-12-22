import Models.QuicEqualRISCV64
import Models.QuicCopyRISCV64
import Expected.QuicPeerIDOkLinked
import Expected.QuicHeapFreeRISCV64

noncomputable section

namespace Quic.PeerIDOk.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.PeerIDOk.Registered

def copyOff : Nat := 2^64 - 9200

def compareOff : Nat := 2^64 - 1904
def equalOff : Nat := 2^64 - 9088
def compareImage : List (BitVec 8) :=
  [0x83,0xb2,0x05,0x00,
   0x03,0xb3,0x06,0x00,
   0x63,0x9c,0x62,0x00,
   0x93,0x82,0x05,0x00,
   0x93,0x05,0x06,0x00,
   0x13,0x86,0x02,0x00,
   0x93,0x06,0x07,0x00,
   0x6f,0xe0,0x4f,0xbd,
   0x23,0x30,0x07,0x00,
   0x13,0x05,0x00,0x00,
   0x67,0x80,0x00,0x00]

def sites := rvSites ++ Quic.Copy.RISCV64.sites.map (copyOff + ·) ++
  (List.range 11).map (fun i => compareOff + 4 * i) ++ Quic.Equal.RISCV64.sites.map (equalOff + ·)

def validBytes (off n : Nat) := off+n ≤ 304 ∨ (copyOff ≤ off ∧ off+n ≤ copyOff+52) ∨
  (compareOff ≤ off ∧ off+n ≤ compareOff+44) ∨ (equalOff ≤ off ∧ off+n ≤ equalOff+46)

def codeByte (i : Nat) : BitVec 8 :=
  if i < 304 then (fetchImage .linuxRV)[i]!.toBitVec
  else if compareOff ≤ i then compareImage[i-compareOff]!
  else if equalOff ≤ i then (Quic.Equal.RISCV64.imageBytes ++ [0x13,0])[i-equalOff]!
  else Quic.Copy.RISCV64.imageBytes[i-copyOff]!

def halfword (off : Nat) : BitVec 16 := codeByte (off+1) ++ codeByte off

def fetchWidth (pc : Address) (off : Nat) : Nat :=
  if is_aligned_vaddr (.Virtaddr pc) 4 || !isRVC (halfword off) then 4 else 2

def observe (pc : Address) (off : Nat) (s : RAMMachine) : Event :=
  ⟨pc, fetchWidth pc off, match off with
    | 2 => [(.write, reg s .x2, 8)]
    | 4 => [(.write, reg s .x2 + 8, 8)]
    | 6 => [(.write, reg s .x2 + 16, 8)]
    | 8 => [(.write, reg s .x2 + 24, 8)]
    | 10 => [(.write, reg s .x2 + 32, 8)]
    | 12 => [(.write, reg s .x2 + 40, 8)]
    | 14 => [(.write, reg s .x2 + 48, 8)]
    | 16 => [(.write, reg s .x2 + 56, 8)]
    | 18 => [(.write, reg s .x2 + 64, 8)]
    | 20 => [(.write, reg s .x2 + 72, 8)]
    | 22 => [(.write, reg s .x2 + 80, 8)]
    | 24 => [(.write, reg s .x2 + 88, 8)]
    | 26 => [(.write, reg s .x2 + 96, 8)]
    | 28 => [(.read, reg s .x18 + 312, 8)]
    | 40 => [(.write, reg s .x2 + 270, 1)]
    | 44 => [(.write, reg s .x2 + 271, 1)]
    | 56 => [(.write, reg s .x2 + 320, 8)]
    | 60 => [(.write, reg s .x2 + 328, 8)]
    | 76 => [(.read, reg s .x2 + 328, 8)]
    | 80 => [(.read, reg s .x2 + 320, 8)]
    | 96 => [(.read, reg s .x11, 8)]
    | 98 => [(.write, reg s .x10, 8)]
    | 110 => [(.read, reg s .x11, 1)]
    | 114 => [(.write, reg s .x10, 1)]
    | 132 => [(.write, reg s .x2 + 128, 8)]
    | 138 => [(.write, reg s .x2 + 112, 8)]
    | 142 => [(.write, reg s .x2 + 120, 8)]
    | 152 => [(.write, reg s .x2 + 320, 8)]
    | 156 => [(.write, reg s .x2 + 328, 8)]
    | 172 => [(.read, reg s .x2 + 328, 8)]
    | 176 => [(.read, reg s .x2 + 320, 8)]
    | 192 => [(.read, reg s .x11, 8)]
    | 194 => [(.write, reg s .x10, 8)]
    | 206 => [(.read, reg s .x11, 1)]
    | 210 => [(.write, reg s .x10, 1)]
    | 228 => [(.write, reg s .x2 + 264, 8)]
    | 252 => [(.read, reg s .x18 + 648, 8)]
    | 256 => [(.write, reg s .x2 + 336, 8)]
    | 258 => [(.write, reg s .x2 + 344, 8)]
    | 270 => [(.read, reg s .x2 + 352, 8)]
    | 272 => [(.read, reg s .x2, 8)]
    | 274 => [(.read, reg s .x2 + 8, 8)]
    | 276 => [(.read, reg s .x2 + 16, 8)]
    | 278 => [(.read, reg s .x2 + 24, 8)]
    | 280 => [(.read, reg s .x2 + 32, 8)]
    | 282 => [(.read, reg s .x2 + 40, 8)]
    | 284 => [(.read, reg s .x2 + 48, 8)]
    | 286 => [(.read, reg s .x2 + 56, 8)]
    | 288 => [(.read, reg s .x2 + 64, 8)]
    | 290 => [(.read, reg s .x2 + 72, 8)]
    | 292 => [(.read, reg s .x2 + 80, 8)]
    | 294 => [(.read, reg s .x2 + 88, 8)]
    | 296 => [(.read, reg s .x2 + 96, 8)]
    | _ =>
      if off = copyOff then [(.read, reg s .x12, 8)]
      else if off = copyOff+16 then [(.read, reg s .x11, 8)]
      else if off = copyOff+18 then [(.write, reg s .x10, 8)]
      else if off = copyOff+30 then [(.read, reg s .x11, 1)]
      else if off = copyOff+34 then [(.write, reg s .x10, 1)]
      else if off = compareOff then [(.read, reg s .x11, 8)]
      else if off = compareOff+4 then [(.read, reg s .x13, 8)]
      else if off = compareOff+32 then [(.write, reg s .x14, 8)]
      else if off = equalOff then [(.read, reg s .x12, 8)]
      else if off = equalOff+6 then [(.read, reg s .x10, 1)]
      else if off = equalOff+10 then [(.read, reg s .x11, 1)]
      else if off = equalOff+32 then [(.write, reg s .x13, 8)]
      else []⟩

def expand (inst : instruction) : instruction :=
  let result := match inst with
    | .C_OR (dst, src) => execute_C_OR dst src
    | .C_LUI (imm, dst) => execute_C_LUI imm dst
    | .C_SUB (dst, src) => execute_C_SUB dst src
    | .C_ANDI (imm, dst) => execute_C_ANDI imm dst
    | .C_SLLI (imm, dst) => execute_C_SLLI imm dst
    | .C_BNEZ (off, src) => execute_C_BNEZ off src
    | .C_ADDI16SP imm => execute_C_ADDI16SP imm
    | .C_ADDI4SPN (dst, off) => execute_C_ADDI4SPN dst off
    | .C_SWSP (off, src) => execute_C_SWSP off src
    | .C_SDSP (off, src) => execute_C_SDSP off src
    | .C_LDSP (off, dst) => execute_C_LDSP off dst
    | _ => .Illegal_Instruction ()
  match result with
  | .ExecuteAs instruction => instruction
  | _ => Quic.HeapFree.RISCV64.expand inst

def executeLeaf (inst : instruction) : SailM ExecutionResult :=
  match Quic.HeapFree.RISCV64.expand (expand inst) with
  | .MUL (rhs, lhs, dst, op) => execute_MUL rhs lhs dst op
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | .LOAD (imm, src, dst, signed, size) => execute_LOAD imm src dst signed size
  | .STORE (imm, src, dst, size) => execute_STORE imm src dst size
  | .ITYPE (imm, src, dst, op) => execute_ITYPE imm src dst op
  | .RTYPE (rhs, lhs, dst, op) => execute_RTYPE rhs lhs dst op
  | .SHIFTIOP (imm, src, dst, op) => execute_SHIFTIOP imm src dst op
  | .BTYPE (imm, rhs, lhs, op) => execute_BTYPE imm rhs lhs op
  | .JAL (imm, dst) => execute_JAL imm dst
  | .JALR (imm, src, dst) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def retire : SailM Bool :=
  retireFetched executeLeaf

end Quic.PeerIDOk.RISCV64
