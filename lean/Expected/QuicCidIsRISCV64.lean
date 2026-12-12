import Expected.QuicEqualRISCV64Call
import Reference.QuicCidIs

noncomputable section
namespace Quic.CidIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Equal (address)

abbrev reg (n : BitVec 5) : regidx := .Regidx n

inductive Site
  | readN | readM | compare | limit | guard | saveN | moveQ | moveN | tail | store | status | finish

def Site.off : Site → Nat
  | .readN => 0 | .readM => 4 | .compare => 8 | .limit => 12 | .guard => 16
  | .saveN => 20 | .moveQ => 24 | .moveN => 28 | .tail => 32
  | .store => 36 | .status => 40 | .finish => 44

def Site.word : Site → BitVec 32
  | .readN => 0x0005b283 | .readM => 0x00063303 | .compare => 0x00629e63
  | .limit => 0x01400313 | .guard => 0x00536a63
  | .saveN => 0x00058293 | .moveQ => 0x00860593 | .moveN => 0x00028613
  | .tail => 0xdf0fb06f | .store => 0x0006b023 | .status => 0x00000513 | .finish => 0x00008067

def Site.lo (s : Site) : BitVec 16 := s.word.setWidth 16
def Site.hi (s : Site) : BitVec 16 := (s.word >>> 16).setWidth 16

def Site.instr : Site → instruction
  | .readN => .LOAD (0, reg 11, reg 5, false, 8)
  | .readM => .LOAD (0, reg 12, reg 6, false, 8)
  | .compare => .BTYPE (28, reg 6, reg 5, .BNE)
  | .limit => .ITYPE (20, reg 0, reg 6, .ADDI)
  | .guard => .BTYPE (20, reg 5, reg 6, .BLTU)
  | .saveN => .ITYPE (0, reg 11, reg 5, .ADDI)
  | .moveQ => .ITYPE (8, reg 12, reg 11, .ADDI)
  | .moveN => .ITYPE (0, reg 5, reg 12, .ADDI)
  | .tail => .JAL (-18960, reg 0)
  | .store => .STORE (0, reg 0, reg 13, 8)
  | .status => .ITYPE (0, reg 0, reg 10, .ADDI)
  | .finish => .JALR (0, reg 1, reg 0)

def Site.addend : Site → Address
  | .limit => 20
  | .moveQ => 8
  | _ => 0

structure Live (mapping : LinuxMapping) (s : RAMMachine) (pc : Address) (site : Site) : Prop where
  atPC : s.regs.get? .PC = some pc
  aligned : Sail.BitVec.access pc 0 = 0#1
  misa : s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  user : s.regs.get? .cur_privilege = some .User
  image : InitialFetchGranules mapping s pc site.lo site.hi

def FetchExpected : Prop :=
  ∀ mapping s pc site, Live mapping s pc site →
    Equal.RISCV64.fetchDecode.run s = .ok (some (4, site.instr)) s

def stage (s : RAMMachine) (pc : Address) : RAMMachine := put s .nextPC (pc + 4#64)

def advance (s : RAMMachine) (pc : Address) (dst : Register) (v : RegisterType dst) : RAMMachine :=
  Equal.RISCV64.advanceReg s (pc + 4#64) dst v

def LoadExpected : Prop :=
  ∀ mapping s pc site source src dst (dstType : RegisterType dst = Address),
    (site = .readN ∧ src = reg 11 ∧ dst = .x5 ∨ site = .readM ∧ src = reg 12 ∧ dst = .x6) →
    Live mapping s pc site → (rX_bits src).run (stage s pc) = .ok source (stage s pc) →
    Equal.RISCV64.ReadGrant mapping (stage s pc) source 8 → source.toNat % 8 = 0 →
    Equal.RISCV64.fetchedStep.run s =
      .ok true (advance s pc dst (dstType.symm ▸ mappedBytes mapping source 8))

def MoveExpected : Prop :=
  ∀ mapping s pc site source src dst (dstType : RegisterType dst = Address),
    (site = .saveN ∧ src = reg 11 ∧ dst = .x5 ∨ site = .moveQ ∧ src = reg 12 ∧ dst = .x11 ∨
     site = .moveN ∧ src = reg 5 ∧ dst = .x12 ∨ site = .limit ∧ src = reg 0 ∧ dst = .x6 ∨
     site = .status ∧ src = reg 0 ∧ dst = .x10) →
    Live mapping s pc site → (rX_bits src).run (stage s pc) = .ok source (stage s pc) →
    Equal.RISCV64.fetchedStep.run s = .ok true (advance s pc dst (dstType.symm ▸ (source + site.addend)))

def BranchExpected : Prop :=
  ∀ mapping s pc n m, Live mapping s pc .compare →
    s.regs.get? .x5 = some n → s.regs.get? .x6 = some m →
    Sail.BitVec.access (pc + 28#64) 0 = 0#1 →
    Equal.RISCV64.fetchedStep.run s =
      .ok true (Equal.RISCV64.setPCs s (if n = m then pc + 4#64 else pc + 28#64))

def GuardExpected : Prop :=
  ∀ mapping s pc count, Live mapping s pc .guard →
    s.regs.get? .x5 = some count → s.regs.get? .x6 = some 20 →
    Sail.BitVec.access (pc + 20#64) 0 = 0#1 →
    Equal.RISCV64.fetchedStep.run s =
      .ok true (Equal.RISCV64.setPCs s (if 20 < count.toNat then pc + 20#64 else pc + 4#64))

def JumpExpected : Prop :=
  ∀ mapping s pc, Live mapping s pc .tail →
    Sail.BitVec.access (pc - 18960#64) 0 = 0#1 →
    Equal.RISCV64.fetchedStep.run s = .ok true (Equal.RISCV64.setPCs s (pc - 18960#64))

def ReturnExpected : Prop :=
  ∀ mapping s pc target, Live mapping s pc .finish → s.regs.get? .x1 = some target →
    Sail.BitVec.access target 0 = 0#1 →
    Equal.RISCV64.fetchedStep.run s = .ok true (Equal.RISCV64.setPCs s target)

def StoreExpected : Prop :=
  ∀ mapping s pc target physical, Live mapping s pc .store →
    s.regs.get? .x13 = some target → target.toNat % 8 = 0 →
    OrdinaryWordWrite (stage s pc) target physical →
    Equal.RISCV64.fetchedStep.run s = .ok true (put (patchWord (stage s pc) physical 0) .PC (pc + 4#64))

end Quic.CidIs.RISCV64
