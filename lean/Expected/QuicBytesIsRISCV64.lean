import Expected.QuicEqualRISCV64Call
import Reference.QuicBytesIs

noncomputable section
namespace Quic.BytesIs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Equal (Address address)

abbrev reg (n : BitVec 5) : regidx := .Regidx n

inductive Site
  | readN | readM | compare | saveN | moveQ | moveN | moveOut | tail | store | status | finish

def Site.off : Site → Nat
  | .readN => 0 | .readM => 4 | .compare => 8 | .saveN => 12 | .moveQ => 16
  | .moveN => 20 | .moveOut => 24 | .tail => 28 | .store => 32 | .status => 36 | .finish => 40

def Site.word : Site → BitVec 32
  | .readN => 0x0005b283 | .readM => 0x0006b303 | .compare => 0x00629c63
  | .saveN => 0x00058293 | .moveQ => 0x00060593 | .moveN => 0x00028613
  | .moveOut => 0x00070693 | .tail => 0xce4fe06f | .store => 0x00073023
  | .status => 0x00000513 | .finish => 0x00008067

def Site.lo (s : Site) : BitVec 16 := s.word.setWidth 16
def Site.hi (s : Site) : BitVec 16 := (s.word >>> 16).setWidth 16

def Site.instr : Site → instruction
  | .readN => .LOAD (0, reg 11, reg 5, false, 8)
  | .readM => .LOAD (0, reg 13, reg 6, false, 8)
  | .compare => .BTYPE (24, reg 6, reg 5, .BNE)
  | .saveN => .ITYPE (0, reg 11, reg 5, .ADDI)
  | .moveQ => .ITYPE (0, reg 12, reg 11, .ADDI)
  | .moveN => .ITYPE (0, reg 5, reg 12, .ADDI)
  | .moveOut => .ITYPE (0, reg 14, reg 13, .ADDI)
  | .tail => .JAL (-6940, reg 0)
  | .store => .STORE (0, reg 0, reg 14, 8)
  | .status => .ITYPE (0, reg 0, reg 10, .ADDI)
  | .finish => .JALR (0, reg 1, reg 0)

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
    (site = .readN ∧ src = reg 11 ∧ dst = .x5 ∨ site = .readM ∧ src = reg 13 ∧ dst = .x6) →
    Live mapping s pc site → (rX_bits src).run (stage s pc) = .ok source (stage s pc) →
    Equal.RISCV64.ReadGrant mapping (stage s pc) source 8 → source.toNat % 8 = 0 →
    Equal.RISCV64.fetchedStep.run s =
      .ok true (advance s pc dst (dstType.symm ▸ mappedBytes mapping source 8))

def MoveExpected : Prop :=
  ∀ mapping s pc site source src dst (dstType : RegisterType dst = Address),
    (site = .saveN ∧ src = reg 11 ∧ dst = .x5 ∨ site = .moveQ ∧ src = reg 12 ∧ dst = .x11 ∨
     site = .moveN ∧ src = reg 5 ∧ dst = .x12 ∨ site = .moveOut ∧ src = reg 14 ∧ dst = .x13 ∨
     site = .status ∧ src = reg 0 ∧ dst = .x10) →
    Live mapping s pc site → (rX_bits src).run (stage s pc) = .ok source (stage s pc) →
    Equal.RISCV64.fetchedStep.run s = .ok true (advance s pc dst (dstType.symm ▸ source))

def BranchExpected : Prop :=
  ∀ mapping s pc n m, Live mapping s pc .compare →
    s.regs.get? .x5 = some n → s.regs.get? .x6 = some m →
    Sail.BitVec.access (pc + 24#64) 0 = 0#1 →
    Equal.RISCV64.fetchedStep.run s =
      .ok true (Equal.RISCV64.setPCs s (if n = m then pc + 4#64 else pc + 24#64))

def JumpExpected : Prop :=
  ∀ mapping s pc, Live mapping s pc .tail →
    Sail.BitVec.access (pc - 6940#64) 0 = 0#1 →
    Equal.RISCV64.fetchedStep.run s = .ok true (Equal.RISCV64.setPCs s (pc - 6940#64))

def ReturnExpected : Prop :=
  ∀ mapping s pc target, Live mapping s pc .finish → s.regs.get? .x1 = some target →
    Sail.BitVec.access target 0 = 0#1 →
    Equal.RISCV64.fetchedStep.run s = .ok true (Equal.RISCV64.setPCs s target)

def StoreExpected : Prop :=
  ∀ mapping s pc target physical, Live mapping s pc .store →
    s.regs.get? .x14 = some target → target.toNat % 8 = 0 →
    OrdinaryWordWrite (stage s pc) target physical →
    Equal.RISCV64.fetchedStep.run s = .ok true (put (patchWord (stage s pc) physical 0) .PC (pc + 4#64))

end Quic.BytesIs.RISCV64
