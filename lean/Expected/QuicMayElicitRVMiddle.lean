import Expected.QuicMayElicitRVPrefix

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def executeSuffix (inst : instruction) : SailM ExecutionResult :=
  let expanded := match inst with
    | .C_LDSP (off, dst) => execute_C_LDSP off dst
    | .C_LI (imm, dst) => execute_C_LI imm dst
    | .C_ADDI16SP x => execute_C_ADDI16SP x
    | .C_JR src => execute_C_JR src
    | _ => .ExecuteAs inst
  match expanded with
  | .ExecuteAs (.ITYPE (imm, src, dst, op)) => execute_ITYPE imm src dst op
  | .ExecuteAs (.RTYPE (rhs, lhs, dst, op)) => execute_RTYPE rhs lhs dst op
  | .ExecuteAs (.LOAD (imm, src, dst, false, 8)) => execute_LOAD imm src dst false 8
  | .ExecuteAs (.STORE (imm, src, base, 8)) => execute_STORE imm src base 8
  | .ExecuteAs (.JALR (imm, src, dst)) => execute_JALR imm src dst
  | _ => pure (.Illegal_Instruction ())

def suffixSteps : Nat → SailM Bool
  | 0 => pure true
  | i + 1 => do
    let done ← suffixSteps i
    if done then retireFetched executeSuffix else pure false

structure Resume where
  start : RAMMachine
  mapping : LinuxMapping
  sp : Address

def word (m : Resume) (p : Address) : Address := mappedBytes m.mapping p 8
def spill (m : Resume) (off : Address) := word m (m.sp + off)
def resumeInput (m : Resume) : Input where
  sentCount := .ofBitVec (word m (spill m 0 + 0x8a8))
  sentCapacity := .ofBitVec (word m (spill m 0 + 0x898))
  inFlight := .ofBitVec (word m (spill m 0 + 0x8b0))
  congestionWindow := .ofBitVec (word m (spill m 0 + 0x8b8))
  packetFlags := .ofBitVec (word m (spill m 8))
  referenceCount := .ofBitVec (word m (spill m 8 + 8))
  spaceFlags := .ofBitVec (word m (spill m 16))
  needsReference := .ofBitVec (word m (spill m 24))

def readSites (m : Resume) : List Address :=
  [m.sp + 0, m.sp + 8, m.sp + 16, m.sp + 24, m.sp + 32, m.sp + 40,
   spill m 8 + 8, spill m 24, spill m 8, spill m 16, spill m 0 + 2224, spill m 0 + 2232]

def scratch : List Register :=
  [.PC, .nextPC, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x28, .x29, .x31]

def Preserved (m : Resume) (s : RAMMachine) : Prop :=
  (∀ r ∉ scratch, s.regs.get? r = m.start.regs.get? r) ∧ s.mem = m.start.mem

structure ReadGrant (m : Resume) (s : RAMMachine) (p : Address) : Prop where
  access : OrdinaryRead m.mapping s p 8 (.Load .Data)
  unmasked : (transform_effective_address (.Virtaddr p) (.Load .Data)).run s = .ok (.Virtaddr p) s
  mstatus : ∃ bits : Address, s.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  mode : ∃ mode, (translationMode .User).run s = .ok mode s

structure MiddleEntry (m : Resume) : Prop where
  pc : m.start.regs.get? .PC = some (atOffset 20)
  sp : m.start.regs.get? .x2 = some m.sp
  isa : m.start.regs.get? .misa = some 0x800000000014112d#64
  user : m.start.regs.get? .cur_privilege = some .User
  supervisor : m.start.regs.get? .senvcfg = some 0#64
  machine : m.start.regs.get? .menvcfg = some 0#64
  aligned : ∀ p ∈ readSites m, p.toNat % 8 = 0
  reads : ∀ s, Preserved m s → ∀ p ∈ readSites m, ReadGrant m s p
  executable : ∀ i : Nat, 20 ≤ i → i < 124 → m.mapping.executable (atOffset i)
  code : ∀ s, Preserved m s → ∀ site ∈ sites, 20 ≤ site.offset → site.offset < 124 →
    let off := site.offset
    InitialFetchGranules m.mapping s (atOffset off) (halfword off) (halfword (off + 2))

def MiddleExpected : Prop :=
  ∀ m, MiddleEntry m → ∃ t, (suffixSteps 29).run m.start = .ok true t ∧
    Preserved m t ∧ t.regs.get? .PC = some (atOffset 124) ∧
    t.regs.get? .x14 = some (spill m 32) ∧
    (RingCutpoint (resumeInput m) (spill m 40) →
      t.regs.get? .x5 = some (decisionWord (resumeInput m)).toBitVec)

end Quic.MayElicit.RVImage
