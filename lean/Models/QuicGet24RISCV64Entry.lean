import Models.QuicGet24RISCV64Call
import Models.RISCV64StableRAM

noncomputable section
namespace Quic.Get24.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

structure UserProfile (s : RAMMachine) : Prop where
  misa : s.regs.get? .misa = some 0x800000000014112d#64
  supervisor : s.regs.get? .senvcfg = some 0#64
  machine : s.regs.get? .menvcfg = some 0#64
  privilege : s.regs.get? .cur_privilege = some .User


structure ImageGrants (p : CallState) (mapping : LinuxMapping)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop) : Prop where
  aligned : ∀ i, i ∈ ([0,4,8,12,14,16,20,24,28,30] : List Nat) →
    Sail.BitVec.access (p.pc + BitVec.ofNat 64 i) 0 = 0#1
  scopes : ∀ i, i ∈ ([0,4,8,12,14,16,20,24,28,30] : List Nat) →
    scope (p.pc + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (p.pc + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((p.pc + BitVec.ofNat 64 i) + 2#64) 2 (.InstructionFetch ())
  grant0 : InitialFetchGranules mapping p.entry (p.pc + 0#64) 0x4283 0x0005
  grant1 : InitialFetchGranules mapping p.entry (p.pc + 4#64) 0x4303 0x0015
  grant2 : InitialFetchGranules mapping p.entry (p.pc + 8#64) 0x4383 0x0025
  grant3 : InitialFetchGranules mapping p.entry (p.pc + 12#64) 0x02c2 0x0322
  grant4 : InitialFetchGranules mapping p.entry (p.pc + 14#64) 0x0322 0xe2b3
  grant5 : InitialFetchGranules mapping p.entry (p.pc + 16#64) 0xe2b3 0x0062
  grant6 : InitialFetchGranules mapping p.entry (p.pc + 20#64) 0xe2b3 0x0072
  grant7 : InitialFetchGranules mapping p.entry (p.pc + 24#64) 0xb023 0x0055
  grant8 : InitialFetchGranules mapping p.entry (p.pc + 28#64) 0x4501 0x8082
  grant9 : InitialFetchGranules mapping p.entry (p.pc + 30#64) 0x8082 0x0000


structure EntryGrants (p : CallState) (input output : Address) (mapping : LinuxMapping)
    (footprint : Nat → Prop) (scope : Address → Nat → MemoryAccessType mem_payload → Prop) : Prop where
  entryPC : p.entry.regs.get? .PC = some p.pc
  inputReg : p.entry.regs.get? .x10 = some input
  outputReg : p.entry.regs.get? .x11 = some output
  linkReg : p.entry.regs.get? .x1 = some p.target
  outputAligned : output.toNat % 8 = 0
  targetAligned : Sail.BitVec.access p.target 0 = 0#1
  profile : UserProfile p.entry
  image : ImageGrants p mapping scope
  word : Quic.RISCV64.WordRAM.OrdinaryWordWrite p.entry output p.physical
  unmasked : ∀ i, i < 3 → (transform_effective_address
    (.Virtaddr (input + sign_extend (m := 64) (BitVec.ofNat 12 i))) (.Load .Data)).run p.entry =
      .ok (.Virtaddr (input + sign_extend (m := 64) (BitVec.ofNat 12 i))) p.entry
  readScope : ∀ i, i < 3 → scope (input + sign_extend (m := 64) (BitVec.ofNat 12 i)) 1 (.Load .Data)
  read : ∀ i, i < 3 → OrdinaryRead mapping p.entry (input + sign_extend (m := 64) (BitVec.ofNat 12 i)) 1 (.Load .Data)
  byte0 : p.a = mapping.byteAt input
  byte1 : p.b = mapping.byteAt (input + 1#64)
  byte2 : p.c = mapping.byteAt (input + 2#64)


end Quic.Get24.RISCV64
