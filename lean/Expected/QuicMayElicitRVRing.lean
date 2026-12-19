import Expected.QuicMayElicitRVPrefix

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract
open Quic.RingFree.RISCV64

def ringArgs (a : Args) (s : RAMMachine) : CallState where
  entry := s
  pc := RVCall.target
  input := a.conn
  output := stack a + 40
  count := mappedBytes a.mapping (a.conn + 0x8a8) 8
  capacity := mappedBytes a.mapping (a.conn + 0x898) 8
  physical := dest a 40
  target := RVCall.pc + 4

def ringWord (a : Args) : Address :=
  Quic.RingFree.Registered.result (mappedBytes a.mapping (a.conn + 0x8a8) 8)
    (mappedBytes a.mapping (a.conn + 0x898) 8)

/-- The platform guarantees translation and ordinary RAM for the protected
frame after the stack stores. It supplies neither the ring ABI nor a result. -/
structure RingMapping (a : Args) where
  footprint : Nat → Prop
  scope : Address → Nat → MemoryAccessType mem_payload → Prop
  platform : ∀ s, Frame a s → StableOrdinaryRAM (RVCall.afterCall s RVCall.pc RVCall.target) a.mapping footprint scope
  wordPlatform : ∀ s, Frame a s → StableWordRAM (RVCall.afterCall s RVCall.pc RVCall.target) footprint
  separate : ∀ i, i < 8 → ¬ footprint (dest a 40 + BitVec.ofNat 64 i).toNat
  codeScope : ∀ i ∈ offsets,
    scope (RVCall.target + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    scope (RVCall.target + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    scope ((RVCall.target + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ())
  loadScope : ∀ off : Address, off = 0x8a8 ∨ off = 0x898 → scope (a.conn + off) 8 (.Load .Data)
  code : ∀ s, Frame a s → ∀ i ∈ offsets,
    InitialFetchGranules a.mapping (RVCall.afterCall s RVCall.pc RVCall.target)
      (RVCall.target + BitVec.ofNat 64 i) (imageHalf i) (highHalf a.mapping RVCall.target i)
  read : ∀ s, Frame a s → ∀ off : Address, off = 0x8a8 ∨ off = 0x898 →
    OrdinaryRead a.mapping (RVCall.afterCall s RVCall.pc RVCall.target) (a.conn + off) 8 (.Load .Data)
  unmasked : ∀ s, Frame a s → ∀ off : Address, off = 0x8a8 ∨ off = 0x898 →
    let u := RVCall.afterCall s RVCall.pc RVCall.target
    (transform_effective_address (.Virtaddr (a.conn + off)) (.Load .Data)).run u =
      .ok (.Virtaddr (a.conn + off)) u
  write : ∀ s, Frame a s → OrdinaryWordWrite (RVCall.afterCall s RVCall.pc RVCall.target)
    (stack a + 40) (dest a 40)

structure RingGrants (load : Load .linuxRV) (a : Args) : Prop extends PrefixEntry a where
  atRing : load.actualEntry = RVCall.target
  atBranch : load.actualCall = RVCall.pc
  continuationExtent : (Baseline.Region.mk RVCall.pc 6).Valid
  continuationExecutable : ∀ i, i < 2 → a.mapping.executable
    (RVCall.pc + 4 + BitVec.ofNat 64 i)
  protectedCall : (Baseline.Region.mk (stack a + 40) 8).Disjoint ⟨RVCall.pc, 6⟩
  textExtent : (Baseline.Region.mk RVCall.target 24).Valid
  terminalPadding : highHalf a.mapping RVCall.target 20 = 0x0013
  protectedText : (Baseline.Region.mk (stack a + 40) 8).Disjoint ⟨RVCall.target, 24⟩
  stackAligned : (stack a).toNat % 16 = 0
  inputAligned : a.conn.toNat % 8 = 0
  outputAligned : (stack a + 40).toNat % 8 = 0
  inputExtent : (Baseline.Region.mk a.conn 2224).Valid
  outputExtent : (Baseline.Region.mk (stack a + 40) 8).Valid
  codeExtent : (Baseline.Region.mk RVCall.target Quic.RingFree.RISCV64.bytes.length).Valid
  readable : ∀ i, i < 2224 → a.mapping.readable (a.conn + BitVec.ofNat 64 i)
  executableRing : ∀ i, i < Quic.RingFree.RISCV64.bytes.length →
    a.mapping.executable (RVCall.target + BitVec.ofNat 64 i)
  outputInput : ∀ i j, i < 8 → j < 2224 →
    stack a + 40 + BitVec.ofNat 64 i ≠ a.conn + BitVec.ofNat 64 j
  outputCode : ∀ i j, i < 8 → j < Quic.RingFree.RISCV64.bytes.length →
    stack a + 40 + BitVec.ofNat 64 i ≠ RVCall.target + BitVec.ofNat 64 j

def RingFrame (a : Args) (s : RAMMachine) : Prop :=
  ∀ r ∉ [Register.PC, .nextPC, .x1, .x2, .x10, .x11, .x12, .x13, .x14],
    s.regs.get? r = a.initial.regs.get? r

def RingExpected : Prop :=
  ∀ (load : Load .linuxRV) (a : Args), RingGrants load a → RingMapping a →
    ∃ c u ctx t, (prefixSteps 8).run a.initial = .ok true c ∧
      (retireFetched RVCall.dispatch).run c = .ok true u ∧
      LoadedEntry load ⟨ctx, u⟩ ∧ ctx.p = ringArgs a u ∧
      (retireSteps 7).run u = .ok true t ∧ t.regs.get? .PC = some (RVCall.pc + 4) ∧
      t.regs.get? .x2 = some (stack a) ∧ t.regs.get? .x10 = some 0 ∧
      RingFrame a t ∧ t.mem = (patchWord (saved a) (dest a 40) (ringWord a)).mem ∧
      (∀ i, i < 8 → t.mem[(dest a 40 + BitVec.ofNat 64 i).toNat]? =
        some ((ringWord a >>> (8 * i)).setWidth 8))

end Quic.MayElicit.RVImage
