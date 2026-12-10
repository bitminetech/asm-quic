import Models.QuicTlsHashRISCV64

noncomputable section
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

/-- The ordinary Linux RAM boundary transports read, write, and execution
grants while architectural controls and memory outside the owned regions
remain unchanged. The scope includes the final aligned fetch granule. -/
structure Boundary (p : Placement) (s : RAMMachine) (base : Address) : Prop where
  profile : ∀ t, Frame s t (allowedWrites p s) →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Frame s t (allowedWrites p s) →
    ∀ i width, (width = 2 ∨ width = 4) → i + width ≤ image.length →
      OrdinaryRead (view p t) t (base + BitVec.ofNat 64 i) width (.InstructionFetch ())
  stackWrite : ∀ t, Frame s t (allowedWrites p s) → ∀ i < 13,
    OrdinaryWordWrite t (slotAddress s i) (p.physical (slotAddress s i))
  stackRead : ∀ t, Frame s t (allowedWrites p s) → ∀ i < 13,
    OrdinaryRead (view p t) t (slotAddress s i) 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr (slotAddress s i)) (.Load .Data)).run t =
      .ok (.Virtaddr (slotAddress s i)) t
  readProfile : ∀ t, Frame s t (allowedWrites p s) → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    t.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run t = .ok mode t
  contiguous : ∀ i < 13, ∀ j < 8,
    p.physical (slotAddress s i + BitVec.ofNat 64 j) =
      p.physical (slotAddress s i) + BitVec.ofNat 64 j
  separateSlots : ∀ i < 13, ∀ k < 13, i ≠ k → ∀ j < 8, ∀ l < 8,
    p.physical (slotAddress s i + BitVec.ofNat 64 j) ≠
      p.physical (slotAddress s k + BitVec.ofNat 64 l)

structure EntryConditions (p : Placement) (base : Address) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some base
  baseAligned : base.toNat % 4 = 0
  codeExtent : base.toNat + 0x7b80 < 2^64
  codeLoaded : ∀ i < image.length, (view p s).byteAt (base + BitVec.ofNat 64 i) = image[i]!.toBitVec
  codeSeparate : ∀ i < image.length,
    ¬ allowedWrites p s (p.physical (base + BitVec.ofNat 64 i)).toNat
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackAligned : (stackPointer s).toNat % 16 = 0
  stackLower : 592 ≤ (stackPointer s).toNat
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  returnAligned : (link s).toNat % 2 = 0
  inputReg : s.regs.get? .x10 = some (tlsPointer s)
  layout : TlsLayout p s (tlsPointer s + 704) (tlsPointer s + 616)
  inputSeparate : ∀ i < 7464,
    ¬ allowedWrites p s (p.physical (tlsPointer s + 704 + BitVec.ofNat 64 i)).toNat
  savedSeparate : ∀ i < 112, let index := (p.physical (frameBase s + BitVec.ofNat 64 i)).toNat
    ¬ owns p (stackPointer s - 592) 480 index ∧ ¬ owns p (tlsPointer s + 616) 32 index
  digestSeparate : ∀ i < 32,
    ¬ owns p (stackPointer s - 592) 480 (p.physical (tlsPointer s + 616 + BitVec.ofNat 64 i)).toNat
  calleeStack : ∀ i < 480,
    p.readable (stackPointer s - 592 + BitVec.ofNat 64 i) ∧
    p.writable (stackPointer s - 592 + BitVec.ofNat 64 i)
  platform : Boundary p s base

def CallerOutcome (p : Placement) (base : Address) (run : RAMMachine → RAMMachine → Prop)
    (s : RAMMachine) : Prop :=
  ∃ entered resumed out, Replay base s 17 entered ∧ run entered resumed ∧ Replay base resumed 15 out ∧
    out.regs.get? .PC = some (link s) ∧ out.regs.get? .x2 = s.regs.get? .x2 ∧
    out.regs.get? .x10 = some 0 ∧ (∀ i < 13, savedGpr out i = savedGpr s i) ∧
    dataBytes p out (tlsPointer s + 616) 32 = (digest p s (tlsPointer s + 704)).toList ∧
    Frame s out (allowedWrites p s)

def EqualExpected : Prop :=
  ∀ (p : Placement) (run : RAMMachine → RAMMachine → Prop) (base : Address) (s : RAMMachine),
    EntryConditions p base s → ShaContract p run base → CallerOutcome p base run s

end Quic.TlsHash.RISCV64
