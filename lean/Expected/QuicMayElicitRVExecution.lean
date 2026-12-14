import Expected.QuicMayElicitRVRing
import Expected.QuicMayElicitRVSuffix

noncomputable section
namespace Quic.MayElicit.RVImage

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract
open Quic.RingFree.RISCV64

def stackOffsets : List Address := [0, 8, 16, 24, 32, 40, 48]

def OutsideStack (a : Args) (i : Nat) : Prop :=
  ∀ k ∈ stackOffsets, ∀ j, j < 8 → i ≠ (dest a k + BitVec.ofNat 64 j).toNat

def StackOnly (a : Args) (s : RAMMachine) : Prop :=
  ∀ i, OutsideStack a i → s.mem[i]? = a.initial.mem[i]?

def fields (a : Args) : List Address :=
  [a.conn + 0x8a8, a.conn + 0x898, a.conn + 0x8b0, a.conn + 0x8b8,
   a.packet, a.packet + 8, a.space, a.needs]

def reads (a : Args) : List Address :=
  [stack a + 0, stack a + 8, stack a + 16, stack a + 24, stack a + 32, stack a + 40,
   a.packet + 8, a.needs, a.packet, a.space, a.conn + 2224, a.conn + 2232]

def entryInput (a : Args) : Input where
  sentCount := .ofBitVec (mappedBytes a.mapping (a.conn + 0x8a8) 8)
  sentCapacity := .ofBitVec (mappedBytes a.mapping (a.conn + 0x898) 8)
  inFlight := .ofBitVec (mappedBytes a.mapping (a.conn + 0x8b0) 8)
  congestionWindow := .ofBitVec (mappedBytes a.mapping (a.conn + 0x8b8) 8)
  packetFlags := .ofBitVec (mappedBytes a.mapping a.packet 8)
  referenceCount := .ofBitVec (mappedBytes a.mapping (a.packet + 8) 8)
  spaceFlags := .ofBitVec (mappedBytes a.mapping a.space 8)
  needsReference := .ofBitVec (mappedBytes a.mapping a.needs 8)

/-- A live virtual mapping of any private stack contents. Each byte of a
slot comes from the current physical memory. Input regions keep their
original bytes. No gate register or result value is supplied by Linux. -/
structure LiveView (a : Args) (s : RAMMachine) where
  mapping : LinuxMapping
  stackBytes : ∀ k ∈ stackOffsets, ∀ i, i < 8 →
    mapping.byteAt (stack a + k + BitVec.ofNat 64 i) =
      (s.mem[(dest a k + BitVec.ofNat 64 i).toNat]?).getD 0
  inputs : ∀ p ∈ fields a, mappedBytes mapping p 8 = mappedBytes a.mapping p 8
  access : ∀ t, Preserved ⟨s, mapping, stack a⟩ t → ∀ p ∈ reads a,
    ReadGrant ⟨s, mapping, stack a⟩ t p
  executable : ∀ i : Nat, 20 ≤ i → i < 136 → mapping.executable (atOffset i)
  image : ∀ t, Preserved ⟨s, mapping, stack a⟩ t → ∀ site ∈ sites, 20 ≤ site.offset → site.offset < 124 →
    let off := site.offset
    InitialFetchGranules mapping t (atOffset off) (halfword off) (halfword (off + 2))
  write : ∀ t, Preserved ⟨s, mapping, stack a⟩ t → OrdinaryWordWrite t a.out (a.physical a.out)
  restore : ∀ t, ExitFrame ⟨s, mapping, stack a⟩ (a.physical a.out) t →
    ReadGrant ⟨s, mapping, stack a⟩ t (stack a + 48)
  epilogue : ∀ t, ExitFrame ⟨s, mapping, stack a⟩ (a.physical a.out) t →
    ∀ off ∈ [124, 128, 130, 132, 134],
    InitialFetchGranules mapping t (atOffset off) (halfword off) (halfword (off + 2))

structure ExecutionEntry (load : Load .linuxRV) (a : Args) : Prop extends RingGrants load a where
  ram : Nonempty (RingMapping a)
  slotsApart : ∀ k ∈ stackOffsets, ∀ l ∈ stackOffsets, k ≠ l →
    ∀ i j, i < 8 → j < 8 →
      (dest a k + BitVec.ofNat 64 i).toNat ≠ (dest a l + BitVec.ofNat 64 j).toNat
  alignedReads : ∀ p ∈ reads a, p.toNat % 8 = 0
  alignedOut : a.out.toNat % 8 = 0
  returnAligned : Sail.BitVec.access a.ra 0 = 0#1
  platform : ∀ s, RingFrame a s → StackOnly a s → Nonempty (LiveView a s)

def afterRing (a : Args) := patchWord (saved a) (dest a 40) (ringWord a)

def ABI (a : Args) (t : RAMMachine) : Prop :=
  ∀ r ∉ Register.x1 :: Register.x2 :: scratch, t.regs.get? r = a.initial.regs.get? r

def ExecutionExpected : Prop :=
  ∀ load a, ExecutionEntry load a →
    ∃ c u ctx r t, (prefixSteps 8).run a.initial = .ok true c ∧
      (retireFetched RVCall.dispatch).run c = .ok true u ∧
      LoadedEntry load ⟨ctx, u⟩ ∧ ctx.p = ringArgs a u ∧
      (retireSteps 7).run u = .ok true r ∧ (suffixSteps 34).run r = .ok true t ∧
      t.regs.get? .PC = some a.ra ∧ t.regs.get? .x1 = some a.ra ∧
      t.regs.get? .x2 = some a.sp ∧ t.regs.get? .x10 = some 0 ∧ ABI a t ∧
      t.mem = (patchWord (afterRing a) (a.physical a.out) (decisionWord (entryInput a)).toBitVec).mem

end Quic.MayElicit.RVImage
