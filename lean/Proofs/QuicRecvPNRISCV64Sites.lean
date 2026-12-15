import Proofs.QuicRecvPNRISCV64Effects

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

inductive Image where
  | receiver | insert | remove

def Image.code : Image → Linked.Code
  | .receiver => Linked.recvRV
  | .insert => Linked.insertRV
  | .remove => Linked.removeRV

def Image.base (l : Load .linuxRV) : Image → Address
  | .receiver => l.actualEntry
  | .insert => Linked.insertEntry l
  | .remove => Linked.removeEntry l

def Image.atInstruction : Image → Nat → Option (Nat × instruction)
  | .receiver => wrapperAt
  | .insert => Quic.RangeInsert.RISCV64.expandedAt
  | .remove => Quic.RangeRemove.RISCV64.expandedAt

def Image.region (l : Load .linuxRV) (i : Image) : Region :=
  ⟨i.base l, i.code.bytes.length⟩

theorem helperEntryOffsets {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) :
    Linked.insertEntry l = addr l.actualEntry 224 ∧ Linked.removeEntry l = addr l.actualEntry 320 := by
  rw [l.entryIdentity, loaded.identity.1]
  change (0x54620#64 + l.slide = 0x54540#64 + l.slide + 224#64) ∧
    (0x54680#64 + l.slide = 0x54540#64 + l.slide + 320#64)
  constructor <;> bv_omega

theorem Image.regionMem (l : Load .linuxRV) (i : Image) : i.region l ∈ codeRegions l := by
  cases i <;> simp [Image.region, Image.base, Image.code, codeRegions, Linked.recvCode, Linked.insertCode, Linked.removeCode]

private theorem memSites {l : Load .linuxRV} {im : Image} {off : Nat} (h : off ∈ im.code.starts) :
    addr (im.base l) off ∈ sites l := by
  unfold sites
  cases im <;> simp only [Image.base, Image.code] at h ⊢
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map_of_mem h))))
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map_of_mem h))))
  · exact List.mem_append.mpr (Or.inr (List.mem_map_of_mem h))

theorem addrNat (base : Address) (i : Nat) (bound : base.toNat + i < 2^64) :
    (addr base i).toNat = base.toNat + i := by
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt bound]

theorem addrPlus (base : Address) (x y : Nat) : addr (addr base x) y = addr base (x+y) := by
  simp only [addr, BitVec.ofNat_add, BitVec.add_assoc]

private theorem addrEven (base : Address) (off : Nat)
    (b : base.toNat % 2 = 0) (o : off % 2 = 0) : (addr base off).toNat % 2 = 0 := by
  simp only [addr, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), b, o]

theorem lowBit (a : Address) (aligned : a.toNat % 2 = 0) : Sail.BitVec.access a 0 = 0#1 := by
  change BitVec.ofBool (a.getLsbD 0) = 0#1
  simp [BitVec.getLsbD, Nat.testBit_zero, aligned]

theorem baseEven {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (im : Image) :
    (im.base l).toNat % 2 = 0 := by
  have e : l.actualEntry.toNat % 2 = 0 := by have h := loaded.entryAligned; omega
  cases im with
  | receiver => exact e
  | insert => rw [Image.base, (helperEntryOffsets loaded).1]; exact addrEven l.actualEntry 224 e (by decide)
  | remove => rw [Image.base, (helperEntryOffsets loaded).2]; exact addrEven l.actualEntry 320 e (by decide)

private theorem siteBounds {im : Image} {off : Nat} (member : off ∈ im.code.starts) :
    off % 2 = 0 ∧ off < im.code.bytes.length := by
  cases im with
  | receiver =>
    simp only [Image.code, Linked.recvRV, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | insert =>
    simp only [Image.code, Linked.insertRV, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | remove =>
    simp only [Image.code, Linked.removeRV, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem siteAligned {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (im : Image) (off : Nat)
    (member : off ∈ im.code.starts) : Sail.BitVec.access (addr (im.base l) off) 0 = 0#1 :=
  lowBit _ (addrEven _ _ (baseEven loaded im) (siteBounds member).1)

private theorem siteInRegion {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (im : Image) (off : Nat)
    (member : off ∈ im.code.starts) : (im.region l).Contains (addr (im.base l) off) := by
  have valid := loaded.geom.valid (im.region l) (List.mem_append.mpr (Or.inr (im.regionMem l)))
  have bound := (siteBounds member).2
  change (im.base l).toNat + im.code.bytes.length ≤ 2^64 at valid
  change (im.base l).toNat ≤ (addr (im.base l) off).toNat ∧
    (addr (im.base l) off).toNat < (im.base l).toNat + im.code.bytes.length
  rw [addrNat _ _ (by omega)]
  omega

private theorem siteNotReturn {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (im : Image) (off : Nat)
    (member : off ∈ im.code.starts) : addr (im.base l) off ≠ retPC l := by
  have geometry := loaded.geom.separate
  have sep : (callerRegion l).Disjoint (im.region l) := by
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_cons.mp geometry).2).2).2).2).1 _ (im.regionMem l)
  intro eq
  have there := eq ▸ siteInRegion loaded im off member
  have here := loaded.geom.continuation
  exact sep (retPC l) here there

theorem decodeSite {l : Load .linuxRV} {g : Guest} {s : RAMMachine}
    (loaded : Loaded l g) (frame : CallFrame g s) (im : Image) (off : Nat)
    (mem : off ∈ im.code.starts) (pc : s.regs.get? .PC = some (addr (im.base l) off))
    {width : Nat} {i : instruction} (instruction : im.atInstruction off = some (width,i)) :
    Decoded l s (addr (im.base l) off) width i := by
  refine ⟨pc, memSites mem, siteNotReturn loaded im off mem, ?_⟩
  have al := siteAligned loaded im off mem
  have c := compressedFrame loaded frame
  have p := landingFrame loaded frame
  cases im with
  | receiver => rw [← instruction]; exact fetchedWrapper loaded frame off mem pc al c p
  | insert => rw [← instruction]; exact fetchedInsert loaded frame off mem pc al c p
  | remove => rw [← instruction]; exact fetchedRemove loaded frame off mem pc al c p

end Quic.RecvPN.RISCV64
