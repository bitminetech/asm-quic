import Proofs.QuicRecordSentRISCV64RecordGrant

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.RISCV64.WordRAM

theorem locatorWrite (e : Loaded load a) : canWrite a.b (a.b.locator .linuxRV) 8 :=
  ⟨.inr (.inr rfl),e.geometry.locator.2.2,.inr e.geometry.locator.1⟩

theorem separateSlot (e : Loaded load a) (i : Nat) (hi : i < 8) :
    ¬ lookupFootprint a (a.physical (a.b.locator .linuxRV) + BitVec.ofNat 64 i).toNat := by
  have w := locatorWrite e
  rw [← e.writeLinear _ _ w i hi]
  rintro (bad|⟨v,same,hit⟩)
  · exact e.writesApart _ _ w i hi bad
  have eq := e.writeInjective _ _ _ w i hi (BitVec.eq_of_toNat_eq same)
  have stack := offset_in e.geometry.stack e.geometry.resultSlot hi
  rw [eq] at stack
  exact e.geometry.stateApart (by simp : a.b.stack .linuxRV ∈ _) _ hit stack

theorem leafRead (e : Loaded load a) (f : CallFrame a s) {v : Address}
    (ok : canRead a.b v 8) :
    OrdinaryRead (mapping a s) s v 8 (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s := by
  obtain ⟨tr,rd,eff,_⟩ := e.reads s f.platform _ _ ok
  exact ⟨⟨_,tr,rd⟩,eff⟩

theorem headerRead (e : Loaded load a) (off : Address)
    (h : off = 2208 ∨ off = 2200 ∨ off = 2192 ∨ off = 2216) :
    leafScope a (a.b.conn a.x + off) 8 (.Load .Data) ∧
    canRead a.b (a.b.conn a.x + off) 8 := by
  have g := e.geometry
  have fit : (Region.mk (a.b.conn a.x + 2192) 32).Valid := by
    have field := e.input.connField g (d := 2192) (by decide) (by decide)
    have endPos := field.pos
    have := e.input.valid.separate
    have := e.input.valid.fits
    have bound : a.b.state.toNat + a.b.extent ≤ 2^64 := g.state
    rw [e.input.extent] at bound
    change (a.b.conn a.x + BitVec.ofNat 64 2192).toNat + 32 ≤ 2^64
    omega
  rcases h with rfl|rfl|rfl|rfl
  · have z := e.input.connField g (d := 2208) (by decide) (by decide)
    have hit := inside_offset fit (d := 16) (w := 8) (by change _ ≤ 32; decide) (by decide)
    change inside _ (a.b.conn a.x + 2192 + BitVec.ofNat 64 16) 8 at hit
    rw [BitVec.add_assoc] at hit
    exact ⟨.inl ⟨rfl,.inl hit⟩, .inr (.inr rfl), z.aligned, .inr (.inl z.hit)⟩
  · have z := e.input.connField g (d := 2200) (by decide) (by decide)
    have hit := inside_offset fit (d := 8) (w := 8) (by change _ ≤ 32; decide) (by decide)
    change inside _ (a.b.conn a.x + 2192 + BitVec.ofNat 64 8) 8 at hit
    rw [BitVec.add_assoc] at hit
    exact ⟨.inl ⟨rfl,.inl hit⟩, .inr (.inr rfl), z.aligned, .inr (.inl z.hit)⟩
  · have z := e.input.connField g (d := 2192) (by decide) (by decide)
    have hit := inside_offset fit (d := 0) (w := 8) (by change _ ≤ 32; decide) (by decide)
    change inside _ (a.b.conn a.x + 2192 + BitVec.ofNat 64 0) 8 at hit
    rw [BitVec.add_assoc] at hit
    exact ⟨.inl ⟨rfl,.inl hit⟩, .inr (.inr rfl), z.aligned, .inr (.inl z.hit)⟩
  · have z := e.input.connField g (d := 2216) (by decide) (by decide)
    have hit := inside_offset fit (d := 24) (w := 8) (by change _ ≤ 32; decide) (by decide)
    change inside _ (a.b.conn a.x + 2192 + BitVec.ofNat 64 24) 8 at hit
    rw [BitVec.add_assoc] at hit
    exact ⟨.inl ⟨rfl,.inl hit⟩, .inr (.inr rfl), z.aligned, .inr (.inl z.hit)⟩


theorem fetchScope {base : Address} {n i : Nat} (fit : (Region.mk base n).Valid)
    (width : i+4 ≤ n) (hit : ∀ v w, inside ⟨base,n⟩ v w →
      leafScope a v w (.InstructionFetch ())) :
    leafScope a (base + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    leafScope a (base + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    leafScope a ((base + BitVec.ofNat 64 i) + 2) 2 (.InstructionFetch ()) := by
  have hi : i+2 ≤ n := by omega
  rw [BitVec.add_assoc]
  exact ⟨hit _ _ (inside_offset fit width (by decide)),hit _ _ (inside_offset fit hi (by decide)),
    hit _ _ (by
      have m := inside_offset fit (d := i+2) (w := 2) (by dsimp; omega) (by decide)
      rw [BitVec.ofNat_add] at m
      exact m)⟩

end Quic.RecordSent.RISCV64
