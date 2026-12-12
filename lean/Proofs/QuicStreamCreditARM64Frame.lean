import Proofs.QuicStreamCreditARM64Stages

namespace Quic.StreamCredit.ARM64

open Arm64 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def Side.region (side : Side) (b : Buffers) : Region :=
  match side with
  | .stream => b.streamRegion
  | .connection => b.connectionRegion

theorem Side.regionValid (side : Side) {profile} {p : Public} (g : Geometry profile p) :
    (side.region p.buffers).Valid := by cases side <;> first | exact g.streamValid | exact g.connectionValid

theorem Side.codeSeparate (side : Side) {profile} {p : Public} (g : Geometry profile p) :
    (side.region p.buffers).Disjoint (codeRegion profile p) := by
  have stream := (List.pairwise_cons.mp g.separate).1 _
    (by simp only [List.mem_cons]; exact Or.inr (Or.inr (Or.inl rfl)))
  have connection := (List.pairwise_cons.mp (List.pairwise_cons.mp g.separate).2).1 _
    (by simp only [List.mem_cons]; exact Or.inr (Or.inl rfl))
  cases side <;> first | exact stream | exact connection

theorem connectionSeparateStream {profile} {p : Public} (g : Geometry profile p) :
    p.buffers.connectionRegion.Disjoint p.buffers.streamRegion := by
  have sc := (List.pairwise_cons.mp g.separate).1 p.buffers.connectionRegion (by simp)
  intro a hc hs
  exact sc a hs hc

theorem configSeparateStream {profile} {p : Public} (g : Geometry profile p) :
    p.buffers.configRegion.Disjoint p.buffers.streamRegion := by
  have sc := (List.pairwise_cons.mp g.separate).1 p.buffers.configRegion (by simp)
  intro a hc hs
  exact sc a hs hc

theorem streamSeparateConnection {profile} {p : Public} (g : Geometry profile p) :
    p.buffers.streamRegion.Disjoint p.buffers.connectionRegion :=
  (List.pairwise_cons.mp g.separate).1 _ (by simp)

theorem address_add (base : Address) (i j : Nat) :
    address (address base i) j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

macro "credit_offsets" : tactic => `(tactic|
  simp [Side.region, Side.slot, Side.maxOffset, Side.flagsOffset, Side.doneOffset,
    Buffers.streamRegion, Buffers.connectionRegion, Buffers.configRegion,
    streamMaxOffset, streamFlagsOffset, streamDoneOffset, streamSize,
    connectionMaxOffset, connectionFlagsOffset, connectionDoneOffset, connectionSize, configSize])

theorem wordApart {r q : Region} {i j : Nat} (hr : r.Valid) (hq : q.Valid)
    (apart : r.Disjoint q) (hi : i + 8 ≤ r.size) (hj : j + 8 ≤ q.size) :
    ApartWords (address r.base i) (address q.base j) := by
  intro a ha b hb
  rw [address_add, address_add]
  exact offsets_apart r q hr hq apart (i := i+a) (j := j+b) (by omega) (by omega)

theorem sameRegionApart {r : Region} {i j : Nat} (hr : r.Valid)
    (hi : i + 8 ≤ r.size) (hj : j + 8 ≤ r.size)
    (apart : i + 8 ≤ j ∨ j + 8 ≤ i) :
    ApartWords (address r.base i) (address r.base j) := by
  intro a ha b hb eq
  have h : address r.base (i+a) = address r.base (j+b) := by
    simpa only [address, BitVec.ofNat_add, BitVec.add_assoc] using eq
  have natEq := congrArg BitVec.toNat h
  rw [offset_toNat r hr (show i+a < r.size by omega), offset_toNat r hr (show j+b < r.size by omega)] at natEq
  omega

private theorem codeWordApart (side : Side) {os : OS} {p : Public} (g : Geometry os.profile p)
    (off : Nat) (fit : off + 8 ≤ (side.region p.buffers).size) :
    CodeApart p.entry (address (side.slot p.buffers) off) 8 := by
  intro a ha b hb
  have imageSize : image.length = imageExtent os.profile := by cases os <;> decide
  rw [imageSize] at hb
  have baseEq : (side.region p.buffers).base = side.slot p.buffers := by cases side <;> rfl
  change address (address (side.slot p.buffers) off) a ≠ address p.entry b
  rw [← baseEq, address_add]
  exact offsets_apart _ _ (side.regionValid g) g.codeValid (side.codeSeparate g)
    (i := off+a) (j := b) (by omega) hb

theorem ready_from_entry {os : OS} {l : Load os.profile} {s : Machine} (e : Loaded os l s) :
    Ready l.actualEntry (returnPC l) s := by
  refine ⟨e.image, e.running, ?_⟩
  intro i hi eq
  apply e.returnOutside
  rw [← eq]
  apply offset_mem _ e.geometry.codeValid
  have h : i < 38 := hi
  cases os <;> change 4 * i < 152 <;> omega

theorem stageReady_from_entry (side : Side) {os : OS} {l : Load os.profile}
    {s : Machine} (e : Loaded os l s) : StageReady side l.actualEntry (buffers s) s.mem := by
  refine ⟨e.readable _ ?_, e.readable _ ?_, e.readable _ ?_, e.readable _ ?_,
    e.writable _ ?_, e.writable _ ?_, ?_, ?_, ?_⟩
  · cases side <;> simp [Side.windowOffset, readAddresses]
  · cases side <;> simp [Side.slot, Side.doneOffset, readAddresses]
  · cases side <;> simp [Side.maxAddress, Side.slot, Side.maxOffset, readAddresses]
  · cases side <;> simp [Side.flagsAddress, Side.slot, Side.flagsOffset, readAddresses]
  · cases side <;> simp [Side.maxAddress, Side.slot, Side.maxOffset, writeAddresses]
  · cases side <;> simp [Side.flagsAddress, Side.slot, Side.flagsOffset, writeAddresses]
  · exact codeWordApart side (os := os) e.geometry side.maxOffset (by cases side <;> credit_offsets)
  · exact codeWordApart side (os := os) e.geometry side.flagsOffset (by cases side <;> credit_offsets)
  · cases side
    · exact sameRegionApart (r := (buffers s).streamRegion) e.geometry.streamValid (by credit_offsets) (by credit_offsets) (by credit_offsets)
    · exact sameRegionApart (r := (buffers s).connectionRegion) e.geometry.connectionValid (by credit_offsets) (by credit_offsets) (by credit_offsets)

theorem stageMemory_keeps_word (side : Side) (mem : Memory) (b : Buffers) (w : Word) (c : Credit)
    (a : Address) (max : ApartWords a (side.maxAddress b)) (flags : ApartWords a (side.flagsAddress b)) :
    (side.stageMemory mem b w c).read64 a = mem.read64 a := by
  unfold Side.stageMemory
  split
  · unfold Side.commitMemory
    rw [read64_write64_other _ _ _ _ flags, read64_write64_other _ _ _ _ max]
  · rfl

theorem stageMemory_readable (side : Side) (mem : Memory) (b : Buffers) (w : Word) (c : Credit)
    (a : Address) (n : Nat) (readable : mem.canRead a n = true) :
    (side.stageMemory mem b w c).canRead a n = true := by
  unfold Side.stageMemory
  split
  · exact readable_write64 _ _ _ _ _ (readable_write64 _ _ _ _ _ readable)
  · exact readable

@[simp] theorem stageMemory_writable (side : Side) (mem : Memory) (b : Buffers) (w : Word) (c : Credit)
    (a : Address) (n : Nat) :
    (side.stageMemory mem b w c).canWrite a n = mem.canWrite a n := by
  unfold Side.stageMemory
  split
  · simp [Side.commitMemory]
  · rfl

@[simp] theorem stageMemory_perm (side : Side) (mem : Memory) (b : Buffers) (w : Word) (c : Credit)
    (a : Address) :
    (side.stageMemory mem b w c).perm a = mem.perm a := by
  unfold Side.stageMemory
  split
  · simp [Side.commitMemory]
  · rfl

theorem stageMemory_byte (side : Side) (mem : Memory) (b : Buffers) (w : Word) (c : Credit)
    (a : Address) (max : ∀ i < 8, a ≠ address (side.maxAddress b) i)
    (flags : ∀ i < 8, a ≠ address (side.flagsAddress b) i) :
    (side.stageMemory mem b w c).read8 a = mem.read8 a := by
  unfold Side.stageMemory
  split
  · unfold Side.commitMemory
    rw [read8_write64_other _ _ _ _ flags, read8_write64_other _ _ _ _ max]
  · rfl

theorem stageMemory_agrees (side : Side) {profile} {p : Public}
    (g : Geometry profile p) (mem : Memory) (w : Word) (c : Credit)
    (input : readCredit side mem p.buffers = c)
    (hw : w.toNat < 2^60) (hc : validCredit c) :
    readCredit side (side.stageMemory mem p.buffers w c) p.buffers =
      replenish w side.flag c := by
  have maxFlags : ApartWords (side.maxAddress p.buffers) (side.flagsAddress p.buffers) := by
    cases side
    · exact sameRegionApart (r := p.buffers.streamRegion) g.streamValid (by credit_offsets) (by credit_offsets) (by credit_offsets)
    · exact sameRegionApart (r := p.buffers.connectionRegion) g.connectionValid (by credit_offsets) (by credit_offsets) (by credit_offsets)
  have noDoneMax : ApartWords (address (side.slot p.buffers) side.doneOffset) (side.maxAddress p.buffers) := by
    cases side
    · exact sameRegionApart (r := p.buffers.streamRegion) g.streamValid (by credit_offsets) (by credit_offsets) (by credit_offsets)
    · exact sameRegionApart (r := p.buffers.connectionRegion) g.connectionValid (by credit_offsets) (by credit_offsets) (by credit_offsets)
  have noDoneFlags : ApartWords (address (side.slot p.buffers) side.doneOffset) (side.flagsAddress p.buffers) := by
    cases side
    · exact sameRegionApart (r := p.buffers.streamRegion) g.streamValid (by credit_offsets) (by credit_offsets) (by credit_offsets)
    · exact sameRegionApart (r := p.buffers.connectionRegion) g.connectionValid (by credit_offsets) (by credit_offsets) (by credit_offsets)
  rw [replenish_eq _ _ _ hw hc]
  by_cases h : Raises w c
  · rw [if_pos (show threshold w c ∧ c.advertised < candidate w c from h)]
    simp only [Side.stageMemory, if_pos h, Side.commitMemory, readCredit]
    rw [read64_write64, read64_write64_other _ _ _ _ maxFlags, read64_write64,
      read64_write64_other _ _ _ _ noDoneFlags, read64_write64_other _ _ _ _ noDoneMax]
    rw [show mem.read64 (address (side.slot p.buffers) side.doneOffset) = c.consumed from
      congrArg Credit.consumed input]
  · rw [if_neg (show ¬ (threshold w c ∧ c.advertised < candidate w c) from h)]
    simpa only [Side.stageMemory, if_neg h] using input

end Quic.StreamCredit.ARM64
