import Proofs.QuicStreamAdvanceRISCV64RemoveCode
import Expected.QuicStreamAdvanceRISCV64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveRISCV64Baseline


noncomputable section
namespace Quic.StreamAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAdvance.Registered

open Quic.RISCV64.WordRAM

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {a : Invocation} {l d : Load .linuxRV} {s : RAMMachine}

abbrev streamKey (a : Invocation) := streamOf a

theorem tableFit (a : Invocation) : streamKey a + streamBytes ≤ (buffers a).extent :=
  slot_fit a.input.queue.slot

theorem request_fit (e : Loaded l a) :
    inside ((buffers a).stackRead .linuxRV) (slot (buffers a) 16) 16 :=
  inside_offset e.geometry.stackValid (d := 16) (by change 16 + 16 ≤ 48; decide) (by decide)

theorem request_aligned (e : Loaded l a) : (slot (buffers a) 16).toNat % 8 = 0 := by
  have g := e.geometry
  have h := e.stackAligned
  rw [(stackFit g (d := 16) (by decide)).2.1,frameNat g]
  have hsp : (buffers a).sp.toNat % 16 = 0 := h
  have low : 48 ≤ (buffers a).sp.toNat := g.stackNonWrapping
  omega

theorem remove_separate (e : Loaded l a) :
    (listBlock (buffers a) (streamKey a)).Disjoint ⟨slot (buffers a) 16,16⟩ := by
  intro v state stack
  have sub := request_fit e
  exact e.geometry.stateApart ((buffers a).stackRead .linuxRV) (by simp) v
    (list_contains e.geometry (tableFit a) state)
    ⟨Nat.le_trans sub.1 stack.1, Nat.lt_of_lt_of_le stack.2 sub.2⟩

theorem list_scope (e : Loaded l a) {i : Nat} (bound : i < 104) :
    (buffers a).stateRegion.Contains (listAddress a + BitVec.ofNat 64 i) :=
  offset_in e.geometry.stateValid (list_inside e.geometry (tableFit a)) bound

theorem state_physical (e : Loaded l a) {v : Address} (grant : canWrite (buffers a) v 8)
    (hit : inside (buffers a).stateRegion v 8) {i : Nat} (bound : i < 8) :
    ¬ removalFootprint a (a.physical (v + BitVec.ofNat 64 i)).toNat := by
  rintro (held | ⟨u,stack,same⟩)
  · exact e.writesApart v _ grant i bound held
  · have eq := e.writeInjective v u _ grant i bound (BitVec.eq_of_toNat_eq same.symm)
    exact e.geometry.stateApart ((buffers a).stackRead .linuxRV) (by simp) _
      (offset_in e.geometry.stateValid hit bound) (eq ▸ stack)

theorem list_store (e : Loaded l a) : canWrite (buffers a) (listAddress a) 8 ∧
    inside (buffers a).stateRegion (listAddress a) 8 := by
  have sub := list_inside e.geometry (tableFit a)
  have insideList : inside (buffers a).stateRegion (listAddress a) 8 :=
    ⟨sub.1,Nat.le_trans (Nat.add_le_add_left (by decide : 8 ≤ 104) _) sub.2⟩
  exact ⟨⟨Or.inr rfl,list_aligned e.geometry (tableFit a) a.input.queue.slot.aligned,
    Or.inl insideList⟩,insideList⟩

end Quic.StreamAdvance.RISCV64
