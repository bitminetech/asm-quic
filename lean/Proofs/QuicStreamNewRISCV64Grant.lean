import Proofs.QuicStreamNewRISCV64Entry
import Proofs.QuicAllocSlotRISCV64Read

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem alloc_continuation (e : Loaded load a) :
    Quic.AllocSlot.Registered.returnPC a.calls.alloc = resume .linuxRV (buffers a) (allocOff .linuxRV) := by
  have entry : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [Quic.AllocSlot.Registered.returnPC,e.link.allocPC e.incoming.1,← entry,BitVec.add_assoc,
    ← BitVec.ofNat_add]
  rfl

theorem alloc_permit (e : Loaded load a) :
    Quic.AllocSlot.Registered.Leases
      (key .linuxRV (buffers a) a.input.layout (selected a.input.layout (original a)))
      Quic.AllocSlot.RISCV64.imageBytes.length 0 := by
  have h := e.geometry.allocLease (Resources.room (p := buffers a) a.input)
    (stackMod e) (selected a.input.layout (original a))
  exact h


open Quic.AllocSlot.RISCV64 (siteRead siteWrite table_aligned table_aligned4)

def allocationKey (a : Invocation) :=
  key .linuxRV (buffers a) a.input.layout (selected a.input.layout (original a))

theorem table_allowed (e : Loaded load a) {i j n : Nat} (hi : i < (allocationKey a).count)
    (hj : j+n ≤ 352) (hn : 0 < n) :
    inside (buffers a).stateRegion
      ((allocationKey a).table + BitVec.ofNat 64 (i * (allocationKey a).stride + j)) n := by
  have room := Resources.room (p := buffers a) a.input
  have g := e.geometry
  have lease := alloc_permit e
  have ok := lease.valid (allocationKey a).tableRegion List.mem_cons_self
  apply Quic.StreamFree.Registered.subinside (g.tableInside room)
  apply Quic.HeapAlloc.Registered.inside_offset ok _ hn
  change i * 352 + j + n ≤ (allocationKey a).count * 352
  omega

theorem allocation_read (e : Loaded load a) {v : Address} {w : Nat}
    (ok : siteRead (allocationKey a) v w) : canRead (buffers a) v w := by
  have room := Resources.room (p := buffers a) a.input
  rcases ok with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨i,hi,h,hk,rfl,rfl⟩
  · exact ⟨.inr rfl,e.geometry.stateAligned (d := 936) room.metadata (by decide),
      .inl (e.geometry.state (off := 936) room.metadata (by decide))⟩
  · change canRead _ (inCell .linuxRV (buffers a)) 8
    rw [← input_address]
    exact ⟨.inr rfl,(inputCell_fit e).aligned,.inr (.inr (inputCell_fit e).read)⟩
  · exact ⟨.inl rfl,table_aligned4 (alloc_permit e) i h (by omega),
      .inl (table_allowed e hi (j := h) (by omega) (by decide))⟩

theorem allocation_write (e : Loaded load a) {v : Address} {w : Nat}
    (ok : siteWrite (allocationKey a) v w) : canWrite (buffers a) v w := by
  rcases ok with ⟨rfl,rfl⟩ | ⟨i,hi,j,hj,ob⟩
  · change canWrite _ (outCell .linuxRV (buffers a)) 8
    rw [← output_address]
    exact ⟨.inr rfl,(outputCell_fit e).aligned,.inr (outputCell_fit e).write⟩
  · change j < 352 / 8 at hj
    split at ob
    · obtain ⟨h,hk,rfl,rfl⟩ := ob
      exact ⟨.inl rfl,table_aligned4 (alloc_permit e) i h (by omega),
        .inl (table_allowed e hi (j := h) (by omega) (by decide))⟩
    · obtain ⟨rfl,rfl⟩ := ob
      exact ⟨.inr rfl,table_aligned (alloc_permit e) i (8*j) (by omega),
        .inl (table_allowed e hi (j := 8*j) (by omega) (by decide))⟩

theorem alloc_entry (e : Loaded load a) (k : AllocCall a s) :
    Quic.AllocSlot.RISCV64.LoadedEntry a.calls.alloc ⟨s,a.physical,a.footprint⟩ := by
  have room := Resources.room (p := buffers a) a.input
  have matchKey := k.key_eq e
  have link := (lookup_code e k.frame).alloc_link room (output_address a) (selected a.input.layout (original a))
  have leases := alloc_permit e
  have f := k.frame.1
  rw [← matchKey] at link leases
  refine ⟨k.pc,?_,?_,?_,?_,?_,link,leases,e.codeAligned.2,?_,?_,?_,?_,?_,?_,
    fun t ht => e.live t (f.trans ht),fun t ht => e.translation t (f.trans ht),
    fun t ht => e.calleeFetch t (f.trans ht),?_,?_⟩
  · rw [matchKey]; exact k.a0
  · rw [matchKey]; exact k.a1
  · rw [matchKey]; exact k.a2
  · rw [matchKey]; exact k.a3
  · rw [matchKey]; exact k.sp
  · rw [matchKey]; exact alloc_stack e
  · rw [alloc_continuation e]; exact k.link
  · rw [alloc_continuation e,resume,e.entry]
    exact address_aligned e 60 (by decide)
  · rw [matchKey]
    exact fun v q n ok => e.writeInjective v q n (allocation_write e ok)
  · rw [matchKey]
    exact fun v n ok => e.writeLinear v n (allocation_write e ok)
  · rw [matchKey]
    exact fun v n ok => e.writesApart v n (allocation_write e ok)
  · rw [matchKey]
    intro t ht v n ok
    obtain ⟨tr,read,addr,page⟩ := e.loads t (f.trans ht) v n (allocation_read e ok)
    exact ⟨⟨a.physical v,tr,read⟩,addr,page⟩
  · rw [matchKey]
    intro t ht v n ok
    have g := e.stores t (f.trans ht) v n (allocation_write e ok)
    exact ⟨g.trans,g.permit,g.data,g.unmasked,g.page⟩

end Quic.StreamNew.RISCV64
