import Proofs.QuicStreamAckedRISCV64First
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def Fixed (a : Invocation) (s : RAMMachine) : Prop := CallFrame a s

theorem input_read {m t : Bytes} (g : Geometry .linuxRV p)
    (h : MemoryFrame (p.stackWrite .linuxRV).Contains m t)
    (off : Nat) (fit : off + 8 ≤ 32) :
    wordAt t (p.request + BitVec.ofNat 64 off) =
      RangesAdd.readWord m (p.request.toNat + off) := by
  have nat := offset_nat g.inputValid fit (by decide : 0 < 8)
  change (p.request + BitVec.ofNat 64 off).toNat = p.request.toNat + off at nat
  have valid : p.request.toNat + 32 ≤ 2^64 := g.inputValid
  have repr (v : Address) : BitVec.ofNat 64 v.toNat = v := by simp
  rw [wordAt, nat, ← repr (RangesAdd.readWord m (p.request.toNat + off)), StreamAdvance.wordNat]
  apply congrArg (BitVec.ofNat 64)
  apply StreamDrop.readLE_agree
  intro i hi
  have same : (p.request + BitVec.ofNat 64 off + BitVec.ofNat 64 i).toNat =
      p.request.toNat + off + i := by
    rw [BitVec.toNat_add, nat, BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  rw [← same]
  exact h _ (g.inputApart _ (offset_in g.inputValid
    (inside_offset g.inputValid fit (by decide : 0 < 8)) hi))

structure Boot (a : Invocation) (s : RAMMachine) : Prop where
  pc : s.regs.get? .PC = some (address (buffers a).entry 22)
  sp : HasWord s 2 (frame (buffers a))
  state : HasWord s 10 (buffers a).state
  arg : HasWord s 11 (buffers a).request
  fixed : Fixed a s
  scratch : Scratch s
  spills : Spills (buffers a) a.initial (bytes a s)
  writes : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)

theorem boot (e : Loaded l a) (present : Scratch a.initial) :
    ∃ s, Steps (buffers a).entry (firstTrace (buffers a)) a.initial s ∧ Boot a s := by
  obtain ⟨spills,writes⟩ := saved e.geometry a.initial (bytes a a.initial)
  obtain ⟨s,path,pc,bank,mem⟩ := first_run e present
  rw [← mem] at spills writes
  rw [← buffer_entry e] at path
  exact ⟨s,path,by rw [buffer_entry e]; exact pc.pc,bank.sp,bank.r10,bank.r11,pc.frame,bank.scratch,spills,writes⟩

structure Saved (p : Buffers) (s : RAMMachine) (v : Address) (m : Bytes) : Prop extends Spills p s m where
  offset : wordAt m (slot p 104) = v

theorem save_offset (g : Geometry .linuxRV p) {m : Bytes} (h : Spills p s m) (v : Address) :
    Saved p s v (written m (slot p 104) v) := by
  constructor
  · constructor
    · exact (slotKeep g m 104 0 (by decide) (by decide) (by decide) v).trans h.saved1
    · exact (slotKeep g m 104 8 (by decide) (by decide) (by decide) v).trans h.saved8
    · exact (slotKeep g m 104 16 (by decide) (by decide) (by decide) v).trans h.saved9
    · exact (slotKeep g m 104 24 (by decide) (by decide) (by decide) v).trans h.saved18
    · exact (slotKeep g m 104 32 (by decide) (by decide) (by decide) v).trans h.saved19
    · exact (slotKeep g m 104 40 (by decide) (by decide) (by decide) v).trans h.saved20
    · exact (slotKeep g m 104 48 (by decide) (by decide) (by decide) v).trans h.saved21
    · exact (slotKeep g m 104 56 (by decide) (by decide) (by decide) v).trans h.saved22
    · exact (slotKeep g m 104 64 (by decide) (by decide) (by decide) v).trans h.saved23
    · exact (slotKeep g m 104 72 (by decide) (by decide) (by decide) v).trans h.saved24
  · exact wordWritten _ _ _

end Quic.StreamAcked.RISCV64
