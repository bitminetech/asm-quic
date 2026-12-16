import Expected.QuicRefAckedRISCV64MarkEnv
import Proofs.QuicRefAckedRISCV64Mark
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l}

theorem mark_aligned (e : Loaded l a) (d : Children l) :
    (d.load .reset).actualEntry.toNat % 4 = 0 := by
  rw [destination (bound_calls e d)]
  have al := e.codeAligned
  change ((buffers a).entry + 5424#64).toNat % 4 = 0
  rw [buffer_entry e,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem MarkStart.ptr (h : MarkStart a s) :
    reg s .x10 = flagsPtr (buffers a) (answer a) := by
  have has : s.regs.get? .x10 = some (flagsPtr (buffers a) (answer a)) := h.flags
  simp [reg,has]

theorem MarkStart.scope (h : MarkStart a s) (f : FlagSlot (buffers a) (answer a)) :
    canRead (buffers a) (reg s .x10) 8 ∧ canWrite (buffers a) (reg s .x10) 8 := by
  rw [h.ptr]
  exact ⟨⟨by decide,f.aligned,.inl f.area⟩,⟨by decide,f.aligned,.inl f.area⟩⟩

theorem CallFrame.extend (h : CallFrame a s) (f : ResidentFrame a.footprint s t) :
    CallFrame a t := by
  refine ⟨?_,(fun _ seen => (h.2 _ seen).trans (f.2 _ seen)),h.retains.trans f.retains⟩
  intro r no
  refine (h.1 _ no).trans (f.1 r ?_)
  intro scratch
  apply no
  unfold ScratchRegister at scratch
  rcases scratch with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold volatileReg <;> decide

theorem MarkStart.word (h : MarkStart a s) (e : Loaded l a)
    (f : FlagSlot (buffers a) (answer a)) {u : RAMMachine} (frame : ResidentFrame a.footprint s u) :
    Quic.RISCV64.WordRAM.OrdinaryWordWrite u (reg s .x10) (a.physical (reg s .x10)) := by
  have cf := CallFrame.extend h.fixed frame
  have g := e.stores _ cf _ _ (h.scope f).2
  obtain ⟨status,mode,st,priv,tr⟩ := e.translation u cf
  exact ⟨g.trans,g.permit,g.data,g.unmasked,⟨status,st,priv⟩,(e.live _ cf).1,mode,tr⟩

theorem MarkStart.snapshot (h : MarkStart a s) (e : Loaded l a)
    (f : FlagSlot (buffers a) (answer a)) {u : RAMMachine}
    (keep : ∀ i < 8, u.mem[(a.physical (reg s .x10) + BitVec.ofNat 64 i).toNat]? =
      s.mem[(a.physical (reg s .x10) + BitVec.ofNat 64 i).toNat]?) :
    mappedBytes (mapping a u) (reg s .x10) 8 = mappedBytes (mapping a s) (reg s .x10) 8 := by
  have same (i : Nat) (hi : i < 8) :
      bytes a u ((reg s .x10).toNat + i) = bytes a s ((reg s .x10).toNat + i) := by
    have fit : (reg s .x10).toNat + 8 ≤ 2^64 := by rw [h.ptr];exact f.valid e.geometry
    unfold bytes mappedBytesView mappedRead
    rw [if_pos (by omega),if_pos (by omega),BitVec.ofNat_add,BitVec.ofNat_toNat,
      BitVec.setWidth_eq,e.writeLinear _ _ (h.scope f).2 i hi,keep i hi]
  have fit : (reg s .x10).toNat + 8 ≤ 2^64 := by rw [h.ptr];exact f.valid e.geometry
  apply BitVec.eq_of_toNat_eq
  rw [mapped_readLE _ _ _ _ fit,mapped_readLE _ _ _ _ fit]
  exact StreamDrop.readLE_agree same

end Quic.RefAcked.RISCV64
