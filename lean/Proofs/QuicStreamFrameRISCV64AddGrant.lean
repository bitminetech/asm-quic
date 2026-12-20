import Expected.QuicStreamFrameRISCV64AddCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64AddLive

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q}

theorem AtAdd.countWord (h : AtAdd a fit s) (e : Loaded l a) :
    AddRef.RISCV64.used (addArgs a s) = a.b.q.gate.referenceCount.toBitVec :=
  h.usedWord e

theorem AtAdd.location (h : AtAdd a fit s) (e : Loaded l a) :
    AddRef.RISCV64.targetSlot (addArgs a s) = recordSlot a.b := by
  rw [AddRef.RISCV64.targetSlot,h.countWord e]
  exact recordLocation _

theorem AtAdd.value (h : AtAdd a fit s) (e : Loaded l a) :
    AddRef.RISCV64.frameRef (addArgs a s) = refValue a.b.q fit := by
  have g := e.geometry
  have lo : AddRef.RISCV64.lo (addArgs a s) = (refValue a.b.q fit).header := by
    change mappedBytes (mapping a s) (localPtr .linuxRV a.b 64) 8 = _
    exact (mappedWord (g.localValid (by decide) (by decide)) rfl).trans h.pair.header
  have hi : AddRef.RISCV64.hi (addArgs a s) = (refValue a.b.q fit).offsetLength := by
    change mappedBytes (mapping a s) (localPtr .linuxRV a.b 64+8) 8 = _
    rw [show localPtr .linuxRV a.b 64+8 = localPtr .linuxRV a.b 72 from localPlus _ _ 64 8]
    exact (mappedWord (g.localValid (by decide) (by decide)) rfl).trans h.pair.packed
  rw [AddRef.RISCV64.frameRef,lo,hi]
  exact recoverWords _

theorem addCounter (g : Geometry .linuxRV a.b) :
    canWrite a.b (a.b.packet+48) 8 := by
  have loc : (a.b.packet+48).toNat = a.b.packet.toNat+48 :=
    offset_nat g.record (d := 48) (w := 8) (by change 48+8 ≤ 160;decide) (by decide)
  exact ⟨by decide,by rw [loc,Nat.add_mod,g.aligned a.b.packet (by simp)],.inl g.usedRange⟩

theorem addApart (e : Loaded l a) {v : Address} (ok : canWrite a.b v 8) :
    ∀ i < 8, ¬ a.footprint (a.physical v + BitVec.ofNat 64 i).toNat := by
  intro i hi
  rw [← e.writeLinear v 8 ok i hi]
  exact e.writesApart v 8 ok i hi

theorem AtAdd.granted (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a) :
    ∃ grant : AddRef.RISCV64.Entry (addArgs a s), grant.backing = a.physical a.b.packet := by
  have g := e.geometry
  have gate := h.stage.ready.wire.reach.1
  have f := h.frame.platform
  have live := e.live s f
  obtain ⟨status,_,st,mp,_⟩ := e.translation s f.regs
  have mode (u : RAMMachine) (same : ControlsAgree s u) :
      ∃ mode, (translationMode .User).run u = .ok mode u := by
    obtain ⟨_,mode,_,_,run⟩ := e.translation u
      (fun r nr => (f.regs r nr).trans (same r (fun q => nr (.inl (.inl q)))))
    exact ⟨mode,run⟩
  have low : canWrite a.b (recordSlot a.b) 8 :=
    ⟨by decide,(g.slotAlign gate).1,.inl (g.slotLow gate)⟩
  have high : canWrite a.b (recordSlot a.b+8) 8 :=
    ⟨by decide,(g.slotAlign gate).2,.inl (g.slotHigh gate)⟩
  have ct := addCounter g
  have localLease (d : Nat) (bound : d+8 ≤ 128) (align : d%8 = 0) :
      AddRef.RISCV64.LoadLease (mapping a s) s a.footprint
        (localPtr .linuxRV a.b d) (a.physical (localPtr .linuxRV a.b d)) := by
    have al := g.localAlign (off := d) (by omega) align
    exact z.read s f _ ⟨by decide,al,.inr (.inr (.inr (.inr (g.localInside bound (by decide)))))⟩
      ⟨by decide,al,localWrite g bound (by decide)⟩
  refine ⟨⟨a.footprint,h.pc,h.first,h.second,h.sp,h.link,g.nested_aligned,?_,
    live.1,live.2.1,live.2.2.1,live.2.2.2.1,⟨status,st,mp⟩,mode,?_,
    g.record,subvalid g.scratch g.inputArea,z.text.valid,
    (fun v hv hs => g.recordStack v hv (submem g.inputArea hs)),z.text.packet,?_,
    z.fetch s f,z.read s f _ ⟨by decide,ct.2.1,.inr (.inr (.inr (.inl g.usedRange)))⟩ ct,
    localLease 64 (by decide) (by decide),?_,?_,?_,?_,?_,
    (fun m hm => z.write s f m hm _ ct),addApart e low,addApart e high,addApart e ct,
    a.physical a.b.packet,z.backing,?_,?_,z.linear 48 (by decide)⟩,rfl⟩
  · change Sail.BitVec.access (address a.b.entry 356) 0 = 0#1
    rw [e.located.entry]
    exact address_aligned e 356 (by decide)
  · rw [h.countWord e];exact admitted_slot gate
  · intro i hi
    apply halfword_aligned_of_toNat
    have al := z.aligned
    have even : i % 2 = 0 :=
      (by decide : ∀ j ∈ AddRef.RISCV64.offsets, j % 2 = 0) i hi
    change (a.b.child .append + BitVec.ofNat 64 i).toNat % 2 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  · change AddRef.RISCV64.LoadLease (mapping a s) s a.footprint
      (localPtr .linuxRV a.b 64+8) (a.physical (localPtr .linuxRV a.b 64+8))
    rw [show localPtr .linuxRV a.b 64+8 = localPtr .linuxRV a.b 72 from localPlus _ _ 64 8]
    exact localLease 72 (by decide) (by decide)
  · rw [h.location e];exact low.2.1
  · rw [h.location e];exact high.2.1
  · rw [h.location e];exact fun m hm => z.write s f m hm _ low
  · rw [h.location e];exact fun m hm => z.write s f m hm _ high
  · rw [h.countWord e]
    exact z.linear (slotIndex a.b) (by have := slotBound gate;omega)
  · change a.physical (recordSlot a.b+8) = a.physical (recordSlot a.b)+8
    have bound := slotBound gate
    rw [recordHigh,recordSlot,StreamRead.address,StreamRead.address,
      z.linear _ (by omega),z.linear _ (by omega),BitVec.ofNat_add,BitVec.add_assoc]
    rfl

end Quic.StreamFrame.RISCV64
