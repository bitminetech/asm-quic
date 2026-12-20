import Proofs.QuicStreamOutRecordData
import Proofs.QuicStreamOutRecordArea
import Expected.QuicStreamOutRISCV64RecordCall
import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64RecordLive

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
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

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

variable {c : Control}
open Quic.StreamFree.Registered (wordAt)

variable {count : UInt64}

theorem AtRecord.countWord (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    StreamRef.RISCV64.used (recordArgs a s) = count.toBitVec := by
  have g := e.geometry
  have valid := subvalid g.record g.usedRange
  exact (mappedWord valid rfl).trans (data.live g h.bank).used

theorem AtRecord.location (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    StreamRef.RISCV64.targetSlot (recordArgs a s) = refAddress a.b count := by
  rw [StreamRef.RISCV64.targetSlot,h.countWord e data]
  exact recordLocation _ _

theorem AtRecord.value (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    StreamRef.RISCV64.frameRef (recordArgs a s) =
      StreamRef.reference c.kind a.b.q.generation.toBitVec (a.b.q.slot.toBitVec.setWidth 64) := by
  have g := e.geometry
  have kind : StreamRef.RISCV64.kind (recordArgs a s) = c.kind := by
    exact (mappedWord (subvalid g.stack g.kindArea) rfl).trans h.inputs.1
  have slot : StreamRef.RISCV64.slot (recordArgs a s) = a.b.q.slot.toBitVec.setWidth 64 := by
    exact (mappedWord (subvalid g.stack g.slotArea) rfl).trans h.inputs.2
  have gen : StreamRef.RISCV64.generation (recordArgs a s) = a.b.q.generation.toBitVec := by
    have low := (data.live g h.bank).low
    have valid := subvalid g.state g.generation
    change mappedBytes (mapping a s) a.b.stream 4 = _
    apply BitVec.eq_of_toNat_eq
    rw [mapped_readLE _ _ _ _ valid,low];rfl
  rw [StreamRef.RISCV64.frameRef,kind,gen,slot]

theorem recordCounter (g : Geometry .linuxRV a.b) :
    canWrite a.b (a.b.packet+48) 8 := by
  have loc : (a.b.packet+48).toNat = a.b.packet.toNat+48 :=
    offset_nat g.record (d := 48) (w := 8) (by change 48+8 ≤ 160;decide) (by decide)
  exact ⟨by decide,by rw [loc,Nat.add_mod,g.aligned a.b.packet (by simp)],.inr (.inl g.usedRange)⟩

theorem recordApart (e : Loaded l a) {v : Address} (ok : canWrite a.b v 8) :
    ∀ i < 8, ¬ a.footprint (a.physical v + BitVec.ofNat 64 i).toNat := by
  intro i hi
  rw [← e.writeLinear v 8 ok i hi]
  exact e.writesApart v 8 ok i hi

theorem AtRecord.granted (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) :
    ∃ grant : StreamRef.RISCV64.Entry (recordArgs a s), grant.backing = a.physical a.b.packet := by
  have g := e.geometry
  have gate := data.space
  have f := h.frame.platform
  have live := e.live s f
  obtain ⟨status,_,st,mp,_⟩ := e.translation s f.regs
  have mode (u : RAMMachine) (same : ControlsAgree s u) :
      ∃ mode, (translationMode .User).run u = .ok mode u := by
    obtain ⟨_,mode,_,_,run⟩ := e.translation u
      (fun r nr => (f.regs r nr).trans (same r (fun q => nr (.inl (.inl q)))))
    exact ⟨mode,run⟩
  have low : canWrite a.b (refAddress a.b count) 8 :=
    ⟨by decide,(g.slotAlign gate).1,.inr (.inl (g.slotLow gate))⟩
  have high : canWrite a.b (refAddress a.b count+8) 8 :=
    ⟨by decide,(g.slotAlign gate).2,.inr (.inl (g.slotHigh gate))⟩
  have ct := recordCounter g
  have ptr : (recordArgs a s).target = resume a.b (recordCall c) := by
    simp only [recordArgs,h.link,Option.getD_some]
  have tgt : s.regs.get? .x1 = some (recordArgs a s).target :=
    h.link.trans (congrArg some ptr.symm)
  have loc : (recordArgs a s).lowPhysical = a.physical (refAddress a.b count) ∧
      (recordArgs a s).highPhysical = a.physical (refAddress a.b count+8) := by
    have value : mappedBytes (mapping a s) (a.b.packet+48) 8 = count.toBitVec := h.countWord e data
    simp only [recordArgs,value]
    exact ⟨trivial,trivial⟩
  have gen : canRead a.b a.b.stream 2 := by
    have al := g.aligned a.b.stream (by simp)
    exact ⟨by decide,by omega,.inl (subinside g.generation (includes (by decide)))⟩
  have kind : canRead a.b (refKind .linuxRV a.b) 1 :=
    ⟨by decide,Nat.mod_one _,.inr (.inr (.inr (subinside g.kindArea (includes (by decide)))))⟩
  have slot : canRead a.b (refSlot .linuxRV a.b) 4 := by
    have al := g.indexAlign
    exact ⟨by decide,by omega,.inr (.inr (.inr (subinside g.slotArea (includes (by decide)))))⟩
  refine ⟨⟨a.footprint,h.pc,h.kind,h.generation,h.slot,h.packet,h.sp,tgt,g.nested_aligned,?_,
    live.1,live.2.1,live.2.2.1,live.2.2.2.1,⟨status,st,mp⟩,mode,?_,
    g.record,subvalid g.stack g.kindArea,subvalid g.state g.generation,subvalid g.stack g.slotArea,
    g.kindAlign,g.aligned a.b.stream (by simp),g.indexAlign,z.text.valid,g.recordInputs.1,g.recordInputs.2.1,
    g.recordInputs.2.2,z.text.packet,?_,z.fetch s f,
    z.read s f _ 8 ⟨by decide,ct.2.1,.inr (.inr (.inl g.usedRange))⟩,
    z.read s f _ _ kind,z.read s f _ _ gen,z.read s f _ _ slot,?_,?_,?_,?_,
    (fun m hm => z.write s f m hm _ ct),?_,?_,recordApart e ct,
    a.physical a.b.packet,z.backing,?_,?_,z.linear 48 (by decide)⟩,rfl⟩
  · rw [ptr,resume,e.located.entry]
    exact address_aligned e _ (by cases c <;> decide)
  · rw [h.countWord e data];exact gate
  · intro i hi
    apply halfword_aligned_of_toNat
    have al := z.aligned
    have even : i % 2 = 0 :=
      (by decide : ∀ j ∈ StreamRef.RISCV64.offsets, j % 2 = 0) i hi
    change (a.b.child .record + BitVec.ofNat 64 i).toNat % 2 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  · rw [h.location e data];exact low.2.1
  · rw [h.location e data];exact high.2.1
  · rw [h.location e data,loc.1];exact fun m hm => z.write s f m hm _ low
  · rw [h.location e data,loc.2];exact fun m hm => z.write s f m hm _ high
  · rw [loc.1];exact recordApart e low
  · rw [loc.2];exact recordApart e high
  · rw [h.countWord e data,loc.1]
    exact z.linear (AddRef.slotOffset count.toNat) (by have := slotBound gate;omega)
  · have bound := slotBound gate
    rw [loc.1,loc.2,recordHigh,refAddress,StreamRead.address,StreamRead.address,
      z.linear _ (by omega),z.linear _ (by omega),BitVec.ofNat_add,BitVec.add_assoc]
    rfl

end Quic.StreamOut.RISCV64
