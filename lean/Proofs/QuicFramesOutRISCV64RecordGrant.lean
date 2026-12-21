import Proofs.QuicFramesOutRecordData
import Proofs.QuicFramesOutRecordArea
import Expected.QuicFramesOutRISCV64RecordCall
import Proofs.QuicFramesOutGateProtect
import Expected.QuicFramesOutRISCV64GateImage
import Proofs.QuicFramesOutRISCV64RecordLive

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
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

variable {c : Address}
open Quic.StreamFree.Registered (wordAt)

variable {count : UInt64}

theorem AtRecord.countWord (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    AddRef.RISCV64.used (recordArgs a s) = count.toBitVec := by
  have g := e.geometry
  have valid := subvalid g.record g.usedRange
  exact (mappedWord valid rfl).trans (data.live g h.bank).used

theorem AtRecord.location (h : AtRecord a m c s) (e : Loaded l a) (data : RecordData a.b m count) :
    AddRef.RISCV64.targetSlot (recordArgs a s) = refAddress a.b count := by
  rw [AddRef.RISCV64.targetSlot,h.countWord e data]
  exact recordLocation _ _

theorem AtRecord.value (h : AtRecord a m c s) (e : Loaded l a) (_data : RecordData a.b m count) :
    AddRef.RISCV64.frameRef (recordArgs a s) = recovery c := by
  have g := e.geometry
  have low : AddRef.RISCV64.lo (recordArgs a s) = (1 : Address) :=
    (mappedWord (subvalid g.stack g.kindArea) rfl).trans h.inputs.1
  have high : AddRef.RISCV64.hi (recordArgs a s) = c := by
    change mappedBytes (mapping a s) (refKind .linuxRV a.b + 8) 8 = _
    rw [valueNext]
    exact (mappedWord (subvalid g.stack g.valueArea) rfl).trans h.inputs.2
  rw [AddRef.RISCV64.frameRef,low,high]
  rfl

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
    ∃ grant : AddRef.RISCV64.Entry (recordArgs a s), grant.backing = a.physical a.b.packet := by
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
  have ptr : (recordArgs a s).target = resume a.b Call.cryptoRecord := by
    simp only [recordArgs,h.link,Option.getD_some]
  have tgt : s.regs.get? .x1 = some (recordArgs a s).target :=
    h.link.trans (congrArg some ptr.symm)
  have loc : (recordArgs a s).lowPhysical = a.physical (refAddress a.b count) ∧
      (recordArgs a s).highPhysical = a.physical (refAddress a.b count+8) := by
    have value : mappedBytes (mapping a s) (a.b.packet+48) 8 = count.toBitVec := h.countWord e data
    simp only [recordArgs,value]
    exact ⟨trivial,trivial⟩
  have kind : canRead a.b (refKind .linuxRV a.b) 8 :=
    ⟨by decide,g.kindAlign,.inr (.inr (.inr g.kindArea))⟩
  have value : canRead a.b (refValue .linuxRV a.b) 8 :=
    ⟨by decide,g.valueAlign,.inr (.inr (.inr g.valueArea))⟩
  refine ⟨⟨a.footprint,h.pc,h.packet,h.kind,h.sp,tgt,g.nested_aligned,?_,
    live.1,live.2.1,live.2.2.1,live.2.2.2.1,⟨status,st,mp⟩,mode,?_,
    g.record,subvalid g.stack g.refRange,z.text.valid,g.refApart,z.text.packet,?_,z.fetch s f,
    z.read s f _ ⟨by decide,ct.2.1,.inr (.inr (.inl g.usedRange))⟩,
    z.read s f _ kind,?_,?_,?_,?_,?_,
    (fun m hm => z.write s f m hm _ ct),?_,?_,recordApart e ct,
    a.physical a.b.packet,z.backing,?_,?_,z.linear 48 (by decide)⟩,rfl⟩
  · rw [ptr,resume,e.located.entry]
    exact address_aligned e _ (by decide)
  · rw [h.countWord e data];exact gate
  · intro i hi
    apply halfword_aligned_of_toNat
    have al := z.aligned
    have even : i % 2 = 0 :=
      (by decide : ∀ j ∈ AddRef.RISCV64.offsets, j % 2 = 0) i hi
    change (a.b.child .record + BitVec.ofNat 64 i).toNat % 2 = 0
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat];omega
  · change AddRef.RISCV64.LoadLease _ _ _ (refKind .linuxRV a.b + 8) _
    rw [valueNext]
    exact z.read s f _ value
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

end Quic.FramesOut.RISCV64
