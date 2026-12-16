import Proofs.QuicRecordGoneRISCV64ChildCode
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {i : Nat}

theorem FrameStart.registers {k : Site} (h : FrameStart a k s i) :
    ∀ r ∈ [.x2,.x8,.x9,.x10,.x11,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27],
      (s.regs.get? r).isSome := by
  intro r member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show s.regs.get? .x2 = some (frame (buffers a)) from h.sp];rfl
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · rw [show s.regs.get? .x10 = some ((buffers a).state) from h.stateArg];rfl
  · rw [show s.regs.get? .x11 = some ((buffers a).arg .linuxRV) from h.requestArg];rfl
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)
  · rw [show s.regs.get? .x25 = some ((buffers a).state) from h.base];rfl
  · exact h.scratch _ (by decide)
  · exact h.scratch _ (by decide)

theorem handler_aligned (e : Loaded l a) (k : Site) :
    (childEntry (buffers a) k).toNat % 4 = 0 := by
  have al := e.codeAligned
  unfold childEntry
  rw [buffer_entry e,BitVec.toNat_add,BitVec.toNat_ofNat]
  have offset : k.target .linuxRV % 4 = 0 := by cases k <;> decide
  omega

theorem AckContext.extend {b : RefAcked.RISCV64.Invocation} (ctx : AckContext a d s b)
    (h : FrameStart a .ack s i) (fr : RefAcked.RISCV64.CallFrame b t) : CallFrame a t := by
  refine ⟨fun r out => (h.fixed.1 r out).trans ?_,(fun j mem => (h.fixed.2 j mem).trans ?_),h.fixed.retains.trans ?_⟩
  · rw [← ctx.initial]
    apply fr.1
    intro hit
    apply out
    simp only [RefAcked.RISCV64.volatileReg,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold volatileReg <;> decide
  · rw [← ctx.initial]
    exact fr.2 _ (by rw [ctx.footprint];exact mem)
  · rw [← ctx.initial]; exact fr.retains

theorem AckContext.read {b : RefAcked.RISCV64.Invocation} (ctx : AckContext a d s b)
    (e : Loaded l a) {v : Address} {n : Nat}
    (ok : RefAcked.RISCV64.canRead (RefAcked.RISCV64.buffers b) v n) : canRead (buffers a) v n := by
  rw [ctx.storage] at ok
  have loan := ackLoan e.geometry
  refine ⟨ok.1,ok.2.1,?_⟩
  rcases ok.2.2 with state|arg|st
  · exact .inl state
  · exact .inr (.inr (e.geometry.stack_read (loan.insideArg arg)))
  · exact .inr (.inr (e.geometry.stack_read (loan.insideStack st)))

theorem AckContext.write {b : RefAcked.RISCV64.Invocation} (ctx : AckContext a d s b)
    (e : Loaded l a) {v : Address} {n : Nat}
    (ok : RefAcked.RISCV64.canWrite (RefAcked.RISCV64.buffers b) v n) : canWrite (buffers a) v n := by
  rw [ctx.storage] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.imp_right (fun st => (ackLoan e.geometry).insideWrite st)⟩

theorem LossContext.extend {b : RefLost.RISCV64.Invocation} (ctx : LossContext a d s b)
    (h : FrameStart a .loss s i) (fr : RefLost.RISCV64.CallFrame b t) : CallFrame a t := by
  refine ⟨fun r out => (h.fixed.1 r out).trans ?_,(fun j mem => (h.fixed.2 j mem).trans ?_),h.fixed.retains.trans ?_⟩
  · rw [← ctx.initial]
    apply fr.1
    intro hit
    apply out
    simp only [RefLost.RISCV64.volatileReg,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> unfold volatileReg <;> decide
  · rw [← ctx.initial]
    exact fr.2 _ (by rw [ctx.footprint];exact mem)
  · rw [← ctx.initial]; exact fr.retains

theorem LossContext.read {b : RefLost.RISCV64.Invocation} (ctx : LossContext a d s b)
    (e : Loaded l a) {v : Address} {n : Nat}
    (ok : RefLost.RISCV64.canRead (RefLost.RISCV64.buffers b) v n) : canRead (buffers a) v n := by
  rw [ctx.storage] at ok
  have loan := lossLoan e.geometry
  refine ⟨ok.1,ok.2.1,?_⟩
  rcases ok.2.2 with state|arg|st
  · exact .inl state
  · exact .inr (.inr (e.geometry.stack_read (loan.insideArg arg)))
  · exact .inr (.inr (e.geometry.stack_read (loan.insideStack st)))

theorem LossContext.write {b : RefLost.RISCV64.Invocation} (ctx : LossContext a d s b)
    (e : Loaded l a) {v : Address} {n : Nat}
    (ok : RefLost.RISCV64.canWrite (RefLost.RISCV64.buffers b) v n) : canWrite (buffers a) v n := by
  rw [ctx.storage] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.imp_right (fun st => (lossLoan e.geometry).insideWrite st)⟩

theorem FrameStart.loadAck (h : FrameStart a .ack s i) (e : Loaded l a)
    (code : AckImage a d)
    {b : RefAcked.RISCV64.Invocation} (ctx : AckContext a d s b) :
    RefAcked.RISCV64.Loaded (d.load .ack) b := by
  have bound := bound_calls e d
  have g := e.geometry
  have loan := ackLoan g
  have geo := bound.ack_geometry g e.stackAligned code.installed
  have incoming := bound.ack_incoming g (h.wrapper e)
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,destination bound];exact h.pc
  · rw [ctx.initial]
    change s.regs.get? .x1 = some (continuation (d.load .ack))
    rw [continuation_eq bound];exact h.link
  · rw [ctx.initial];exact h.registers
  · rw [ctx.storage,ctx.physical,ctx.initial];exact incoming
  · rw [ctx.storage];exact geo
  · rw [ctx.storage];exact g.child_align e.stackAligned
  · rw [destination bound];exact handler_aligned e _
  · change Sail.BitVec.access (continuation (d.load .ack)) 0 = 0#1
    rw [continuation_eq bound]
    unfold linkPC
    rw [buffer_entry e]
    exact address_aligned e _ (by decide)
  · rw [ctx.initial,ctx.physical];exact h.imageAck code
  · rw [ctx.storage,ctx.footprint,ctx.physical];exact code.protectedCode
  · exact fun u f => e.live _ (ctx.extend h f)
  · exact fun u f => e.translation _ (ctx.extend h f)
  · intro u f
    unfold RefAcked.RISCV64.mapping
    rw [ctx.physical]
    exact code.fetch u (ctx.extend h f)
  · rw [ctx.physical]
    exact fun v q n ok => e.writeInjective v q n (ctx.write e ok)
  · rw [ctx.physical]
    exact fun v n ok => e.writeLinear v n (ctx.write e ok)
  · rw [ctx.physical,ctx.footprint]
    exact fun v n ok => e.writesApart v n (ctx.write e ok)
  · intro u f v n ok
    unfold RefAcked.RISCV64.mapping
    rw [ctx.physical]
    exact e.loads u (ctx.extend h f) v n (ctx.read e ok)
  · rw [ctx.physical]
    exact fun u f v n ok => e.stores u (ctx.extend h f) v n (ctx.write e ok)

theorem FrameStart.loadLoss (h : FrameStart a .loss s i) (e : Loaded l a)
    (code : LossImage a d)
    {b : RefLost.RISCV64.Invocation} (ctx : LossContext a d s b) :
    RefLost.RISCV64.Loaded (d.load .loss) b := by
  have bound := bound_calls e d
  have g := e.geometry
  have loan := lossLoan g
  have geo := bound.loss_geometry g e.stackAligned code.installed
  have incoming := bound.loss_incoming g (h.wrapper e)
  refine ⟨ctx.caller,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [ctx.initial,destination bound];exact h.pc
  · rw [ctx.initial]
    change s.regs.get? .x1 = some (continuation (d.load .loss))
    rw [continuation_eq bound];exact h.link
  · rw [ctx.initial];exact h.registers
  · rw [ctx.storage,ctx.physical,ctx.initial];exact incoming
  · rw [ctx.storage];exact geo
  · rw [ctx.storage];exact g.child_align e.stackAligned
  · rw [destination bound];exact handler_aligned e _
  · change Sail.BitVec.access (continuation (d.load .loss)) 0 = 0#1
    rw [continuation_eq bound]
    unfold linkPC
    rw [buffer_entry e]
    exact address_aligned e _ (by decide)
  · rw [ctx.initial,ctx.physical];exact h.imageLoss code
  · rw [ctx.storage,ctx.footprint,ctx.physical];exact code.protectedCode
  · exact fun u f => e.live _ (ctx.extend h f)
  · exact fun u f => e.translation _ (ctx.extend h f)
  · intro u f
    unfold RefLost.RISCV64.mapping
    rw [ctx.physical]
    exact code.fetch u (ctx.extend h f)
  · rw [ctx.physical]
    exact fun v q n ok => e.writeInjective v q n (ctx.write e ok)
  · rw [ctx.physical]
    exact fun v n ok => e.writeLinear v n (ctx.write e ok)
  · rw [ctx.physical,ctx.footprint]
    exact fun v n ok => e.writesApart v n (ctx.write e ok)
  · intro u f v n ok
    unfold RefLost.RISCV64.mapping
    rw [ctx.physical]
    exact e.loads u (ctx.extend h f) v n (ctx.read e ok)
  · rw [ctx.physical]
    exact fun u f v n ok => e.stores u (ctx.extend h f) v n (ctx.write e ok)

end Quic.RecordGone.RISCV64