import Proofs.QuicDropSpaceRecordsX86Pre
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

open Quic.RingTidy.X86_64 (ExecutionEntry capacity initialHead initialCount slotLive scanTrace)
open Registered (Remaining activeSlot active nextSlot firstSlot)

structure Last (c : Call os) (s : Cpu) : Prop where
  ctx : Nested c (complete c.a.data c.a.q c.a.r) s
  positive : 0 < c.a.r.count
  start : s.rip = c.a.b.base-80
  metaPtr : s.regs.rdi = connection c.key+2200
  data : s.regs.rsi = offset c.a.b.state c.a.r.records
  lr : s.mem.readSize .q s.regs.rsp = c.a.b.base+238

theorem Last.dimensions (h : Last c s) : (capacity s).toNat = c.a.r.capacity ∧
    (initialHead s).toNat = c.a.r.head ∧ (initialCount s).toNat = c.a.r.count := by
  have header := h.ctx.mem.geometry ((completeRing c.valid.layout c.a.data).trans c.valid.ring)
  have a (p : Val) : p+2200+8 = p+2208 := by simp [BitVec.add_assoc]
  have b (p : Val) : p+2200+16 = p+2216 := by simp [BitVec.add_assoc]
  rw [capacity,initialHead,initialCount,h.metaPtr,a,b,header.capacity,header.head,header.count]
  exact ⟨wn c.valid.small.2.1,wn c.valid.small.1,wn c.valid.small.2.2⟩

theorem Last.address (h : Last c s) : Quic.RingTidy.X86_64.slotAddress s = slotAddress c.key := by
  funext j
  rw [Quic.RingTidy.X86_64.slotAddress,h.data]
  rfl

theorem Last.surviving (h : Last c s) :
    Remaining c.a.r (complete c.a.data c.a.q c.a.r) (slotLive s) := by
  intro i hi
  have valid := slotBound c.a.r i hi c.valid.layout.ringOccupied
  rw [slotLive,h.address,Quic.RingTidy.X86_64.readWord,slotAddress,BitVec.add_comm (_ <<< _)]
  exact (RingTidy.mask_bit _ 24 (by decide)).trans (c.valid.readLive h.ctx.mem.state valid)

theorem Last.entry (h : Last c s) : ExecutionEntry (c.a.b.base-80) s := by
  obtain ⟨cap,hd,num⟩ := h.dimensions
  have a : s.regs.rdi + 8 = connection c.key+2208 := by rw [h.metaPtr];simp [BitVec.add_assoc]
  have b : s.regs.rdi + 16 = connection c.key+2216 := by rw [h.metaPtr];simp [BitVec.add_assoc]
  have fitH : Fits c.a.b.ram (s.regs.rdi+8) 8 := by rw [a];exact c.fitsConn (j := 2208) (by decide)
  have fitN : Fits c.a.b.ram (s.regs.rdi+16) 8 := by rw [b];exact c.fitsConn (j := 2216) (by decide)
  obtain ⟨v,sep,_,canon,_⟩ := c.protectedText (tidyCode c.a.b) (by simp)
  have code : Fits (tidyCode c.a.b) (c.a.b.base-80) 66 := ⟨Nat.le_refl _,Nat.le_refl _⟩
  refine ⟨h.start,h.ctx.live,h.ctx.mem.code.tidy,?_,canon 11 (by change 11 < 66;decide),canon 55 (by change 55 < 66;decide),?_,?_,?_,?_,?_,?_⟩
  · rw [h.ctx.sp];exact c.fpAlign
  · rw [cap];exact c.valid.layout.capacityBound
  · rw [cap,hd];exact c.valid.layout.headLt h.positive
  · rw [cap,num];exact c.valid.layout.ringOccupied
  · intro i hi j hj
    exact ⟨separate v c.valid.ext sep code fitH i hi j hj,separate v c.valid.ext sep code fitN i hi j hj⟩
  · rw [h.ctx.sp]
    intro i hi j hj
    exact ⟨(separate c.valid.ext c.fs c.noAlias fitH (linkSlot c) j hj i hi).symm,
      (separate c.valid.ext c.fs c.noAlias fitN (linkSlot c) j hj i hi).symm⟩
  · rw [h.lr];exact c.canonicalCode.1 238 (by decide)

theorem limitedScan (base : Val) (atSlot : Nat → Val) {f g : Nat → Bool} (r : Ring)
    (head : r.head < r.capacity) (agree : ∀ j < r.count, f (r.slot j) = g (r.slot j)) :
    scanTrace base atSlot f r.capacity r.head r.count =
    scanTrace base atSlot g r.capacity r.head r.count := by
  have go (n i : Nat) (hi : i+n ≤ r.count) :
      scanTrace base atSlot f r.capacity (r.slot i) n =
      scanTrace base atSlot g r.capacity (r.slot i) n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [scanTrace,scanTrace,agree i (by omega),nextSlot r (by omega),ih (i+1) (by omega)]
  simpa only [firstSlot r head] using go r.count 0 (by omega)

theorem Last.trace (h : Last c s) :
    Quic.RingTidy.X86_64.publicTrace (c.a.b.base-80) s = tidyTrace c.a.key := by
  obtain ⟨cap,hd,num⟩ := h.dimensions
  have agree (i : Nat) (hi : i < c.a.r.count) : slotLive s (c.a.r.slot i) = active c.a.key (c.a.r.slot i) :=
    (h.surviving i hi).trans (activeSlot c.valid hi).symm
  rw [Quic.RingTidy.X86_64.publicTrace,Quic.RingTidy.X86_64.finishTrace,h.metaPtr,h.ctx.sp,cap,hd,num,h.address,
    limitedScan _ _ _ (c.valid.layout.headLt h.positive) agree]
  rfl


end Quic.DropSpaceRecords.X86_64
