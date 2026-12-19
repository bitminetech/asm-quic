import Proofs.QuicFrameNewCidPadding
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Clear

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

def padLog (p : Buffers) (off : Nat) : List Event :=
  [⟨p.entry + 368, 4, [(.write, slotBase p + BitVec.ofNat 64 off, 8)]⟩,
   ⟨p.entry + 370, 4, [(.write, slotBase p + BitVec.ofNat 64 off + 8, 8)]⟩,
   ⟨p.entry + 374, 4, [(.write, slotBase p + BitVec.ofNat 64 off + 16, 8)]⟩,
   ⟨p.entry + 378, 4, [(.write, slotBase p + BitVec.ofNat 64 off + 24, 8)]⟩,
   ⟨p.entry + 382, 4, [(.write, slotBase p + BitVec.ofNat 64 off + 32, 8)]⟩]

theorem padRecord (e : Loaded load a) {h : Prefix} {d : Controls} {id off : Nat} {m : Bytes}
    (bound : off + 56 ≤ 2520) (aligned : off % 8 = 0)
    (q : Destination a h d id m off s) (p118 : At (a := a) load s 368) :
    ∃ t, Runs a (padLog a.b off) s t ∧ Destination a h d id (padded a.b m off h) off t ∧
      At (a := a) load t 386 := by
  have c := q.plan.base
  have b118 : HasWord s 10 (slotBase a.b + BitVec.ofNat 64 off) := q.dst
  have see118 : reg s .x10 = slotBase a.b + BitVec.ofNat 64 off := by
    have val : s.regs.get? .x10 = some (slotBase a.b + BitVec.ofNat 64 off) := b118
    simp [reg,val]
  have cell118_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+0)) := by
    exact e.geometry.slot_cell (off+0) (by omega) (by omega)
  have ok118 : canWrite a.b (slotBase a.b + BitVec.ofNat 64 (off+0)) 8 := ⟨by decide,cell118_0.align,.inr (.inl cell118_0.hit)⟩
  have val118 : HasWord s 13 (BitVec.ofNat 64 h.size) := q.plan.len
  let u119 := storeStep load.actualEntry 368 s (a.physical (slotBase a.b + BitVec.ofNat 64 (off+0))) 8 ((BitVec.ofNat 64 h.size).setWidth 64)
  obtain ⟨r118,p119⟩ := one_store8 e p118 (by decide) (base := 10) (src := 13) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + BitVec.ofNat 64 (off+0)) b118 val118 0 rfl (by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl) ok118 cell118_0.align
  change At (a := a) load u119 370 at p119
  have c119 : Epilogue a (written (m) (slotBase a.b + BitVec.ofNat 64 (off+0)) (BitVec.ofNat 64 h.size)) u119 :=
    c.store e (.inl cell118_0.hit) cell118_0.align (off := 368) _ p119.frame
  have b119 : HasWord u119 10 (slotBase a.b + BitVec.ofNat 64 off) := q.dst.storeKeep
  have see119 : reg u119 .x10 = slotBase a.b + BitVec.ofNat 64 off := by
    have val : u119.regs.get? .x10 = some (slotBase a.b + BitVec.ofNat 64 off) := b119
    simp [reg,val]
  have cell119_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+8)) := by
    exact e.geometry.slot_cell (off+8) (by omega) (by omega)
  have ok119 : canWrite a.b (slotBase a.b + BitVec.ofNat 64 (off+8)) 8 := ⟨by decide,cell119_0.align,.inr (.inl cell119_0.hit)⟩
  have val119 : HasWord u119 0 (BitVec.ofNat 64 0) := rfl
  let u120 := storeStep load.actualEntry 370 u119 (a.physical (slotBase a.b + BitVec.ofNat 64 (off+8))) 8 ((BitVec.ofNat 64 0).setWidth 64)
  obtain ⟨r119,p120⟩ := one_store8 e p119 (by decide) (base := 10) (src := 0) (.inr (validReg _ (by decide))) (.inl rfl)
    _ _ (slotBase a.b + BitVec.ofNat 64 (off+8)) b119 val119 8 rfl (by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl) ok119 cell119_0.align
  change At (a := a) load u120 374 at p120
  have c120 : Epilogue a (written (saveWord a.b (m) (off+0) h.size) (slotBase a.b + BitVec.ofNat 64 (off+8)) (BitVec.ofNat 64 0)) u120 :=
    c119.store e (.inl cell119_0.hit) cell119_0.align (off := 370) _ p120.frame
  have b120 : HasWord u120 10 (slotBase a.b + BitVec.ofNat 64 off) := q.dst.storeKeep.storeKeep
  have see120 : reg u120 .x10 = slotBase a.b + BitVec.ofNat 64 off := by
    have val : u120.regs.get? .x10 = some (slotBase a.b + BitVec.ofNat 64 off) := b120
    simp [reg,val]
  have cell120_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+16)) := by
    exact e.geometry.slot_cell (off+16) (by omega) (by omega)
  have ok120 : canWrite a.b (slotBase a.b + BitVec.ofNat 64 (off+16)) 8 := ⟨by decide,cell120_0.align,.inr (.inl cell120_0.hit)⟩
  have val120 : HasWord u120 0 (BitVec.ofNat 64 0) := rfl
  let u121 := storeStep load.actualEntry 374 u120 (a.physical (slotBase a.b + BitVec.ofNat 64 (off+16))) 8 ((BitVec.ofNat 64 0).setWidth 64)
  obtain ⟨r120,p121⟩ := one_store8 e p120 (by decide) (base := 10) (src := 0) (.inr (validReg _ (by decide))) (.inl rfl)
    _ _ (slotBase a.b + BitVec.ofNat 64 (off+16)) b120 val120 16 rfl (by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl) ok120 cell120_0.align
  change At (a := a) load u121 378 at p121
  have c121 : Epilogue a (written (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (slotBase a.b + BitVec.ofNat 64 (off+16)) (BitVec.ofNat 64 0)) u121 :=
    c120.store e (.inl cell120_0.hit) cell120_0.align (off := 374) _ p121.frame
  have b121 : HasWord u121 10 (slotBase a.b + BitVec.ofNat 64 off) := q.dst.storeKeep.storeKeep.storeKeep
  have see121 : reg u121 .x10 = slotBase a.b + BitVec.ofNat 64 off := by
    have val : u121.regs.get? .x10 = some (slotBase a.b + BitVec.ofNat 64 off) := b121
    simp [reg,val]
  have cell121_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+24)) := by
    exact e.geometry.slot_cell (off+24) (by omega) (by omega)
  have ok121 : canWrite a.b (slotBase a.b + BitVec.ofNat 64 (off+24)) 8 := ⟨by decide,cell121_0.align,.inr (.inl cell121_0.hit)⟩
  have val121 : HasWord u121 0 (BitVec.ofNat 64 0) := rfl
  let u122 := storeStep load.actualEntry 378 u121 (a.physical (slotBase a.b + BitVec.ofNat 64 (off+24))) 8 ((BitVec.ofNat 64 0).setWidth 64)
  obtain ⟨r121,p122⟩ := one_store8 e p121 (by decide) (base := 10) (src := 0) (.inr (validReg _ (by decide))) (.inl rfl)
    _ _ (slotBase a.b + BitVec.ofNat 64 (off+24)) b121 val121 24 rfl (by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl) ok121 cell121_0.align
  change At (a := a) load u122 382 at p122
  have c122 : Epilogue a (written (saveWord a.b (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (off+16) 0) (slotBase a.b + BitVec.ofNat 64 (off+24)) (BitVec.ofNat 64 0)) u122 :=
    c121.store e (.inl cell121_0.hit) cell121_0.align (off := 378) _ p122.frame
  have b122 : HasWord u122 10 (slotBase a.b + BitVec.ofNat 64 off) := q.dst.storeKeep.storeKeep.storeKeep.storeKeep
  have see122 : reg u122 .x10 = slotBase a.b + BitVec.ofNat 64 off := by
    have val : u122.regs.get? .x10 = some (slotBase a.b + BitVec.ofNat 64 off) := b122
    simp [reg,val]
  have cell122_0 : LimitCell a.b.arena (slotBase a.b + BitVec.ofNat 64 (off+32)) := by
    exact e.geometry.slot_cell (off+32) (by omega) (by omega)
  have ok122 : canWrite a.b (slotBase a.b + BitVec.ofNat 64 (off+32)) 8 := ⟨by decide,cell122_0.align,.inr (.inl cell122_0.hit)⟩
  have val122 : HasWord u122 20 (BitVec.ofNat 64 h.seq) := q.plan.seq.storeKeep.storeKeep.storeKeep.storeKeep
  let u123 := storeStep load.actualEntry 382 u122 (a.physical (slotBase a.b + BitVec.ofNat 64 (off+32))) 8 ((BitVec.ofNat 64 h.seq).setWidth 64)
  obtain ⟨r122,p123⟩ := one_store8 e p122 (by decide) (base := 10) (src := 20) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + BitVec.ofNat 64 (off+32)) b122 val122 32 rfl (by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl) ok122 cell122_0.align
  change At (a := a) load u123 386 at p123
  have c123 : Epilogue a (written (saveWord a.b (saveWord a.b (saveWord a.b (saveWord a.b (m) (off+0) h.size) (off+8) 0) (off+16) 0) (off+24) 0) (slotBase a.b + BitVec.ofNat 64 (off+32)) (BitVec.ofNat 64 h.seq)) u123 :=
    c122.store e (.inl cell122_0.hit) cell122_0.align (off := 382) _ p123.frame
  have run := r118.append (r119.append (r120.append (r121.append (r122))))
  refine ⟨u123,?_,⟨⟨c123,(((((q.plan.conn).storeKeep).storeKeep).storeKeep).storeKeep).storeKeep,(((((q.plan.src).storeKeep).storeKeep).storeKeep).storeKeep).storeKeep,(((((q.plan.output).storeKeep).storeKeep).storeKeep).storeKeep).storeKeep,(((((q.plan.next).storeKeep).storeKeep).storeKeep).storeKeep).storeKeep,(((((q.plan.seq).storeKeep).storeKeep).storeKeep).storeKeep).storeKeep,(((((q.plan.prior).storeKeep).storeKeep).storeKeep).storeKeep).storeKeep,(((((q.plan.len).storeKeep).storeKeep).storeKeep).storeKeep).storeKeep,(((((q.plan.queued).storeKeep).storeKeep).storeKeep).storeKeep).storeKeep,(((((q.plan.live).storeKeep).storeKeep).storeKeep).storeKeep).storeKeep,(((((q.plan.spare).storeKeep).storeKeep).storeKeep).storeKeep).storeKeep,q.plan.init.store.store.store.store.store⟩,q.dst.storeKeep.storeKeep.storeKeep.storeKeep.storeKeep⟩,p123⟩
  simpa only [observe,padLog,List.cons_append,List.nil_append,e.entry,e.width,see118,see119,see120,see121,see122] using run

end Quic.FrameNewCid.RISCV64
