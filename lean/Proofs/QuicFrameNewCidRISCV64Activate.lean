import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Commit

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

def activateLog (p : Buffers) : List Event :=
  [⟨p.entry + 234, 4, [(.read, slotBase p + 72, 8)]⟩,
   ⟨p.entry + 238, 2, []⟩,
   ⟨p.entry + 240, 4, []⟩,
   ⟨p.entry + 244, 4, [(.write, slotBase p + 72, 8)]⟩]

theorem activateToken (e : Loaded load a) {h : Prefix} {d : Controls} {id flag : Nat} {m : Bytes}
    (hf : slotWord a.b m 72 = flag)
    (q : Planned a h d id m s) (p80 : At (a := a) load s 234) :
    ∃ t, Runs a (activateLog a.b) s t ∧
      Planned a h d id (saveWord a.b m 72 (flag ||| 65536)) t ∧ At (a := a) load t 248 := by
  have c := q.base
  have src80 : HasWord s 9 (slotBase a.b) := q.conn
  have show80 : reg s .x9 = slotBase a.b := by
    have val : s.regs.get? .x9 = some (slotBase a.b) := src80
    simp [reg,val]
  have input80_0 : LimitCell a.b.arena (slotBase a.b + 72) := e.geometry.slot_cell 72 (by decide) (by decide)
  have word80_0 : wordAt (bytes a s) (slotBase a.b + 72) = BitVec.ofNat 64 flag := by
    have eq := c.view.slot_read e.geometry 72 (by decide)
    rw [hf] at eq
    exact eq
  have val80 : mappedBytes (mapping a s) (slotBase a.b + 72) 8 = BitVec.ofNat 64 flag :=
    (mappedWord (m := bytes a s) input80_0.fit rfl).trans word80_0
  obtain ⟨r80,p81⟩ := one_load8 e p80 (by decide) (src := 9) (dst := 17)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src80 72 rfl (slotBase a.b + 72) rfl
    ⟨by decide,input80_0.align,.inr (.inr (.inl input80_0.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val80] at r80 p81
  let u81 := regStep load.actualEntry 234 s 17 (BitVec.ofNat 64 flag)
  change At (a := a) load u81 238 at p81
  have w80 : HasWord u81 17 (BitVec.ofNat 64 flag) := word_set (validReg _ (by decide)) _
  obtain ⟨r81,p82⟩ := one_lui e p81
  let u82 := regStep load.actualEntry 238 u81 7 (65536#64)
  change At (a := a) load u82 240 at p82
  have w81 : HasWord u82 7 (65536#64) := word_set (validReg _ (by decide)) _
  obtain ⟨r82,p83⟩ := one_or e p82 (by decide) (lhs := 17) (rhs := 7) (dst := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (w80.regKeep (by decide)) w81 rfl
  let u83 := regStep load.actualEntry 240 u82 17 (BitVec.ofNat 64 flag ||| 65536#64)
  change At (a := a) load u83 244 at p83
  have w82 : HasWord u83 17 (BitVec.ofNat 64 flag ||| 65536#64) := word_set (validReg _ (by decide)) _
  have marked : HasWord u83 17 (BitVec.ofNat 64 (flag ||| 65536)) := by
    rw [BitVec.ofNat_or]; exact w82
  have before : Epilogue a m u83 := ⟨c.frame.mem p83.frame rfl,c.view,c.spill,(((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩
  have b83 : HasWord u83 9 (slotBase a.b) := ((q.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have see83 : reg u83 .x9 = slotBase a.b := by
    have val : u83.regs.get? .x9 = some (slotBase a.b) := b83
    simp [reg,val]
  have cell83_0 : LimitCell a.b.arena (slotBase a.b + 72) := by
    exact e.geometry.slot_cell 72 (by decide) (by decide)
  have ok83 : canWrite a.b (slotBase a.b + 72) 8 := ⟨by decide,cell83_0.align,.inr (.inl cell83_0.hit)⟩
  have val83 : HasWord u83 17 (BitVec.ofNat 64 (flag ||| 65536)) := marked
  let u84 := storeStep load.actualEntry 244 u83 (a.physical (slotBase a.b + 72)) 8 ((BitVec.ofNat 64 (flag ||| 65536)).setWidth 64)
  obtain ⟨r83,p84⟩ := one_store8 e p83 (by decide) (base := 9) (src := 17) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + 72) b83 val83 72 rfl (by rfl) ok83 cell83_0.align
  change At (a := a) load u84 248 at p84
  have c84 : Epilogue a (written (m) (slotBase a.b + 72) (BitVec.ofNat 64 (flag ||| 65536))) u84 :=
    before.store e (.inl cell83_0.hit) cell83_0.align (off := 244) _ p84.frame
  have run := r80.append (r81.append (r82.append (r83)))
  refine ⟨u84,?_,⟨c84,((((q.conn).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.src).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.next).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.seq).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.prior).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.len).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.queued).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.live).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,((((q.spare).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,q.init.write.write.write.store⟩,p84⟩
  simpa only [observe,activateLog,List.cons_append,List.nil_append,e.entry,e.width,show80,see83] using run

end Quic.FrameNewCid.RISCV64
