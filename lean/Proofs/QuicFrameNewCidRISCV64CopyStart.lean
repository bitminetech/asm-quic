import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64CopyRun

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

variable {h : Prefix} {d : Controls} {id off : Nat} {m : Bytes}

def idStartLog (p : Buffers) : List Event :=
  [⟨p.entry + 386, 2, []⟩,
   ⟨p.entry + 388, 4, []⟩]

theorem idStart (e : Loaded load a)
    (q : Destination a h d id m off s) (p123 : At (a := a) load s 386) :
    ∃ t, Runs a (idStartLog a.b) s t ∧
      Moving a h d id m (h.cursor+1) (off+8) h.size 0 t ∧ At (a := a) load t 390 := by
  have z := q.plan
  have c := z.base
  obtain ⟨r123,p124⟩ := one_addi e p123 (by decide) (src := 10) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (q.dst) 8 rfl
  let u124 := regStep load.actualEntry 386 s 10 ((slotBase a.b + BitVec.ofNat 64 off) + 8)
  change At (a := a) load u124 388 at p124
  have w123 : HasWord u124 10 ((slotBase a.b + BitVec.ofNat 64 off) + 8) := word_set (validReg _ (by decide)) _
  have destination : HasWord u124 10 (slotByte a.b (off+8)) := by
    simp only [slotByte,BitVec.ofNat_add,BitVec.add_assoc] at w123 ⊢
    exact w123
  obtain ⟨r124,p125⟩ := one_addi e p124 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u125 := regStep load.actualEntry 388 u124 5 (0#64)
  change At (a := a) load u125 390 at p125
  have w124 : HasWord u125 5 (0#64) := word_set (validReg _ (by decide)) _
  have run := r123.append (r124)
  refine ⟨u125,?_,⟨⟨c.frame.mem p125.frame rfl,c.view,c.spill,((c.sp.regKeep (by decide)).regKeep (by decide))⟩,(z.conn.regKeep (by decide)).regKeep (by decide),(z.output.regKeep (by decide)).regKeep (by decide),(z.next.regKeep (by decide)).regKeep (by decide),(z.prior.regKeep (by decide)).regKeep (by decide),(z.queued.regKeep (by decide)).regKeep (by decide),(z.src.regKeep (by decide)).regKeep (by decide),destination.regKeep (by decide),(z.len.regKeep (by decide)).regKeep (by decide),w124,z.init.write.write⟩,p125⟩
  · simpa only [observe,idStartLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def tokenStartLog (p : Buffers) : List Event :=
  [⟨p.entry + 412, 4, []⟩,
   ⟨p.entry + 414, 4, []⟩,
   ⟨p.entry + 418, 2, []⟩,
   ⟨p.entry + 420, 4, []⟩]

theorem tokenStart (e : Loaded load a)
    (q : Moving a h d id m (h.cursor+1) (off+8) h.size h.size s) (p131 : At (a := a) load s 412) :
    ∃ t, Runs a (tokenStartLog a.b) s t ∧
      Moving a h d id m (h.cursor+1+h.size) (off+40) 16 0 t ∧ At (a := a) load t 422 := by
  have z := q
  have c := z.base
  obtain ⟨r131,p132⟩ := one_add e p131 (by decide) (lhs := 18) (rhs := 13) (dst := 18)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ q.src q.len rfl
  let u132 := regStep load.actualEntry 412 s 18 (relativeAddress a.b.packet (h.cursor+1) + BitVec.ofNat 64 h.size)
  change At (a := a) load u132 414 at p132
  have w131 : HasWord u132 18 (relativeAddress a.b.packet (h.cursor+1) + BitVec.ofNat 64 h.size) := word_set (validReg _ (by decide)) _
  have packet : HasWord u132 18 (relativeAddress a.b.packet (h.cursor+1+h.size)) := by
    unfold relativeAddress at w131 ⊢
    rw [BitVec.ofNat_add (h.cursor+1),← BitVec.add_assoc]; exact w131
  obtain ⟨r132,p133⟩ := one_addi e p132 (by decide) (src := 10) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (q.dst.regKeep (by decide)) 32 rfl
  let u133 := regStep load.actualEntry 414 u132 10 (slotByte a.b (off+8) + 32)
  change At (a := a) load u133 418 at p133
  have w132 : HasWord u133 10 (slotByte a.b (off+8) + 32) := word_set (validReg _ (by decide)) _
  have destination : HasWord u133 10 (slotByte a.b (off+40)) := by
    simp only [slotByte,BitVec.ofNat_add,BitVec.add_assoc] at w132 ⊢
    exact w132
  obtain ⟨r133,p134⟩ := one_addi e p133 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u134 := regStep load.actualEntry 418 u133 5 (0#64)
  change At (a := a) load u134 420 at p134
  have w133 : HasWord u134 5 (0#64) := word_set (validReg _ (by decide)) _
  obtain ⟨r134,p135⟩ := one_addi e p134 (by decide) (src := 0) (dst := 13)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 16 rfl
  let u135 := regStep load.actualEntry 420 u134 13 (16#64)
  change At (a := a) load u135 422 at p135
  have w134 : HasWord u135 13 (16#64) := word_set (validReg _ (by decide)) _
  have run := r131.append (r132.append (r133.append (r134)))
  refine ⟨u135,?_,⟨⟨c.frame.mem p135.frame rfl,c.view,c.spill,((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,(((z.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),(((z.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),(((z.next.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),(((z.prior.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),(((z.queued.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),((packet.regKeep (by decide)).regKeep (by decide)).regKeep (by decide),(destination.regKeep (by decide)).regKeep (by decide),w134,w133.regKeep (by decide),z.init.write.write.write.write⟩,p135⟩
  · simpa only [observe,tokenStartLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
