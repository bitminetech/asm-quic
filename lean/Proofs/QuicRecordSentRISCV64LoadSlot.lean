import Proofs.QuicRecordSentRISCV64State

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem locPos (b : Buffers) :
    frameBase b + 112 = b.locator .linuxRV := by rfl

def loadSlotLog (p : Buffers) : List Event :=
  [⟨p.entry + 56, 4, [(.read,frameBase p + 112,8)]⟩,
   ⟨p.entry + 58, 4, []⟩]

theorem loadSlot (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 56))
    (result : wordAt (bytes a s) (a.b.locator .linuxRV) = BitVec.ofNat 64 a.x.record) :
    ∃ t, Runs a (loadSlotLog a.b) s t ∧ Control a (original a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 62) ∧
      HasWord t 6 (a.b.slot a.x) := by
  have g := e.geometry
  have read : wordAt (bytes a s) (frameBase a.b + 112) = BitVec.ofNat 64 a.x.record := by
    rw [locPos a.b]; exact result
  have fit : (frameBase a.b + 112).toNat + 8 ≤ 2^64 := by
    rw [locPos a.b]; exact g.resultValid
  have p24 := c.atPC e (off := 56) pc
  have hit := g.resultSlot
  have align := g.locator.2.2
  rw [←locPos] at hit align
  have r24 := one_load8 e p24 (by decide) (src := 2) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 112 rfl (frameBase a.b + 112) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inr hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r24
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),read] at r24
  let u25 := regStep load.actualEntry 56 s 5 (BitVec.ofNat 64 a.x.record)
  have p25 : At (a := a) load u25 58 := r24.2
  have v25 : HasWord u25 5 (BitVec.ofNat 64 a.x.record) := word_set (validReg _ (by decide)) _
  have r25 := one_add e p25 (by decide) (lhs := 9) (rhs := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (c.state.regKeep (by decide)) v25 rfl
  let u26 := regStep load.actualEntry 58 u25 6 (a.b.slot a.x)
  have p26 : At (a := a) load u26 62 := r25.2
  have v26 : HasWord u26 6 (a.b.slot a.x) := word_set (validReg _ (by decide)) _
  refine ⟨u26,?_,⟨c.frame.mem p26.frame rfl,c.view,c.spill,
      ((c.sp.regKeep (by decide)).regKeep (by decide)),
      ((c.state.regKeep (by decide)).regKeep (by decide)),
      ((c.request.regKeep (by decide)).regKeep (by decide)),
      ((c.conn.regKeep (by decide)).regKeep (by decide))⟩,?_,v26⟩
  · have run := (r24.1.append r25.1)
    simp only [observe,e.width,reg2 c.sp,List.cons_append,List.nil_append] at run
    unfold loadSlotLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p26.pc

end Quic.RecordSent.RISCV64
