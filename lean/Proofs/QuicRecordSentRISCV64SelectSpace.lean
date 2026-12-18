import Proofs.QuicRecordSentSpaceField
import Proofs.QuicRecordSentRISCV64SpaceRun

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

def selectSpaceLog (p : Buffers) : List Event :=
  [⟨p.entry + 200, 4, [(.read,frameBase p + 112,8)]⟩,
   ⟨p.entry + 202, 4, []⟩]

theorem selectSpace (e : Loaded load a) (c : Control a (accountArena a) s)
    (savedFlags : HasWord s 20 (BitVec.ofNat 64 a.x.flags))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 200))
    (result : wordAt (bytes a s) (a.b.locator .linuxRV) = BitVec.ofNat 64 (Space.offset a.x.selected)) :
    ∃ t, Runs a (selectSpaceLog a.b) s t ∧ Control a (accountArena a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 206) ∧
      HasWord t 6 (a.b.selected a.x) ∧
      HasWord t 20 (BitVec.ofNat 64 a.x.flags) := by
  have g := e.geometry
  have read : wordAt (bytes a s) (frameBase a.b + 112) = BitVec.ofNat 64 (Space.offset a.x.selected) := by
    rw [locPos a.b]; exact result
  have fit : (frameBase a.b + 112).toNat + 8 ≤ 2^64 := by
    rw [locPos a.b]; exact g.resultValid
  have p66 := c.atPC e (off := 200) pc
  have hit := g.resultSlot
  have align := g.locator.2.2
  rw [←locPos] at hit align
  have r66 := one_load8 e p66 (by decide) (src := 2) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 112 rfl (frameBase a.b + 112) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inr hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r66
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),read] at r66
  let u67 := regStep load.actualEntry 200 s 5 (BitVec.ofNat 64 (Space.offset a.x.selected))
  have p67 : At (a := a) load u67 202 := r66.2
  have v67 : HasWord u67 5 (BitVec.ofNat 64 (Space.offset a.x.selected)) := word_set (validReg _ (by decide)) _
  have r67 := one_add e p67 (by decide) (lhs := 19) (rhs := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (c.conn.regKeep (by decide)) v67 rfl
  dsimp only at r67
  rw [selected_eq] at r67
  let u68 := regStep load.actualEntry 202 u67 6 (a.b.selected a.x)
  have p68 : At (a := a) load u68 206 := r67.2
  have v68 : HasWord u68 6 (a.b.selected a.x) := word_set (validReg _ (by decide)) _
  refine ⟨u68,?_,⟨c.frame.mem p68.frame rfl,c.view,c.spill,
      ((c.sp.regKeep (by decide)).regKeep (by decide)),
      ((c.state.regKeep (by decide)).regKeep (by decide)),
      ((c.request.regKeep (by decide)).regKeep (by decide)),
      ((c.conn.regKeep (by decide)).regKeep (by decide))⟩,?_,v68,
      ((savedFlags.regKeep (by decide)).regKeep (by decide))⟩
  · have run := (r66.1.append r67.1)
    simp only [observe,e.width,reg2 c.sp,List.cons_append,List.nil_append] at run
    unfold selectSpaceLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p68.pc

end Quic.RecordSent.RISCV64
