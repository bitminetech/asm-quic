import Proofs.QuicPeerStreamRISCV64Finish

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def badStateLog (p : Buffers) : List Event :=
  [⟨p.entry + 106, 2, []⟩,
   ⟨p.entry + 108, 4, []⟩]

theorem badState (e : Loaded load a) (c : Epilogue a (original a) s)
    (out : HasWord s 21 (a.b.output)) (pc : s.regs.get? .PC = some (address (buffers a).entry 106)) (zero : HasWord s 13 (0)) :
    ∃ t, Runs a (badStateLog (buffers a)) s t ∧ Publish a (original a) t 5 0 := by
  have p40 := c.atPC e (off := 106) pc
  have r40 := one_addi e p40 (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl 5 rfl
  let u41 := regStep load.actualEntry 106 s 10 (5)
  have p41 : At (a := a) load u41 108 := r40.2
  have v41 : HasWord u41 10 (5) := word_set (validReg _ (by decide)) _
  have r41 := one_jal e p41 (by decide) (dest := 186)
    78 rfl (pc_relative _ _ rfl) (by decide)
  let t := jumpStep load.actualEntry 108 u41 (address load.actualEntry 186)
  have p : At (a := a) load t 186 := r41.2
  refine ⟨t,?_,⟨⟨c.frame.mem p.frame rfl,c.view,c.spill,
    jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide)⟩,
    jump_keeps (out.regKeep (by decide)) (by decide) (by decide),?_,
    jump_keeps v41 (by decide) (by decide),
    jump_keeps (zero.regKeep (by decide)) (by decide) (by decide)⟩⟩
  · have run := r40.1.append r41.1
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold badStateLog
    rw [e.entry]; exact run
  · rw [e.entry]; exact p.pc

def badStreamLog (p : Buffers) : List Event :=
  [⟨p.entry + 110, 2, []⟩,
   ⟨p.entry + 112, 4, []⟩]

theorem badStream (e : Loaded load a) (c : Epilogue a (original a) s)
    (out : HasWord s 21 (a.b.output)) (pc : s.regs.get? .PC = some (address (buffers a).entry 110)) (zero : HasWord s 13 (0)) :
    ∃ t, Runs a (badStreamLog (buffers a)) s t ∧ Publish a (original a) t 4 0 := by
  have p42 := c.atPC e (off := 110) pc
  have r42 := one_addi e p42 (by decide) (src := 0) (dst := 10)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl 4 rfl
  let u43 := regStep load.actualEntry 110 s 10 (4)
  have p43 : At (a := a) load u43 112 := r42.2
  have v43 : HasWord u43 10 (4) := word_set (validReg _ (by decide)) _
  have r43 := one_jal e p43 (by decide) (dest := 186)
    74 rfl (pc_relative _ _ rfl) (by decide)
  let t := jumpStep load.actualEntry 112 u43 (address load.actualEntry 186)
  have p : At (a := a) load t 186 := r43.2
  refine ⟨t,?_,⟨⟨c.frame.mem p.frame rfl,c.view,c.spill,
    jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide)⟩,
    jump_keeps (out.regKeep (by decide)) (by decide) (by decide),?_,
    jump_keeps v43 (by decide) (by decide),
    jump_keeps (zero.regKeep (by decide)) (by decide) (by decide)⟩⟩
  · have run := r42.1.append r43.1
    simp only [observe,e.width,List.cons_append,List.nil_append] at run
    unfold badStreamLog
    rw [e.entry]; exact run
  · rw [e.entry]; exact p.pc


end Quic.PeerStream.RISCV64
