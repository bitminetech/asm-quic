import Proofs.QuicStreamNewRISCV64Call

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def allocLog (p : Buffers) : List Event :=
  [⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 54, 2, []⟩,
   ⟨p.entry + 56, 4, []⟩]

structure AllocCall (a : Invocation) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) (original a)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 ((buffers a).stackBase .linuxRV)
  state : HasWord s 25 (buffers a).state
  pc : s.regs.get? .PC = some (buffers a).allocEntry
  req : HasWord s 8 ((buffers a).offset)
  base : HasWord s 20 (ptr (buffers a) a.input.layout.base.table)
  a0 : HasWord s 10 (ptr (buffers a) a.input.layout.base.table)
  a1 : HasWord s 11 ((buffers a).state + 936)
  a2 : HasWord s 12 (inputCell (buffers a))
  a3 : HasWord s 13 (outputCell (buffers a))
  link : s.regs.get? .x1 = some (resume .linuxRV (buffers a) (allocOff .linuxRV))
  stride : wordAt (bytes a s) (inputCell (buffers a)) = 352#64

theorem call_alloc (e : Loaded load a) (h : Staged a (original a) s 52 352#64)
    (req : HasWord s 8 ((buffers a).offset))
    (base : HasWord s 20 (ptr (buffers a) a.input.layout.base.table))
    (a0 : HasWord s 10 (ptr (buffers a) a.input.layout.base.table))
    (a1 : HasWord s 11 ((buffers a).state + 936)) :
    ∃ t, Runs a (allocLog (buffers a)) s t ∧ AllocCall a t := by
  let c := h.control
  have p22 : At (a := a) load s 52 := c.atPC e h.pc
  have r22 := one_addi e p22 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.sp 112 rfl
  let u23 := regStep load.actualEntry 52 s 12 (inputCell (buffers a))
  have p23 : At (a := a) load u23 54 := r22.2
  have v23 : HasWord u23 12 (inputCell (buffers a)) := word_set (validReg _ (by decide)) _
  have sp23 : HasWord u23 2 (frameBase (buffers a)) := c.sp.regKeep (by decide)
  have r23 := one_addi e p23 (by decide) (src := 2) (dst := 13)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp23 120 rfl
  let u24 := regStep load.actualEntry 54 u23 13 (outputCell (buffers a))
  have p24 : At (a := a) load u24 56 := r23.2
  have v24 : HasWord u24 13 (outputCell (buffers a)) := word_set (validReg _ (by decide)) _
  obtain ⟨r24,dest,f,lr⟩ := one_call e p24 (by decide) rfl (-37864) rfl _ (alloc_target e) e.codeAligned.2
  let u := callStep load.actualEntry 56 (buffers a).allocEntry u24
  have path := (r22.1.append r23.1).append r24
  refine ⟨u,?_,⟨c.frame.mem f rfl,c.view,c.spill,
    (sp23.regKeep (by decide)).callKeep (by decide),((c.state.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),dest,
    ((req.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((base.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((a0.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((a1.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (v23.regKeep (by decide)).callKeep (by decide),v24.callKeep (by decide),lr,h.arg⟩⟩
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  rw [allocLog,e.entry]
  exact path

end Quic.StreamNew.RISCV64
