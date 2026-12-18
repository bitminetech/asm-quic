import Proofs.QuicOnStreamFrameRISCV64Pack

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem segment_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 164 + sign_extend (m := 64) (60 : BitVec 21) = (buffers a).segmentEntry := by
  have h := call_target e e.link.segment 224 (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.segment.symm

theorem segment_aligned (e : Loaded load a) : a.b.segmentEntry.toNat % 4 = 0 := by
  exact e.aligned (body .linuxRV a.b .segment) (List.getElem_mem _)

structure Inserting (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (a.b.childSP .linuxRV)
  pc : s.regs.get? .PC = some a.b.segmentEntry
  link : s.regs.get? .x1 = some (a.b.segmentResume .linuxRV)
  state : HasWord s 10 (a.b.state)
  args : HasWord s 11 (a.b.args .linuxRV)
  data : HasWord s 12 (a.b.data)
  output : HasWord s 13 (a.b.output)
  savedState : HasWord s 9 a.b.state
  savedOutput : HasWord s 20 a.b.output
  savedPayload : HasWord s 19 a.b.data
  savedInputAddr : HasWord s 18 a.b.request
  savedOffset : HasWord s 21 (first a.input)
  savedStop : HasWord s 22 (Registered.stop a.input)
  savedSlot : HasWord s 23 (selected a.input)
  savedPtr : HasWord s 24 (pointer a.input)
  slot : wordAt (bytes a s) (a.b.output+8) = selected a.input
  packed : Packed a.input .linuxRV (bytes a s)

def segmentCallLog (p : Buffers) : List Event :=
  [⟨p.entry + 156, 4, []⟩,
   ⟨p.entry + 158, 2, []⟩,
   ⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 162, 2, []⟩,
   ⟨p.entry + 164, 4, []⟩]

theorem segmentCall {m : Bytes} (e : Loaded load a) (k : PackedState a m s) :
    ∃ t, Runs a (segmentCallLog (buffers a)) s t ∧ Inserting a m t := by
  have c := k.base
  have p54 := c.atPC e (off := 156) k.pc
  have rhs54 : HasWord s 9 (a.b.state) := k.state
  obtain ⟨r54,p55⟩ := one_add e p54 (by decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs54 rfl
  rw [show (0 : Address) + (a.b.state) = a.b.state from BitVec.zero_add _] at r54 p55
  let u55 := regStep load.actualEntry 156 s 10 (a.b.state)
  change At (a := a) load u55 158 at p55
  have lhs55 : HasWord u55 2 (frameBase (buffers a)) := (c.sp).regKeep (by decide)
  obtain ⟨r55,p56⟩ := one_addi e p55 (by decide) (src := 2) (dst := 11) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs55 112 rfl
  let u56 := regStep load.actualEntry 158 u55 11 (frameBase (buffers a) + 112)
  change At (a := a) load u56 160 at p56
  have rhs56 : HasWord u56 19 (a.b.data) := ((k.payload).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r56,p57⟩ := one_add e p56 (by decide) (lhs := 0) (rhs := 19) (dst := 12)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs56 rfl
  rw [show (0 : Address) + (a.b.data) = a.b.data from BitVec.zero_add _] at r56 p57
  let u57 := regStep load.actualEntry 160 u56 12 (a.b.data)
  change At (a := a) load u57 162 at p57
  have rhs57 : HasWord u57 20 (a.b.output) := (((k.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r57,p58⟩ := one_add e p57 (by decide) (lhs := 0) (rhs := 20) (dst := 13)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs57 rfl
  rw [show (0 : Address) + (a.b.output) = a.b.output from BitVec.zero_add _] at r57 p58
  let u58 := regStep load.actualEntry 162 u57 13 (a.b.output)
  change At (a := a) load u58 164 at p58
  obtain ⟨run,atDest,frame,link⟩ := one_call e p58 (by decide) rfl 60 rfl _
    (segment_target e) (segment_aligned e)
  let t := callStep load.actualEntry 164 a.b.segmentEntry u58
  have sp : HasWord t 2 (frameBase (buffers a)) := (((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  rw [child_stack a] at sp
  refine ⟨t,?_,c.frame.mem frame rfl,c.view,c.spill,sp,atDest,link,
    ((((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(((word_set (n := 11) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),((word_set (n := 12) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide),(word_set (n := 13) (validReg _ (by decide)) _).callKeep (by decide),
    (((((k.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (((((k.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (((((k.payload).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (((((k.savedInputAddr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (((((k.savedOffset).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (((((k.savedStop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (((((k.savedSlot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (((((k.savedPtr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),k.slot,k.args⟩
  have path := r54.append (r55.append (r56.append (r57.append (run))))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  unfold segmentCallLog
  rw [e.entry]
  exact path

end Quic.OnStreamFrame.RISCV64
