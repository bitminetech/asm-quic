import Proofs.QuicRecordSentSpaceDispatch
import Proofs.QuicRecordSentRISCV64Charge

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

def accountArena (a : Invocation) := placed a.b (original a) a.x.accounted

structure SpaceReady (a : Invocation) (s : RAMMachine) : Prop where
  held : Held a (accountArena a) s
  pc : s.regs.get? .PC = some a.b.space
  link : s.regs.get? .x1 = some (a.b.entry + 200)
  input : HasWord s 10 (a.b.request + 16)
  output : HasWord s 11 (a.b.locator .linuxRV)
  savedFlags : HasWord s 20 (BitVec.ofNat 64 a.x.flags)

def spaceLog (p : Buffers) : List Event :=
  [⟨p.entry + 196, 4, []⟩]

theorem enter_space (e : Loaded load a) (c : Control a (accountArena a) s)
    (savedFlags : HasWord s 20 (BitVec.ofNat 64 a.x.flags))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 196))
    (state : HasWord s 10 (a.b.request + 16))
    (output : HasWord s 11 (a.b.locator .linuxRV)) :
    ∃ t, Runs a (spaceLog a.b) s t ∧ SpaceReady a t := by
  let t := callStep load.actualEntry 196 a.b.space s
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) (by decide) rfl
    (-2116) rfl _ (space_target e) (space_aligned e)
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,c.sp.callKeep (by decide),
    c.state.callKeep (by decide),c.request.callKeep (by decide),c.conn.callKeep (by decide)⟩,
    dest,link,state.callKeep (by decide),output.callKeep (by decide),savedFlags.callKeep (by decide)⟩
  simp only [observe,e.width] at run
  rw [spaceLog,e.located.entry]
  exact run

def spaceSetupLog (p : Buffers) : List Event :=
  [⟨p.entry + 190, 4, []⟩,
   ⟨p.entry + 194, 2, []⟩]

theorem spaceSetup (e : Loaded load a) (c : Control a (accountArena a) s)
    (savedFlags : HasWord s 20 (BitVec.ofNat 64 a.x.flags))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 190)) :
    ∃ t, Runs a (spaceSetupLog a.b) s t ∧ Control a (accountArena a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 196) ∧ HasWord t 10 (a.b.request + 16) ∧ HasWord t 11 (a.b.locator .linuxRV) ∧
      HasWord t 20 (BitVec.ofNat 64 a.x.flags) := by
  have p63 := c.atPC e (off := 190) pc
  have r63 := one_addi e p63 (by decide) (src := 18) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.request 16 rfl
  let u64 := regStep load.actualEntry 190 s 10 (a.b.request + 16)
  have p64 : At (a := a) load u64 194 := r63.2
  have v64 : HasWord u64 10 (a.b.request + 16) := word_set (validReg _ (by decide)) _
  have r64 := one_addi e p64 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (c.sp.regKeep (by decide)) 112 rfl
  let u65 := regStep load.actualEntry 194 u64 11 (a.b.locator .linuxRV)
  have p65 : At (a := a) load u65 196 := r64.2
  have v65 : HasWord u65 11 (a.b.locator .linuxRV) := word_set (validReg _ (by decide)) _
  refine ⟨u65,?_,⟨c.frame.mem p65.frame rfl,c.view,c.spill,
      ((c.sp.regKeep (by decide)).regKeep (by decide)),
      ((c.state.regKeep (by decide)).regKeep (by decide)),
      ((c.request.regKeep (by decide)).regKeep (by decide)),
      ((c.conn.regKeep (by decide)).regKeep (by decide))⟩,?_,(v64.regKeep (by decide)),v65,
      ((savedFlags.regKeep (by decide)).regKeep (by decide))⟩
  · have run := (r63.1.append r64.1)
    simp only [observe,e.width,pc,List.cons_append,List.nil_append] at run
    unfold spaceSetupLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p65.pc

theorem spaceRead (e : Loaded load a) (h : SpaceReady a s) :
    wordAt (bytes a s) (a.b.request + 16) = BitVec.ofNat 64 a.x.space :=
  e.input.requestRead e.geometry (r := a.x.accounted) h.held.view (d := 16) (by decide) (by decide)

end Quic.RecordSent.RISCV64
