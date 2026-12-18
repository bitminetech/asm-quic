import Proofs.QuicRecordSentRISCV64TimeSpace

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

def sentArena (a : Invocation) := placed a.b (original a) a.x.sent

structure TimerReady (a : Invocation) (s : RAMMachine) : Prop where
  held : Held a (sentArena a) s
  pc : s.regs.get? .PC = some a.b.timer
  link : s.regs.get? .x1 = some (a.b.entry + 234)
  input : HasWord s 10 (a.b.conn a.x)
  output : HasWord s 11 (a.b.state + 208)
  savedFlags : HasWord s 20 (BitVec.ofNat 64 a.x.flags)

def timerLog (p : Buffers) : List Event :=
  [⟨p.entry + 230, 4, []⟩]

theorem enter_timer (e : Loaded load a) (c : Control a (sentArena a) s)
    (savedFlags : HasWord s 20 (BitVec.ofNat 64 a.x.flags))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 230))
    (state : HasWord s 10 (a.b.conn a.x))
    (output : HasWord s 11 (a.b.state + 208)) :
    ∃ t, Runs a (timerLog a.b) s t ∧ TimerReady a t := by
  let t := callStep load.actualEntry 230 a.b.timer s
  obtain ⟨run,dest,frame,link⟩ := one_call e (c.atPC e pc) (by decide) rfl
    (2858) rfl _ (timer_target e) (timer_aligned e)
  refine ⟨t,?_,⟨c.frame.mem frame rfl,c.view,c.spill,c.sp.callKeep (by decide),
    c.state.callKeep (by decide),c.request.callKeep (by decide),c.conn.callKeep (by decide)⟩,
    dest,link,state.callKeep (by decide),output.callKeep (by decide),savedFlags.callKeep (by decide)⟩
  simp only [observe,e.width] at run
  rw [timerLog,e.located.entry]
  exact run

def timerSetupLog (p : Buffers) : List Event :=
  [⟨p.entry + 224, 4, []⟩,
   ⟨p.entry + 226, 4, []⟩]

theorem timerSetup (e : Loaded load a) (c : Control a (sentArena a) s)
    (savedFlags : HasWord s 20 (BitVec.ofNat 64 a.x.flags))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 224)) :
    ∃ t, Runs a (timerSetupLog a.b) s t ∧ Control a (sentArena a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 230) ∧ HasWord t 10 (a.b.conn a.x) ∧ HasWord t 11 (a.b.state + 208) ∧
      HasWord t 20 (BitVec.ofNat 64 a.x.flags) := by
  have p73 := c.atPC e (off := 224) pc
  have r73 := one_add e p73 (by decide) (lhs := 0) (rhs := 19) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl c.conn rfl
  dsimp only at r73
  rw [BitVec.zero_add] at r73
  let u74 := regStep load.actualEntry 224 s 10 (a.b.conn a.x)
  have p74 : At (a := a) load u74 226 := r73.2
  have v74 : HasWord u74 10 (a.b.conn a.x) := word_set (validReg _ (by decide)) _
  have r74 := one_addi e p74 (by decide) (src := 9) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (c.state.regKeep (by decide)) 208 rfl
  let u75 := regStep load.actualEntry 226 u74 11 (a.b.state + 208)
  have p75 : At (a := a) load u75 230 := r74.2
  have v75 : HasWord u75 11 (a.b.state + 208) := word_set (validReg _ (by decide)) _
  refine ⟨u75,?_,⟨c.frame.mem p75.frame rfl,c.view,c.spill,
      ((c.sp.regKeep (by decide)).regKeep (by decide)),
      ((c.state.regKeep (by decide)).regKeep (by decide)),
      ((c.request.regKeep (by decide)).regKeep (by decide)),
      ((c.conn.regKeep (by decide)).regKeep (by decide))⟩,?_,(v74.regKeep (by decide)),v75,
      ((savedFlags.regKeep (by decide)).regKeep (by decide))⟩
  · have run := (r73.1.append r74.1)
    simp only [observe,e.width,pc,List.cons_append,List.nil_append] at run
    unfold timerSetupLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p75.pc

end Quic.RecordSent.RISCV64
