import Proofs.QuicOnResetStreamRISCV64Call

noncomputable section
namespace Quic.OnResetStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnResetStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Looking (a : Invocation) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) (original a)
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (a.b.childSP .linuxRV)
  state : HasWord s 9 a.b.state
  output : HasWord s 18 a.b.output
  inputAddr : HasWord s 19 a.b.request
  pc : s.regs.get? .PC = some a.b.peer.entry
  link : s.regs.get? .x1 = some a.b.peer.ret
  arg : HasWord s 10 a.b.state
  req : HasWord s 11 a.b.request
  dest : HasWord s 12 a.b.output
  initialized : ∀ j, j ≠ .PC → j ≠ .nextPC → j ≠ .x1 → j ≠ .x2 → j ≠ .x9 →
    j ≠ .x18 → j ≠ .x19 → s.regs.get? j = a.initial.regs.get? j

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 30, 2, []⟩,
   ⟨p.entry + 32, 4, []⟩,
   ⟨p.entry + 34, 4, []⟩]

theorem issue (e : Loaded load a) (c : Pushed a s 13 28) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a t := by
  obtain ⟨view,spill⟩ := c.saving.done
  have state : HasWord s 10 a.b.state :=
    (c.kept .x10 (by decide) (by decide) (by decide)).trans e.state
  have output : HasWord s 12 a.b.output :=
    (c.kept .x12 (by decide) (by decide) (by decide)).trans e.output
  have request : HasWord s 11 a.b.request :=
    (c.kept .x11 (by decide) (by decide) (by decide)).trans e.request
  have p14 : At (a := a) load s 28 := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have r14 := one_add e p14 (by decide) (lhs := 0) (rhs := 10) (dst := 9)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl state rfl
  dsimp only at r14
  rw [BitVec.zero_add] at r14
  let u15 := regStep load.actualEntry 28 s 9 (a.b.state)
  have p15 : At (a := a) load u15 30 := r14.2
  have v15 : HasWord u15 9 (a.b.state) := word_set (validReg _ (by decide)) _
  have r15 := one_add e p15 (by decide) (lhs := 0) (rhs := 12) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl (output.regKeep (by decide)) rfl
  dsimp only at r15
  rw [BitVec.zero_add] at r15
  let u16 := regStep load.actualEntry 30 u15 18 (a.b.output)
  have p16 : At (a := a) load u16 32 := r15.2
  have v16 : HasWord u16 18 (a.b.output) := word_set (validReg _ (by decide)) _
  have r16 := one_add e p16 (by decide) (lhs := 0) (rhs := 11) (dst := 19)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl ((request.regKeep (by decide)).regKeep (by decide)) rfl
  dsimp only at r16
  rw [BitVec.zero_add] at r16
  let u17 := regStep load.actualEntry 32 u16 19 (a.b.request)
  have p17 : At (a := a) load u17 34 := r16.2
  have v17 : HasWord u17 19 (a.b.request) := word_set (validReg _ (by decide)) _
  obtain ⟨run,atDest,frame,link⟩ := one_call e p17 (by decide) rfl (-882) rfl _
    (peer_target e) (peer_aligned e)
  let t := callStep load.actualEntry 34 a.b.peer.entry u17
  have sp : HasWord t 2 (frameBase (buffers a)) := (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  rw [child_stack a] at sp
  refine ⟨t,?_,c.frame.mem frame rfl,view,spill,sp,
    ((v15.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(v16.regKeep (by decide)).callKeep (by decide),v17.callKeep (by decide),
    atDest,?_,(((state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (((request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(((output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),?_⟩
  · have path := ((r14.1.append r15.1).append r16.1).append run
    simp only [observe,e.width,List.cons_append,List.nil_append] at path
    unfold issueLog
    rw [e.entry]
    exact path
  · rw [e.located.resume]; exact link
  · intro j pc nxt r1 sp x9 x18 x19
    simp only [t,callStep,u17,u16,u15,regStep,stage,xreg,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ nxt,read_put_other _ _ _ _ r1,read_put_other _ _ _ _ x9,
      read_put_other _ _ _ _ x18,read_put_other _ _ _ _ x19]
    exact c.kept _ pc nxt sp

end Quic.OnResetStream.RISCV64
