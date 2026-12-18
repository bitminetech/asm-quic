import Proofs.QuicOnMaxStreamDataRISCV64Call

noncomputable section
namespace Quic.OnMaxStreamData.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnMaxStreamData.Registered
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
  maximum : HasWord s 19 (BitVec.ofNat 64 a.input.maximum.val)
  pc : s.regs.get? .PC = some a.b.peer.entry
  link : s.regs.get? .x1 = some a.b.peer.ret
  arg : HasWord s 10 a.b.state
  req : HasWord s 11 a.b.request
  dest : HasWord s 12 a.b.output
  initialized : ∀ j, j ≠ .PC → j ≠ .nextPC → j ≠ .x1 → j ≠ .x2 → j ≠ .x9 →
    j ≠ .x18 → j ≠ .x19 → s.regs.get? j = a.initial.regs.get? j

def issueLog (p : Buffers) : List Event :=
  [⟨p.entry + 22, 2, []⟩,
   ⟨p.entry + 24, 4, []⟩,
   ⟨p.entry + 26, 4, [(.read,p.request + 16,8)]⟩,
   ⟨p.entry + 30, 4, []⟩]

theorem issue (e : Loaded load a) (c : Pushed a s 10 22) :
    ∃ t, Runs a (issueLog (buffers a)) s t ∧ Looking a t := by
  obtain ⟨view,spill⟩ := c.saving.done
  have fit := subvalid e.geometry.event e.geometry.maximum.1
  have state : HasWord s 10 a.b.state :=
    (c.kept .x10 (by decide) (by decide) (by decide)).trans e.state
  have output : HasWord s 12 a.b.output :=
    (c.kept .x12 (by decide) (by decide) (by decide)).trans e.output
  have request : HasWord s 11 a.b.request :=
    (c.kept .x11 (by decide) (by decide) (by decide)).trans e.request
  have p11 : At (a := a) load s 22 := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have r11 := one_add e p11 (by decide) (lhs := 0) (rhs := 10) (dst := 9)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl state rfl
  dsimp only at r11
  rw [BitVec.zero_add] at r11
  let u12 := regStep load.actualEntry 22 s 9 (a.b.state)
  have p12 : At (a := a) load u12 24 := r11.2
  have v12 : HasWord u12 9 (a.b.state) := word_set (validReg _ (by decide)) _
  have r12 := one_add e p12 (by decide) (lhs := 0) (rhs := 12) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl (output.regKeep (by decide)) rfl
  dsimp only at r12
  rw [BitVec.zero_add] at r12
  let u13 := regStep load.actualEntry 24 u12 18 (a.b.output)
  have p13 : At (a := a) load u13 26 := r12.2
  have v13 : HasWord u13 18 (a.b.output) := word_set (validReg _ (by decide)) _
  have align := e.geometry.maximum.2.2
  have read := view.maximum e.geometry a.input
  have r13 := one_load8 e p13 (by decide) (src := 11) (dst := 19)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ((request.regKeep (by decide)).regKeep (by decide)) 16 rfl (a.b.request + 16) rfl
    ⟨.inr (.inr rfl),align,(.inl e.geometry.maximum.1)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r13
  rw [mappedWord (a := a) (s := u13) fit (show bytes a u13 = bytes a s from rfl),read] at r13
  let u14 := regStep load.actualEntry 26 u13 19 (BitVec.ofNat 64 a.input.maximum.val)
  have p14 : At (a := a) load u14 30 := r13.2
  have v14 : HasWord u14 19 (BitVec.ofNat 64 a.input.maximum.val) := word_set (validReg _ (by decide)) _
  obtain ⟨run,atDest,frame,link⟩ := one_call e p14 (by decide) rfl (-1214) rfl _
    (peer_target e) (peer_aligned e)
  let t := callStep load.actualEntry 30 a.b.peer.entry u14
  have sp : HasWord t 2 (frameBase (buffers a)) := (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  rw [child_stack a] at sp
  refine ⟨t,?_,c.frame.mem frame rfl,view,spill,sp,
    ((v12.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(v13.regKeep (by decide)).callKeep (by decide),v14.callKeep (by decide),
    atDest,?_,(((state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (((request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(((output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),?_⟩
  · have req : reg u13 .x11 = (buffers a).request := by
      have h : u13.regs.get? .x11 = some a.b.request := ((request.regKeep (by decide)).regKeep (by decide))
      simp [reg,h,buffers]
    have path := ((r11.1.append r12.1).append r13.1).append run
    simp only [observe,e.width,req,List.cons_append,List.nil_append] at path
    unfold issueLog
    rw [e.entry]
    exact path
  · rw [e.located.resume]; exact link
  · intro j pc nxt r1 sp x9 x18 x19
    simp only [t,callStep,u14,u13,u12,regStep,stage,xreg,read_put_other _ _ _ _ pc,
      read_put_other _ _ _ _ nxt,read_put_other _ _ _ _ r1,read_put_other _ _ _ _ x9,
      read_put_other _ _ _ _ x18,read_put_other _ _ _ _ x19]
    exact c.kept _ pc nxt sp

end Quic.OnMaxStreamData.RISCV64
