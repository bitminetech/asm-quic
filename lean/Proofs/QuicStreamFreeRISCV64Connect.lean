import Proofs.QuicStreamFreeRISCV64Held
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure AtConn (a : Invocation) (s : RAMMachine) : Prop extends Held a (original a) s where
  pc : s.regs.get? .PC = some a.calls.conn.actualEntry
  link : s.regs.get? .x1 = some (a.calls.conn.actualCall + 4)
  stack : HasWord s 2 (frameBase (buffers a))
  table : HasWord s 10 (ptr (buffers a) 912)
  owner : HasWord s 11 (ptr (buffers a) (a.input.layout.stream + 8))
  out : HasWord s 12 (outputCell (buffers a))

theorem conn_site (e : Loaded load a) :
    a.calls.conn.actualCall = (buffers a).entry + BitVec.ofNat 64 44 := by
  rw [e.link.connPC e.incoming.1]
  have eq : (buffers a).entry = load.actualEntry := congrArg (·.actualEntry) e.caller
  rw [eq]
  rfl

theorem connect (e : Loaded load a) (c : Pushed a s 13 28) :
    ∃ t, Runs a ((openLog (buffers a)).drop 14) s t ∧ AtConn a t := by
  have p14 : At (a := a) load s 28 := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have state : HasWord s 10 (buffers a).state := by
    change s.regs.get? .x10 = some (reg a.initial .x10)
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e _ (by decide)
  have arg : HasWord s 11 (buffers a).offset := by
    change s.regs.get? .x11 = some (reg a.initial .x11)
    rw [c.kept _ (by decide) (by decide) (by decide)]
    exact initial_reg e _ (by decide)
  have r14 := one_add e p14 (by decide) (lhs := 0) (rhs := 10) (dst := 25)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) 0#64 _ rfl state rfl
  dsimp only at r14
  rw [BitVec.zero_add] at r14
  let u15 := regStep load.actualEntry 28 s 25 (buffers a).state
  have p15 : At (a := a) load u15 30 := r14.2
  have a15 : HasWord u15 11 (buffers a).offset := arg.regKeep (by decide)
  have st15 : HasWord u15 25 (buffers a).state := word_set (validReg _ (by decide)) _
  have r15 := one_load8 e p15 (by decide) (src := 11) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ a15 0 rfl
    (buffers a).offset (by change _ + 0#64 = _; rw [BitVec.add_zero])
    ⟨.inr rfl,e.geometry.aligned.2,.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r15
  rw [offset_input (s := u15) e (c.frame.mem p15.frame rfl)] at r15
  let u16 := regStep load.actualEntry 30 u15 11 (BitVec.ofNat 64 a.input.layout.stream)
  have p16 : At (a := a) load u16 32 := r15.2
  have a16 : HasWord u16 11 (BitVec.ofNat 64 a.input.layout.stream) := word_set (validReg _ (by decide)) _
  have st16 : HasWord u16 25 (buffers a).state := st15.regKeep (by decide)
  have r16 := one_add e p16 (by decide) (lhs := 11) (rhs := 25) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ a16 st16 rfl
  dsimp only at r16
  rw [BitVec.add_comm (BitVec.ofNat 64 a.input.layout.stream)] at r16
  let u17 := regStep load.actualEntry 32 u16 11 (ptr (buffers a) a.input.layout.stream)
  have p17 : At (a := a) load u17 34 := r16.2
  have a17 : HasWord u17 11 (ptr (buffers a) a.input.layout.stream) := word_set (validReg _ (by decide)) _
  have r17 := one_add e p17 (by decide) (lhs := 0) (rhs := 11) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) 0#64 _ rfl a17 rfl
  dsimp only at r17
  rw [BitVec.zero_add] at r17
  let u18 := regStep load.actualEntry 34 u17 18 (ptr (buffers a) a.input.layout.stream)
  have p18 : At (a := a) load u18 36 := r17.2
  have sl18 : HasWord u18 18 (ptr (buffers a) a.input.layout.stream) := word_set (validReg _ (by decide)) _
  have a18 : HasWord u18 11 (ptr (buffers a) a.input.layout.stream) := a17.regKeep (by decide)
  have r18 := one_addi e p18 (by decide) (src := 11) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ a18 8 rfl
  let u19 := regStep load.actualEntry 36 u18 11 (ptr (buffers a) (a.input.layout.stream + 8))
  have same : ptr (buffers a) a.input.layout.stream + sign_extend (m := 64) (8 : BitVec 12) =
      ptr (buffers a) (a.input.layout.stream + 8) := ptr_add _ _ 8
  rw [same] at r18
  have p19 : At (a := a) load u19 38 := r18.2
  have o19 : HasWord u19 11 (ptr (buffers a) (a.input.layout.stream+8)) := word_set (validReg _ (by decide)) _
  have b19 : HasWord u19 25 (buffers a).state := (((st16.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have r19 := one_addi e p19 (by decide) (src := 25) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ b19 912 rfl
  let u20 := regStep load.actualEntry 38 u19 10 (ptr (buffers a) 912)
  have p20 : At (a := a) load u20 42 := r19.2
  have t20 : HasWord u20 10 (ptr (buffers a) 912) := word_set (validReg _ (by decide)) _
  have sp20 : HasWord u20 2 (frameBase (buffers a)) := ((((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have r20 := one_addi e p20 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp20 120 rfl
  let u21 := regStep load.actualEntry 42 u20 12 (outputCell (buffers a))
  have p21 : At (a := a) load u21 44 := r20.2
  have out : HasWord u21 12 (outputCell (buffers a)) := word_set (validReg _ (by decide)) _
  obtain ⟨r21,pc,frame,link⟩ := one_call e p21 (by decide) rfl (-37724) rfl _ (conn_target e) e.connAligned
  let t := callStep load.actualEntry 44 (buffers a).connEntry u21
  obtain ⟨view,spill⟩ := c.saving.done
  have ctl : Held a (original a) t :=
    ⟨c.frame.mem frame rfl,view,spill,((b19.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
      (((sl18.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)⟩
  refine ⟨t,?_,ctl,pc,?_,(sp20.regKeep (by decide)).callKeep (by decide),
    (t20.regKeep (by decide)).callKeep (by decide),((o19.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),out.callKeep (by decide)⟩
  · have run := (((((((r14.1.append r15.1).append r16.1).append r17.1).append r18.1).append r19.1).append r20.1)).append r21
    have input : reg u15 .x11 = (buffers a).offset := by
      change u15.regs.get? .x11 = some (buffers a).offset at a15
      simp [reg,a15]
    simp only [observe,e.width,input,List.cons_append,List.nil_append] at run
    unfold openLog
    rw [e.entry]
    exact run
  · rw [conn_site e,BitVec.add_assoc]
    exact link

end Quic.StreamFree.RISCV64
