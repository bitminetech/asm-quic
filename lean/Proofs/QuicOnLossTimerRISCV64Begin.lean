import Proofs.QuicOnLossTimerRISCV64Push
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def beginLog (p : Buffers) : List Event :=
  [⟨p.entry + 22, 2, []⟩,
   ⟨p.entry + 24, 4, [(.read, p.request,8)]⟩,
   ⟨p.entry + 26, 2, []⟩,
   ⟨p.entry + 28, 4, []⟩,
   ⟨p.entry + 30, 2, []⟩,
   ⟨p.entry + 32, 4, []⟩]

structure Base (a : Invocation) (s : RAMMachine) (pc : Nat) : Prop where
  here : At (a := a) a.caller s pc
  sp : HasWord s 2 (frameBase a.b)
  bank : Spill (saveBase a.b) (saved a) (bytes a s)
  framed : Framed a s

structure Ready (a : Invocation) (s : RAMMachine) (pc : Nat) : Prop extends Base a s pc where
  view : View a.b (bytes a s) (original a)
  state : HasWord s 22 (a.b.state)
  conn : HasWord s 9 (a.b.connection)

structure Started (a : Invocation) (s : RAMMachine) : Prop extends Ready a s 34 where
  minimum : HasWord s 19 ((-1))
  index : HasWord s 18 (0)

theorem beginPath (e : Loaded load a) (c : Pushed a s 10 22)
    (input : readLE (original a) a.b.request.toNat 8 = a.b.conn) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Started a t := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes a s) := c.saving
  obtain ⟨seen,bank⟩ := h.done
  have w := seen.request e.geometry input
  have arg0 : HasWord s 10 a.b.state := (c.kept .x10 (by decide) (by decide) (by decide)).trans e.state
  have arg1 : HasWord s 11 a.b.request := (c.kept .x11 (by decide) (by decide) (by decide)).trans e.request
  have p11 : At (a := a) load s 22 := ⟨by rw [←e.entry];exact c.pc,c.frame.1⟩
  have rhs11 : HasWord s 10 (a.b.state) := arg0
  obtain ⟨r11,p12⟩ := one_add e p11 (by decide) (lhs := 0) (rhs := 10) (dst := 22)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs11 rfl
  rw [show (0 : Address) + (a.b.state) = a.b.state from BitVec.zero_add _] at r11 p12
  let u12 := regStep load.actualEntry 22 s 22 (a.b.state)
  change At (a := a) load u12 24 at p12
  have x12 : HasWord u12 11 (a.b.request) := (arg1).regKeep (by decide)
  have val12 : mappedBytes (mapping a u12) (a.b.request) 8 = (BitVec.ofNat 64 a.b.conn) :=
    (mappedWord (m := bytes a s) w.fit rfl).trans w.value
  obtain ⟨r12,p13⟩ := one_load8 e p12 (by decide) (src := 11) (dst := 9)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x12 0 rfl
    (a.b.request) (BitVec.add_zero _) ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val12] at r12 p13
  have see12 : reg u12 .x11 = a.b.request := by
    have val : u12.regs.get? .x11 = some (a.b.request) := x12
    simp [reg,val]
  let u13 := regStep load.actualEntry 24 u12 9 (BitVec.ofNat 64 a.b.conn)
  change At (a := a) load u13 26 at p13
  have lhs13 : HasWord u13 9 (BitVec.ofNat 64 a.b.conn) := word_set (n := 9) (validReg _ (by decide)) _
  have rhs13 : HasWord u13 22 (a.b.state) := (word_set (n := 22) (validReg _ (by decide)) _).regKeep (by decide)
  obtain ⟨r13,p14⟩ := one_add e p13 (by decide) (lhs := 9) (rhs := 22) (dst := 9)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs13 rhs13 rfl
  let u14 := regStep load.actualEntry 26 u13 9 (BitVec.ofNat 64 a.b.conn + a.b.state)
  change At (a := a) load u14 28 at p14
  obtain ⟨r14,p15⟩ := one_addi e p14 (by decide) (src := 0) (dst := 19)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u15 := regStep load.actualEntry 28 u14 19 (-1)
  change At (a := a) load u15 30 at p15
  obtain ⟨r15,p16⟩ := one_addi e p15 (by decide) (src := 0) (dst := 20)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (0) rfl
  let u16 := regStep load.actualEntry 30 u15 20 (0)
  change At (a := a) load u16 32 at p16
  obtain ⟨r16,p17⟩ := one_addi e p16 (by decide) (src := 0) (dst := 18)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (0) rfl
  let u17 := regStep load.actualEntry 32 u16 18 (0)
  change At (a := a) load u17 34 at p17
  have run := r11.append (r12.append (r13.append (r14.append (r15.append (r16)))))
  simp only [observe,e.width,List.cons_append,List.nil_append,see12] at run
  refine ⟨u17,?_,⟨⟨⟨?_,((((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),bank,c.frame.mem p17.frame rfl⟩,seen,?_,?_⟩,?_,?_⟩⟩
  · unfold beginLog
    rw [e.entry];exact run
  · rw [e.caller];exact p17
  · exact (((((word_set (n := 22) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · unfold Buffers.connection
    rw [BitVec.add_comm]
    exact (((word_set (n := 9) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((word_set (n := 19) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · exact word_set (n := 18) (validReg _ (by decide)) _

end Quic.OnLossTimer.RISCV64
