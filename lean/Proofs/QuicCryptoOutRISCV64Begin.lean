import Proofs.QuicCryptoOutRISCV64Push
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def beginLog (p : Buffers) : List Event :=
  [⟨p.entry + 22, 2, []⟩,
   ⟨p.entry + 24, 4, []⟩,
   ⟨p.entry + 26, 4, [(.read, p.args,8)]⟩,
   ⟨p.entry + 30, 2, []⟩,
   ⟨p.entry + 32, 4, [(.read, p.args+8,8)]⟩,
   ⟨p.entry + 36, 4, []⟩,
   ⟨p.entry + 38, 4, [(.read, p.args+16,8)]⟩]

structure Base (a : Invocation) (s : RAMMachine) (pc : Nat) : Prop where
  here : At (a := a) a.caller s pc
  sp : HasWord s 2 (frameBase a.b)
  bank : Spill (saveBase a.b) (saved a) (bytes a s)
  framed : Framed a s

structure Ready (a : Invocation) (s : RAMMachine) (pc : Nat) : Prop extends Base a s pc where
  view : View a.b (bytes a s) (original a)
  state : HasWord s 9 (a.b.state)
  msg : HasWord s 20 (a.b.msg)
  slot : HasWord s 19 (a.b.state + BitVec.ofNat 64 a.x.request.slot)
  tls : HasWord s 18 (a.b.state + BitVec.ofNat 64 a.x.request.transcript)
  count : HasWord s 21 (BitVec.ofNat 64 a.x.request.count)

theorem beginPath (e : Loaded load a) (c : Pushed a s 10 22) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Ready a t 42 := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes a s) := c.saving
  obtain ⟨seen,bank⟩ := h.done
  obtain ⟨_,w0,w1,w2⟩ := seen.inputs e.geometry e.input
  have arg0 : HasWord s 10 a.b.state := (c.kept .x10 (by decide) (by decide) (by decide)).trans e.state
  have arg1 : HasWord s 11 a.b.msg := (c.kept .x11 (by decide) (by decide) (by decide)).trans e.msg
  have arg2 : HasWord s 12 a.b.args := (c.kept .x12 (by decide) (by decide) (by decide)).trans e.args
  have p11 : At (a := a) load s 22 := ⟨by rw [←e.entry];exact c.pc,c.frame.1⟩
  have rhs11 : HasWord s 10 (a.b.state) := arg0
  obtain ⟨r11,p12⟩ := one_add e p11 (by decide) (lhs := 0) (rhs := 10) (dst := 9)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs11 rfl
  rw [show (0 : Address) + (a.b.state) = a.b.state from BitVec.zero_add _] at r11 p12
  let u12 := regStep load.actualEntry 22 s 9 (a.b.state)
  change At (a := a) load u12 24 at p12
  have rhs12 : HasWord u12 11 (a.b.msg) := (arg1).regKeep (by decide)
  obtain ⟨r12,p13⟩ := one_add e p12 (by decide) (lhs := 0) (rhs := 11) (dst := 20)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs12 rfl
  rw [show (0 : Address) + (a.b.msg) = a.b.msg from BitVec.zero_add _] at r12 p13
  let u13 := regStep load.actualEntry 24 u12 20 (a.b.msg)
  change At (a := a) load u13 26 at p13
  have x13 : HasWord u13 12 (a.b.args) := ((arg2).regKeep (by decide)).regKeep (by decide)
  have val13 : mappedBytes (mapping a u13) (a.b.args) 8 = (BitVec.ofNat 64 a.x.request.slot) :=
    (mappedWord (m := bytes a s) w0.fit rfl).trans w0.value
  obtain ⟨r13,p14⟩ := one_load8 e p13 (by decide) (src := 12) (dst := 19)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x13 0 rfl
    (a.b.args) (BitVec.add_zero _) ⟨by decide,w0.align,w0.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val13] at r13 p14
  have see13 : reg u13 .x12 = a.b.args := by
    have val : u13.regs.get? .x12 = some (a.b.args) := x13
    simp [reg,val]
  let u14 := regStep load.actualEntry 26 u13 19 (BitVec.ofNat 64 a.x.request.slot)
  change At (a := a) load u14 30 at p14
  have lhs14 : HasWord u14 19 (BitVec.ofNat 64 a.x.request.slot) := word_set (n := 19) (validReg _ (by decide)) _
  have rhs14 : HasWord u14 9 (a.b.state) := ((word_set (n := 9) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r14,p15⟩ := one_add e p14 (by decide) (lhs := 19) (rhs := 9) (dst := 19)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs14 rhs14 rfl
  let u15 := regStep load.actualEntry 30 u14 19 (BitVec.ofNat 64 a.x.request.slot + a.b.state)
  change At (a := a) load u15 32 at p15
  have x15 : HasWord u15 12 (a.b.args) := ((((arg2).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val15 : mappedBytes (mapping a u15) (a.b.args+8) 8 = (BitVec.ofNat 64 a.x.request.transcript) :=
    (mappedWord (m := bytes a s) w1.fit rfl).trans w1.value
  obtain ⟨r15,p16⟩ := one_load8 e p15 (by decide) (src := 12) (dst := 18)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x15 8 rfl
    (a.b.args+8) rfl ⟨by decide,w1.align,w1.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val15] at r15 p16
  have see15 : reg u15 .x12 = a.b.args := by
    have val : u15.regs.get? .x12 = some (a.b.args) := x15
    simp [reg,val]
  let u16 := regStep load.actualEntry 32 u15 18 (BitVec.ofNat 64 a.x.request.transcript)
  change At (a := a) load u16 36 at p16
  have lhs16 : HasWord u16 18 (BitVec.ofNat 64 a.x.request.transcript) := word_set (n := 18) (validReg _ (by decide)) _
  have rhs16 : HasWord u16 9 (a.b.state) := ((((word_set (n := 9) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r16,p17⟩ := one_add e p16 (by decide) (lhs := 18) (rhs := 9) (dst := 18)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs16 rhs16 rfl
  let u17 := regStep load.actualEntry 36 u16 18 (BitVec.ofNat 64 a.x.request.transcript + a.b.state)
  change At (a := a) load u17 38 at p17
  have x17 : HasWord u17 12 (a.b.args) := ((((((arg2).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val17 : mappedBytes (mapping a u17) (a.b.args+16) 8 = (BitVec.ofNat 64 a.x.request.count) :=
    (mappedWord (m := bytes a s) w2.fit rfl).trans w2.value
  obtain ⟨r17,p18⟩ := one_load8 e p17 (by decide) (src := 12) (dst := 21)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x17 16 rfl
    (a.b.args+16) rfl ⟨by decide,w2.align,w2.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val17] at r17 p18
  have see17 : reg u17 .x12 = a.b.args := by
    have val : u17.regs.get? .x12 = some (a.b.args) := x17
    simp [reg,val]
  let u18 := regStep load.actualEntry 38 u17 21 (BitVec.ofNat 64 a.x.request.count)
  change At (a := a) load u18 42 at p18
  have run := r11.append (r12.append (r13.append (r14.append (r15.append (r16.append (r17))))))
  simp only [observe,e.width,List.cons_append,List.nil_append,see13,see15,see17] at run
  refine ⟨u18,?_,⟨?_,(((((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),bank,c.frame.mem p18.frame rfl⟩,seen,?_,?_,?_,?_,?_⟩
  · unfold beginLog
    rw [e.entry];exact run
  · rw [e.caller];exact p18
  · exact ((((((word_set (n := 9) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((word_set (n := 20) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · rw [BitVec.add_comm];exact (((word_set (n := 19) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · rw [BitVec.add_comm];exact (word_set (n := 18) (validReg _ (by decide)) _).regKeep (by decide)
  · exact word_set (n := 21) (validReg _ (by decide)) _

end Quic.CryptoOut.RISCV64
