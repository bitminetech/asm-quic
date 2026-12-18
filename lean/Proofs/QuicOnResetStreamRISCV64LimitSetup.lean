import Proofs.QuicOnResetStreamRISCV64Guard
import Proofs.QuicOnResetStreamLimitWords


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

theorem limit_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 78 + sign_extend (m := 64) (-670 : BitVec 21) = (buffers a).limitsEntry := by
  have h := call_target e e.link.limits (-592) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.limits.symm

theorem limit_aligned (e : Loaded load a) : a.b.limitsEntry.toNat % 4 = 0 := by
  exact e.aligned (body .linuxRV a.b .limits) (List.getElem_mem _)

theorem Framed.requestSame (e : Loaded load a) (f : Framed a s) :
    InputSame a.b (bytes a s) (original a) :=
  fun v h => f.2 v (e.geometry.eventProtected h)

structure Limiting (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (a.b.childSP .linuxRV)
  state : HasWord s 9 a.b.state
  output : HasWord s 18 a.b.output
  inputAddr : HasWord s 19 a.b.request
  pc : s.regs.get? .PC = some a.b.limitsEntry
  link : s.regs.get? .x1 = some (a.b.limitsResume .linuxRV)
  slot : HasWord s 10 (pointer a.input)
  owner : HasWord s 11 (connection a.input)
  receive : HasWord s 12 (a.b.request + 24)
  dest : HasWord s 13 (a.b.output)
  ptr : HasWord s 20 (pointer a.input)
  connAddr : HasWord s 21 (connection a.input)
  offsetWord : wordAt (bytes a s) (a.b.output+8) = wordAt m (a.b.output+8)

def prepareLog (p : Buffers) : List Event :=
  [⟨p.entry + 60, 4, [(.read,p.request,8)]⟩,
   ⟨p.entry + 64, 4, []⟩,
   ⟨p.entry + 68, 4, []⟩,
   ⟨p.entry + 70, 2, []⟩,
   ⟨p.entry + 72, 4, []⟩,
   ⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 78, 4, []⟩]

theorem prepare (e : Loaded load a) (k : Guarded a s 60) :
    ∃ t, Runs a (prepareLog (buffers a)) s t ∧ Limiting a (bytes a s) t := by
  have c := k.base
  have pc := k.pc
  have g := e.geometry
  have fit := subvalid g.event g.requestWords.1
  have read := (Framed.requestSame e c.frame).connWord a.input g
  have p24 := c.atPC e pc
  have r24 := one_load8 e p24 (by decide) (src := 19) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ k.inputAddr 0 rfl a.b.request
    (show a.b.request + 0#64 = a.b.request from BitVec.add_zero _)
    ⟨.inr (.inr rfl),g.requestAlign,.inl g.requestWords.1⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r24
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),read] at r24
  let u25 := regStep load.actualEntry 60 s 5 (BitVec.ofNat 64 (conn a.input))
  have p25 : At (a := a) load u25 64 := r24.2
  have v25 : HasWord u25 5 (BitVec.ofNat 64 (conn a.input)) := word_set (validReg _ (by decide)) _
  have r25 := one_add e p25 (by decide) (lhs := 9) (rhs := 5) (dst := 21)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (k.state.regKeep (by decide)) v25 rfl
  let u26 := regStep load.actualEntry 64 u25 21 (connection a.input)
  have p26 : At (a := a) load u26 68 := r25.2
  have v26 : HasWord u26 21 (connection a.input) := word_set (validReg _ (by decide)) _
  have r26 := one_add e p26 (by decide) (lhs := 0) (rhs := 20) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl ((k.ptr.regKeep (by decide)).regKeep (by decide)) rfl
  dsimp only at r26
  rw [BitVec.zero_add] at r26
  let u27 := regStep load.actualEntry 68 u26 10 (pointer a.input)
  have p27 : At (a := a) load u27 70 := r26.2
  have v27 : HasWord u27 10 (pointer a.input) := word_set (validReg _ (by decide)) _
  have r27 := one_add e p27 (by decide) (lhs := 0) (rhs := 21) (dst := 11)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl (v26.regKeep (by decide)) rfl
  dsimp only at r27
  rw [BitVec.zero_add] at r27
  let u28 := regStep load.actualEntry 70 u27 11 (connection a.input)
  have p28 : At (a := a) load u28 72 := r27.2
  have v28 : HasWord u28 11 (connection a.input) := word_set (validReg _ (by decide)) _
  have r28 := one_addi e p28 (by decide) (src := 19) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((((k.inputAddr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 24 rfl
  let u29 := regStep load.actualEntry 72 u28 12 (a.b.request + 24)
  have p29 : At (a := a) load u29 76 := r28.2
  have v29 : HasWord u29 12 (a.b.request + 24) := word_set (validReg _ (by decide)) _
  have r29 := one_add e p29 (by decide) (lhs := 0) (rhs := 18) (dst := 13)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl (((((k.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  dsimp only at r29
  rw [BitVec.zero_add] at r29
  let u30 := regStep load.actualEntry 76 u29 13 (a.b.output)
  have p30 : At (a := a) load u30 78 := r29.2
  have v30 : HasWord u30 13 (a.b.output) := word_set (validReg _ (by decide)) _
  obtain ⟨run,atDest,frame,link⟩ := one_call e p30 (by decide) rfl (-670) rfl _
    (limit_target e) (limit_aligned e)
  let t := callStep load.actualEntry 78 a.b.limitsEntry u30
  have sp : HasWord t 2 (frameBase (buffers a)) := ((((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  rw [child_stack a] at sp
  refine ⟨t,?_,c.frame.mem frame rfl,c.view,c.spill,sp,
    ((((((k.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((((((k.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((((((k.inputAddr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),atDest,link,
    (((v27.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),((v28.regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    (v29.regKeep (by decide)).callKeep (by decide),v30.callKeep (by decide),
    ((((((k.ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((((v26.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),rfl⟩
  have path := (((((r24.1.append r25.1).append r26.1).append r27.1).append r28.1).append r29.1).append run
  have addr : reg s .x19 = a.b.request := by
    have h : s.regs.get? .x19 = some a.b.request := k.inputAddr
    simp [reg,h]
  simp only [observe,e.width,List.cons_append,List.nil_append,addr] at path
  unfold prepareLog
  rw [e.entry]
  exact path

end Quic.OnResetStream.RISCV64
