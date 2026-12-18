import Proofs.QuicSegmentAddRISCV64Live
import Proofs.QuicSegmentAddWords


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def beginLog (b : Buffers) : List Event :=
  [⟨b.entry + 28,4,[]⟩,
   ⟨b.entry + 30,2,[]⟩,
   ⟨b.entry + 32,4,[(.read,b.args,8)]⟩,
   ⟨b.entry + 36,4,[(.read,b.args+8,8)]⟩,
   ⟨b.entry + 40,4,[(.read,b.args+16,8)]⟩,
   ⟨b.entry + 44,4,[(.read,b.args+24,8)]⟩,
   ⟨b.entry + 48,4,[]⟩,
   ⟨b.entry + 52,4,[]⟩,
   ⟨b.entry + 56,4,[]⟩]

theorem beginScope (e : Loaded load a) :
    Scoped .linuxRV a.b (beginLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  have ok16 : inside a.b.input (a.b.args) 8 := by
    have fit : 0 + 8 ≤ a.b.input.size := by change _ ≤ 32;decide
    have seen := HeapAlloc.Registered.inside_offset g.argsValid fit (by decide)
    simpa [Buffers.input] using seen
  have ok17 : inside a.b.input (a.b.args+8) 8 := by
    have fit : 8 + 8 ≤ a.b.input.size := by change _ ≤ 32;decide
    have seen := HeapAlloc.Registered.inside_offset g.argsValid fit (by decide)
    exact seen
  have ok18 : inside a.b.input (a.b.args+16) 8 := by
    have fit : 16 + 8 ≤ a.b.input.size := by change _ ≤ 32;decide
    have seen := HeapAlloc.Registered.inside_offset g.argsValid fit (by decide)
    exact seen
  have ok19 : inside a.b.input (a.b.args+24) 8 := by
    have fit : 24 + 8 ≤ a.b.input.size := by change _ ≤ 32;decide
    have seen := HeapAlloc.Registered.inside_offset g.argsValid fit (by decide)
    exact seen
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 30) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 32) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.args,8) from .inl ok16))) ?_
  refine Scoped.cons (g.observed (d := 36) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.args+8,8) from .inl ok17))) ?_
  refine Scoped.cons (g.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.args+16,8) from .inl ok18))) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.args+24,8) from .inl ok19))) ?_
  refine Scoped.cons (g.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem beginPath (e : Loaded load a) (c : Pushed a s 13 28) :
    ∃ t, Runs a (beginLog a.b) s t ∧ Iteration a t 60 a.x.arena
      a.x.request.start (StreamDropRx.headField a.x.request.stream) := by
  have h : Saving a.b (original a) (saveBase a.b) (saved a) 0 (saved a).length (bytes a s) := c.saving
  obtain ⟨seen,bank⟩ := h.done
  obtain ⟨arena,w0,w1,w2,w3⟩ := seen.inputs e.geometry e.input
  have arg0 : HasWord s 10 a.b.state := (c.kept .x10 (by decide) (by decide) (by decide)).trans e.state
  have arg1 : HasWord s 11 a.b.args := (c.kept .x11 (by decide) (by decide) (by decide)).trans e.args
  have arg2 : HasWord s 12 a.b.data := (c.kept .x12 (by decide) (by decide) (by decide)).trans e.data
  have arg3 : HasWord s 13 a.b.outcome := (c.kept .x13 (by decide) (by decide) (by decide)).trans e.outcome
  have p14 : At (a := a) load s 28 := ⟨by rw [←e.entry];exact c.pc,c.frame.1⟩
  have rhs14 : HasWord s 10 (a.b.state) := arg0
  obtain ⟨r14,p15⟩ := one_add e p14 (by decide) (lhs := 0) (rhs := 10) (dst := 25)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs14 rfl
  rw [show (0 : Address) + a.b.state = a.b.state from BitVec.zero_add _] at r14 p15
  let u15 := regStep load.actualEntry 28 s 25 (a.b.state)
  change At (a := a) load u15 30 at p15
  have rhs15 : HasWord u15 13 (a.b.outcome) := (arg3).regKeep (by decide)
  obtain ⟨r15,p16⟩ := one_add e p15 (by decide) (lhs := 0) (rhs := 13) (dst := 9)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs15 rfl
  rw [show (0 : Address) + a.b.outcome = a.b.outcome from BitVec.zero_add _] at r15 p16
  let u16 := regStep load.actualEntry 30 u15 9 (a.b.outcome)
  change At (a := a) load u16 32 at p16
  have x16 : HasWord u16 11 (a.b.args) := ((arg1).regKeep (by decide)).regKeep (by decide)
  have val16 : mappedBytes (mapping a u16) (a.b.args) 8 = (BitVec.ofNat 64 a.x.request.stream) :=
    (mappedWord (m := bytes a s) w0.fit rfl).trans w0.value
  obtain ⟨r16,p17⟩ := one_load8 e p16 (by decide) (src := 11) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x16 0 rfl
    (a.b.args) (BitVec.add_zero _) ⟨by decide,w0.align,w0.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val16] at r16 p17
  have see16 : reg u16 .x11 = a.b.args := by
    have val : u16.regs.get? .x11 = some (a.b.args) := x16
    simp [reg,val]
  let u17 := regStep load.actualEntry 32 u16 5 (BitVec.ofNat 64 a.x.request.stream)
  change At (a := a) load u17 36 at p17
  have x17 : HasWord u17 11 (a.b.args) := (((arg1).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val17 : mappedBytes (mapping a u17) (a.b.args+8) 8 = (BitVec.ofNat 64 a.x.request.start) :=
    (mappedWord (m := bytes a s) w1.fit rfl).trans w1.value
  obtain ⟨r17,p18⟩ := one_load8 e p17 (by decide) (src := 11) (dst := 19)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x17 8 rfl
    (a.b.args+8) rfl ⟨by decide,w1.align,w1.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val17] at r17 p18
  have see17 : reg u17 .x11 = a.b.args := by
    have val : u17.regs.get? .x11 = some (a.b.args) := x17
    simp [reg,val]
  let u18 := regStep load.actualEntry 36 u17 19 (BitVec.ofNat 64 a.x.request.start)
  change At (a := a) load u18 40 at p18
  have x18 : HasWord u18 11 (a.b.args) := ((((arg1).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val18 : mappedBytes (mapping a u18) (a.b.args+16) 8 = (BitVec.ofNat 64 a.x.request.stop) :=
    (mappedWord (m := bytes a s) w2.fit rfl).trans w2.value
  obtain ⟨r18,p19⟩ := one_load8 e p18 (by decide) (src := 11) (dst := 21)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x18 16 rfl
    (a.b.args+16) rfl ⟨by decide,w2.align,w2.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val18] at r18 p19
  have see18 : reg u18 .x11 = a.b.args := by
    have val : u18.regs.get? .x11 = some (a.b.args) := x18
    simp [reg,val]
  let u19 := regStep load.actualEntry 40 u18 21 (BitVec.ofNat 64 a.x.request.stop)
  change At (a := a) load u19 44 at p19
  have x19 : HasWord u19 11 (a.b.args) := (((((arg1).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val19 : mappedBytes (mapping a u19) (a.b.args+24) 8 = (BitVec.ofNat 64 a.x.request.skip) :=
    (mappedWord (m := bytes a s) w3.fit rfl).trans w3.value
  obtain ⟨r19,p20⟩ := one_load8 e p19 (by decide) (src := 11) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x19 24 rfl
    (a.b.args+24) rfl ⟨by decide,w3.align,w3.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val19] at r19 p20
  have see19 : reg u19 .x11 = a.b.args := by
    have val : u19.regs.get? .x11 = some (a.b.args) := x19
    simp [reg,val]
  let u20 := regStep load.actualEntry 44 u19 6 (BitVec.ofNat 64 a.x.request.skip)
  change At (a := a) load u20 48 at p20
  have lhs20 : HasWord u20 12 (a.b.data) := ((((((arg2).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have rhs20 : HasWord u20 6 (BitVec.ofNat 64 a.x.request.skip) := word_set (n := 6) (validReg _ (by decide)) _
  obtain ⟨r20,p21⟩ := one_add e p20 (by decide) (lhs := 12) (rhs := 6) (dst := 20)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs20 rhs20 rfl
  let u21 := regStep load.actualEntry 48 u20 20 (a.b.data + BitVec.ofNat 64 a.x.request.skip)
  change At (a := a) load u21 52 at p21
  have lhs21 : HasWord u21 25 (a.b.state) := ((((((word_set (n := 25) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have rhs21 : HasWord u21 5 (BitVec.ofNat 64 a.x.request.stream) := ((((word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r21,p22⟩ := one_add e p21 (by decide) (lhs := 25) (rhs := 5) (dst := 22)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs21 rhs21 rfl
  let u22 := regStep load.actualEntry 52 u21 22 (a.b.state + BitVec.ofNat 64 a.x.request.stream)
  change At (a := a) load u22 56 at p22
  have lhs22 : HasWord u22 22 (a.b.state + BitVec.ofNat 64 a.x.request.stream) := word_set (n := 22) (validReg _ (by decide)) _
  obtain ⟨r22,p23⟩ := one_addi e p22 (by decide) (src := 22) (dst := 22) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs22 304 rfl
  let u23 := regStep load.actualEntry 56 u22 22 (a.b.state + BitVec.ofNat 64 a.x.request.stream + 304)
  change At (a := a) load u23 60 at p23
  have run := r14.append (r15.append (r16.append (r17.append (r18.append (r19.append (r20.append (r21.append (r22))))))))
  simp only [observe,e.width,List.cons_append,List.nil_append,see16,see17,see18,see19] at run
  refine ⟨u23,?_,⟨?_,c.frame.mem p23.frame rfl,?_,bank,?_⟩,?_,?_,?_,?_,?_,arena⟩
  · unfold beginLog
    rw [e.entry];exact run
  · rw [e.entry];exact p23.pc
  · exact (((((((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((((word_set (n := 9) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((((((word_set (n := 25) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((word_set (n := 21) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((((word_set (n := 19) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · simp only [Request.source,Nat.sub_self,Nat.add_zero]
    exact ((word_set (n := 20) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · rw [StreamDropRx.headField,BitVec.ofNat_add,←BitVec.add_assoc]
    exact word_set (n := 22) (validReg _ (by decide)) _

end Quic.SegmentAdd.RISCV64
