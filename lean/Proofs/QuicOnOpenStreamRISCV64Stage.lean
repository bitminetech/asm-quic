import Proofs.QuicOnOpenStreamRISCV64Temporary

noncomputable section
namespace Quic.OnOpenStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc (noBlock)

def stageLog (p : Buffers) : List Event :=
  [⟨p.entry + 58, 2, []⟩,
   ⟨p.entry + 60, 4, [(.write,localAt p 88,8)]⟩,
   ⟨p.entry + 62, 4, [(.read,p.event+24,8)]⟩,
   ⟨p.entry + 66, 2, [(.write,localAt p 96,8)]⟩,
   ⟨p.entry + 68, 4, []⟩,
   ⟨p.entry + 70, 2, []⟩]

theorem stage_scope (e : Loaded load a) : Scoped .linuxRV a.b (stageLog a.b) := by
  have hit := (e.input.tag e.geometry).1
  have size : (a.b.code .linuxRV).size = 160 := by rfl
  have cell1 := (temp_position e (d := 88) (by decide) (by decide)).1
  have cell2 := (temp_position e (d := 96) (by decide) (by decide)).1
  refine Scoped.cons (e.geometry.observed (d := 58) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr cell1.write))) ?_
  refine Scoped.cons (e.geometry.observed (d := 62) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 66) (w := 2) (by rw [size];decide) (by decide) (singleAccess (.inr cell2.write))) ?_
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 70) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_request (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 58))
    (nine : HasWord s 9 (a.b.state + a.x.offset))
    (firstWord : wordAt (bytes a s) (a.b.request .linuxRV) = a.x.offset) :
    ∃ t, Runs a (stageLog a.b) s t ∧ Control a (original a) t ∧
      Staged .linuxRV a.b a.x (bytes a t) ∧
      t.regs.get? .PC = some (address (buffers a).entry 72) ∧
      HasWord t 10 (a.b.state) ∧ HasWord t 11 (a.b.request .linuxRV) ∧
      HasWord t 9 (a.b.state + a.x.offset) := by
  have cell1 := (temp_position e (d := 88) (by decide) (by decide)).1
  have cell2 := (temp_position e (d := 96) (by decide) (by decide)).1
  have p24 := c.atPC e (off := 58) pc
  have r24 := one_addi e p24 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u25 := regStep load.actualEntry 58 s 5 (BitVec.ofNat 64 noBlock)
  have p25 : At (a := a) load u25 60 := r24.2
  have none : HasWord u25 5 (BitVec.ofNat 64 noBlock) := word_set (validReg _ (by decide)) _
  have sp1 : HasWord u25 2 (frameBase a.b) := c.sp.regKeep (by decide)
  have ok1 : canWrite a.b (localAt a.b 88) 8 :=
    ⟨.inr rfl,cell1.aligned,.inr (.inr cell1.write)⟩
  have r25 := one_store8 e p25 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp1 none 88 rfl rfl ok1 cell1.aligned
  let u26 := storeStep load.actualEntry 60 u25 (a.physical (localAt a.b 88)) 8
    ((BitVec.ofNat 64 noBlock).setWidth 64)
  have p26 : At (a := a) load u26 62 := r25.2
  obtain ⟨f1,m1⟩ := store_at e (c.frame.mem p25.frame rfl) p26.frame ok1 (t := u26) (w := BitVec.ofNat 64 noBlock)
    (off := 60) rfl
  obtain ⟨view1,spill1⟩ := temp_store e c (t := u26) (d := 88) (w := BitVec.ofNat 64 noBlock)
    (by decide) (by decide) (by decide) m1
  have c1 : Control a (original a) u26 :=
    ⟨f1,view1,spill1,sp1.storeKeep,(c.state.regKeep (by decide)).storeKeep,
      (c.actions.regKeep (by decide)).storeKeep,(c.event.regKeep (by decide)).storeKeep⟩
  obtain ⟨hit,align,read⟩ := (c1.view.transfer e.geometry e.input).tag e.geometry
  have r26 := one_load8 e p26 (by decide) (src := 21) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c1.event 24 rfl (a.b.event + 24) rfl
    ⟨.inr rfl,align,.inl hit⟩ (.inl (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]))
  dsimp only at r26
  rw [mappedWord (a := a) (s := u26) (subvalid e.geometry.event hit) rfl,read] at r26
  let u27 := regStep load.actualEntry 62 u26 5 (BitVec.ofNat 64 a.x.tag)
  have p27 : At (a := a) load u27 66 := r26.2
  have tag : HasWord u27 5 (BitVec.ofNat 64 a.x.tag) := word_set (validReg _ (by decide)) _
  have sp2 : HasWord u27 2 (frameBase a.b) := c1.sp.regKeep (by decide)
  have ok2 : canWrite a.b (localAt a.b 96) 8 :=
    ⟨.inr rfl,cell2.aligned,.inr (.inr cell2.write)⟩
  have r27 := one_store8 e p27 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp2 tag 96 rfl rfl ok2 cell2.aligned
  let u28 := storeStep load.actualEntry 66 u27 (a.physical (localAt a.b 96)) 8
    ((BitVec.ofNat 64 a.x.tag).setWidth 64)
  have p28 : At (a := a) load u28 68 := r27.2
  obtain ⟨f2,m2⟩ := store_at e (c1.frame.mem p27.frame rfl) p28.frame ok2 (t := u28) (w := BitVec.ofNat 64 a.x.tag)
    (off := 66) rfl
  obtain ⟨view2,spill2⟩ := temp_store e c1 (t := u28) (d := 96) (w := BitVec.ofNat 64 a.x.tag)
    (by decide) (by decide) (by decide) m2
  have c2 : Control a (original a) u28 :=
    ⟨f2,view2,spill2,sp2.storeKeep,(c1.state.regKeep (by decide)).storeKeep,
      (c1.actions.regKeep (by decide)).storeKeep,(c1.event.regKeep (by decide)).storeKeep⟩
  have r28 := one_add e p28 (by decide) (lhs := 0) (rhs := 18) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) 0#64 _ rfl c2.state rfl
  dsimp only at r28
  rw [BitVec.zero_add] at r28
  let u29 := regStep load.actualEntry 68 u28 10 a.b.state
  have p29 : At (a := a) load u29 70 := r28.2
  have state : HasWord u29 10 a.b.state := word_set (validReg _ (by decide)) _
  have sp3 : HasWord u29 2 (frameBase a.b) := c2.sp.regKeep (by decide)
  have r29 := one_addi e p29 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,StreamNew.RISCV64.volatileReg,ScratchRegister]) _ sp3 80 rfl
  let u30 := regStep load.actualEntry 70 u29 11 (a.b.request .linuxRV)
  have p30 : At (a := a) load u30 72 := r29.2
  have staged : Staged .linuxRV a.b a.x (bytes a u28) := by
    apply request_staged e (s := s) (t := u28) firstWord
    rw [m2]
    exact congrArg (fun b => written b (localAt a.b 96) (BitVec.ofNat 64 a.x.tag)) m1
  have nine1 : HasWord u26 9 (a.b.state + a.x.offset) := (nine.regKeep (by decide)).storeKeep
  have nine2 : HasWord u28 9 (a.b.state + a.x.offset) := (nine1.regKeep (by decide)).storeKeep
  refine ⟨u30,?_,⟨c2.frame.mem p30.frame rfl,view2,spill2,sp3.regKeep (by decide),
    (c2.state.regKeep (by decide)).regKeep (by decide),
    (c2.actions.regKeep (by decide)).regKeep (by decide),
    (c2.event.regKeep (by decide)).regKeep (by decide)⟩,staged,
    by rw [e.entry];exact p30.pc,state.regKeep (by decide),word_set (validReg _ (by decide)) _,
    (nine2.regKeep (by decide)).regKeep (by decide)⟩
  have event : reg u26 .x21 = a.b.event := by
    have eq : u26.regs.get? .x21 = some a.b.event := c1.event
    simp [reg,eq]
  have path := (((((r24.1.append r25.1).append r26.1).append r27.1).append r28.1).append r29.1)
  simp only [observe,e.width,List.cons_append,List.nil_append,event,reg2 sp1,reg2 sp2] at path
  rw [stageLog,e.located.entry]
  exact path

end Quic.OnOpenStream.RISCV64
