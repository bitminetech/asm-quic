import Proofs.QuicOnStreamWriteRISCV64Temporary

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Active (a : Invocation) (s : RAMMachine) : Prop where
  ptr : HasWord s 18 (streamPtr a.b a.x)
  count : HasWord s 22 (BitVec.ofNat 64 a.x.count)

theorem amount (n : Nat) : BitVec.ofNat 64 n + 16 = BitVec.ofNat 64 (16+n) := by
  rw [Nat.add_comm,BitVec.ofNat_add]
  rfl

def stageLog (p : Buffers) : List Event :=
  [⟨p.entry + 108, 4, []⟩,
   ⟨p.entry + 112, 4, [(.write,p.request .linuxRV,8)]⟩,
   ⟨p.entry + 114, 2, []⟩,
   ⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 118, 2, []⟩]

theorem stage_scope (e : Loaded load a) :
    Scoped .linuxRV a.b (stageLog a.b) := by
  have size : (a.b.code .linuxRV).size = 244 := by rfl
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr e.geometry.request.1))) ?_
  refine Scoped.cons (e.geometry.observed (d := 114) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 118) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stage_request (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 108)) (live : Live a s) (word : wordAt (bytes a s) (a.b.locator .linuxRV) = a.x.offset) :
    ∃ t, Runs a (stageLog a.b) s t ∧ Control a (original a) t ∧ Active a t ∧
      wordAt (bytes a t) (a.b.locator .linuxRV) = a.x.offset ∧
      wordAt (bytes a t) (a.b.request .linuxRV) = BitVec.ofNat 64 (16 + a.x.count) ∧
      t.regs.get? .PC = some (address (buffers a).entry 120) ∧
      HasWord t 10 (a.b.state) ∧ HasWord t 11 (a.b.request .linuxRV) ∧ HasWord t 12 (a.b.output .linuxRV) := by
  have cell := request_cell e
  have p37 := c.atPC e (off := 108) pc
  have r37 := one_addi e p37 (by decide) (src := 22) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ live.count 16 rfl
  let u38 := regStep load.actualEntry 108 s 10 (BitVec.ofNat 64 a.x.count + 16)
  have p38 : At (a := a) load u38 112 := r37.2
  have v38 : HasWord u38 10 (BitVec.ofNat 64 a.x.count + 16) := word_set (validReg _ (by decide)) _
  have value : HasWord u38 10 (BitVec.ofNat 64 (16 + a.x.count)) := by
    rw [← amount]; exact v38
  have sp : HasWord u38 2 (frameBase a.b) := c.sp.regKeep (base := load.actualEntry) (off := 108) (dst := 10)
    (v := BitVec.ofNat 64 a.x.count + 16) (by decide)
  have ok : canWrite a.b (a.b.request .linuxRV) 8 :=
    ⟨.inr (.inr rfl),cell.aligned,.inr cell.write⟩
  have r38 := one_store8 e p38 (by decide) (base := 2) (src := 10)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ sp value 96 rfl
    (request_addr a.b).symm ok cell.aligned
  let u39 := storeStep load.actualEntry 112 u38 (a.physical (a.b.request .linuxRV)) 8
    ((BitVec.ofNat 64 (16 + a.x.count)).setWidth 64)
  have p39 : At (a := a) load u39 114 := r38.2
  obtain ⟨f,m⟩ := store_at e (c.frame.mem p38.frame rfl) p39.frame ok (t := u39)
    (w := BitVec.ofNat 64 (16+a.x.count)) (off := 112) rfl
  have state : HasWord u39 9 a.b.state := (c.state.regKeep (by decide)).storeKeep
  have ptr : HasWord u39 18 (streamPtr a.b a.x) := (live.ptr.regKeep (by decide)).storeKeep
  have cnt : HasWord u39 22 (BitVec.ofNat 64 a.x.count) := (live.count.regKeep (by decide)).storeKeep
  have evt : HasWord u39 21 a.b.event := (c.event.regKeep (by decide)).storeKeep
  have stack : HasWord u39 2 (frameBase a.b) := sp.storeKeep
  have r39 := one_add e p39 (by decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl state rfl
  dsimp only at r39
  rw [BitVec.zero_add] at r39
  let u40 := regStep load.actualEntry 114 u39 10 (a.b.state)
  have p40 : At (a := a) load u40 116 := r39.2
  have v40 : HasWord u40 10 (a.b.state) := word_set (validReg _ (by decide)) _
  have r40 := one_addi e p40 (by decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (stack.regKeep (by decide)) 96 rfl
  let u41 := regStep load.actualEntry 116 u40 11 (frameBase a.b + 96)
  have p41 : At (a := a) load u41 118 := r40.2
  have v41 : HasWord u41 11 (frameBase a.b + 96) := word_set (validReg _ (by decide)) _
  have r41 := one_addi e p41 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((stack.regKeep (by decide)).regKeep (by decide)) 104 rfl
  let u42 := regStep load.actualEntry 118 u41 12 (frameBase a.b + 104)
  have p42 : At (a := a) load u42 120 := r41.2
  have v42 : HasWord u42 12 (frameBase a.b + 104) := word_set (validReg _ (by decide)) _
  obtain ⟨view,spill,held,amt⟩ := request_store e c (t := u42) word m
  refine ⟨u42,?_,⟨f.mem p42.frame rfl,view,spill,(((stack.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)), (((evt.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,⟨(((ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)), (((cnt.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,
    held,amt,by rw [e.entry]; exact p42.pc,((v40.regKeep (by decide)).regKeep (by decide)),?_,?_⟩
  · have run := ((((r37.1.append r38.1).append r39.1).append r40.1).append r41.1)
    simp only [observe,e.width,List.cons_append,List.nil_append,reg2 sp] at run
    rw [stageLog,e.entry,request_addr]
    exact run
  · rw [request_addr]; exact v41.regKeep (by decide)
  · rw [output_addr]; exact v42

end Quic.OnStreamWrite.RISCV64
