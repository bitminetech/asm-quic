import Proofs.QuicRecordSentRISCV64StampSlot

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
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def packSlotLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 96, 4, [(.read,p.request + 24,8)]⟩,
   ⟨p.entry + 100, 4, [(.read,p.request + 32,8)]⟩,
   ⟨p.entry + 104, 4, [(.read,p.request + 16,8)]⟩,
   ⟨p.entry + 108, 4, [(.read,p.request + 40,8)]⟩,
   ⟨p.entry + 112, 4, []⟩,
   ⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 118, 2, []⟩,
   ⟨p.entry + 120, 4, []⟩,
   ⟨p.entry + 122, 2, []⟩,
   ⟨p.entry + 124, 4, []⟩,
   ⟨p.entry + 126, 2, []⟩,
   ⟨p.entry + 128, 4, [(.write,p.slot x + 16,8)]⟩]

theorem packSlot (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.stamped) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 96))
    (ptr : HasWord s 6 (a.b.slot a.x)) :
    ∃ t, Runs a (packSlotLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.header) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 132) ∧
      HasWord t 6 (a.b.slot a.x) ∧
      HasWord t 20 (BitVec.ofNat 64 a.x.flags) ∧ HasWord t 7 (BitVec.ofNat 64 a.x.count) := by
  have g := e.geometry
  have field := e.input.slotField g (d := 16) (by decide) (by decide)
  have small : a.x.info < 2^64 := Nat.lt_trans e.input.valid.infoFits (by decide)
  have f35 := g.requestWord (d := 24) (by decide) (by decide)
  have fit35 : (a.b.request + 24).toNat + 8 ≤ 2^64 := subvalid g.event f35.hit
  have read35 : wordAt (bytes a s) (a.b.request + 24) = BitVec.ofNat 64 a.x.flags :=
    e.input.requestRead g c.view (d := 24) (by decide) (by decide)
  have f36 := g.requestWord (d := 32) (by decide) (by decide)
  have fit36 : (a.b.request + 32).toNat + 8 ≤ 2^64 := subvalid g.event f36.hit
  have read36 : wordAt (bytes a s) (a.b.request + 32) = BitVec.ofNat 64 a.x.count :=
    e.input.requestRead g c.view (d := 32) (by decide) (by decide)
  have f37 := g.requestWord (d := 16) (by decide) (by decide)
  have fit37 : (a.b.request + 16).toNat + 8 ≤ 2^64 := subvalid g.event f37.hit
  have read37 : wordAt (bytes a s) (a.b.request + 16) = BitVec.ofNat 64 a.x.space :=
    e.input.requestRead g c.view (d := 16) (by decide) (by decide)
  have f38 := g.requestWord (d := 40) (by decide) (by decide)
  have fit38 : (a.b.request + 40).toNat + 8 ≤ 2^64 := subvalid g.event f38.hit
  have read38 : wordAt (bytes a s) (a.b.request + 40) = BitVec.ofNat 64 a.x.size :=
    e.input.requestRead g c.view (d := 40) (by decide) (by decide)
  have p35 := c.atPC e (off := 96) pc
  have req35 : HasWord s 18 a.b.request := c.request
  have r35 := one_load8 e p35 (by decide) (src := 18) (dst := 20)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ req35 24 rfl (a.b.request + 24) rfl
    ⟨.inr (.inr rfl),f35.aligned,(.inl f35.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r35
  rw [mappedWord (a := a) (s := s) fit35 (show bytes a s = bytes a s from rfl),read35] at r35
  let u36 := regStep load.actualEntry 96 s 20 (BitVec.ofNat 64 a.x.flags)
  have p36 : At (a := a) load u36 100 := r35.2
  have v36 : HasWord u36 20 (BitVec.ofNat 64 a.x.flags) := word_set (validReg _ (by decide)) _
  have req36 : HasWord u36 18 a.b.request := (c.request.regKeep (by decide))
  have r36 := one_load8 e p36 (by decide) (src := 18) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ req36 32 rfl (a.b.request + 32) rfl
    ⟨.inr (.inr rfl),f36.aligned,(.inl f36.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r36
  rw [mappedWord (a := a) (s := u36) fit36 (show bytes a u36 = bytes a s from rfl),read36] at r36
  let u37 := regStep load.actualEntry 100 u36 7 (BitVec.ofNat 64 a.x.count)
  have p37 : At (a := a) load u37 104 := r36.2
  have v37 : HasWord u37 7 (BitVec.ofNat 64 a.x.count) := word_set (validReg _ (by decide)) _
  have req37 : HasWord u37 18 a.b.request := ((c.request.regKeep (by decide)).regKeep (by decide))
  have r37 := one_load8 e p37 (by decide) (src := 18) (dst := 28)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ req37 16 rfl (a.b.request + 16) rfl
    ⟨.inr (.inr rfl),f37.aligned,(.inl f37.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r37
  rw [mappedWord (a := a) (s := u37) fit37 (show bytes a u37 = bytes a s from rfl),read37] at r37
  let u38 := regStep load.actualEntry 104 u37 28 (BitVec.ofNat 64 a.x.space)
  have p38 : At (a := a) load u38 108 := r37.2
  have v38 : HasWord u38 28 (BitVec.ofNat 64 a.x.space) := word_set (validReg _ (by decide)) _
  have req38 : HasWord u38 18 a.b.request := (((c.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have r38 := one_load8 e p38 (by decide) (src := 18) (dst := 29)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ req38 40 rfl (a.b.request + 40) rfl
    ⟨.inr (.inr rfl),f38.aligned,(.inl f38.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r38
  rw [mappedWord (a := a) (s := u38) fit38 (show bytes a u38 = bytes a s from rfl),read38] at r38
  let u39 := regStep load.actualEntry 108 u38 29 (BitVec.ofNat 64 a.x.size)
  have p39 : At (a := a) load u39 112 := r38.2
  have v39 : HasWord u39 29 (BitVec.ofNat 64 a.x.size) := word_set (validReg _ (by decide)) _
  have r39 := one_slli e p39 (by decide) (src := 7) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((v37.regKeep (by decide)).regKeep (by decide)) 8 rfl
  let u40 := regStep load.actualEntry 112 u39 5 (BitVec.ofNat 64 a.x.count <<< 8)
  have p40 : At (a := a) load u40 116 := r39.2
  have v40 : HasWord u40 5 (BitVec.ofNat 64 a.x.count <<< 8) := word_set (validReg _ (by decide)) _
  have r40 := one_add e p40 (by decide) (lhs := 5) (rhs := 20) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v40 ((((v36.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  let u41 := regStep load.actualEntry 116 u40 5 ((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags)
  have p41 : At (a := a) load u41 118 := r40.2
  have v41 : HasWord u41 5 ((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags) := word_set (validReg _ (by decide)) _
  have r41 := one_addi e p41 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v41 1 rfl
  let u42 := regStep load.actualEntry 118 u41 5 ((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1)
  have p42 : At (a := a) load u42 120 := r41.2
  have v42 : HasWord u42 5 ((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) := word_set (validReg _ (by decide)) _
  have r42 := one_slli e p42 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v42 8 rfl
  let u43 := regStep load.actualEntry 120 u42 5 (((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8)
  have p43 : At (a := a) load u43 122 := r42.2
  have v43 : HasWord u43 5 (((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) := word_set (validReg _ (by decide)) _
  have r43 := one_add e p43 (by decide) (lhs := 5) (rhs := 28) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v43 (((((v38.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  let u44 := regStep load.actualEntry 122 u43 5 ((((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) + BitVec.ofNat 64 a.x.space)
  have p44 : At (a := a) load u44 124 := r43.2
  have v44 : HasWord u44 5 ((((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) + BitVec.ofNat 64 a.x.space) := word_set (validReg _ (by decide)) _
  have r44 := one_slli e p44 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v44 16 rfl
  let u45 := regStep load.actualEntry 124 u44 5 (((((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) + BitVec.ofNat 64 a.x.space) <<< 16)
  have p45 : At (a := a) load u45 126 := r44.2
  have v45 : HasWord u45 5 (((((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) + BitVec.ofNat 64 a.x.space) <<< 16) := word_set (validReg _ (by decide)) _
  have r45 := one_add e p45 (by decide) (lhs := 5) (rhs := 29) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ v45 ((((((v39.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  let u46 := regStep load.actualEntry 126 u45 5 ((((((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) + BitVec.ofNat 64 a.x.space) <<< 16) + BitVec.ofNat 64 a.x.size)
  have p46 : At (a := a) load u46 128 := r45.2
  have v46 : HasWord u46 5 ((((((BitVec.ofNat 64 a.x.count <<< 8) + BitVec.ofNat 64 a.x.flags + 1) <<< 8) + BitVec.ofNat 64 a.x.space) <<< 16) + BitVec.ofNat 64 a.x.size) := word_set (validReg _ (by decide)) _
  have writePtr : HasWord u46 6 (a.b.slot a.x) := (((((((((((ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have value : HasWord u46 5 (BitVec.ofNat 64 a.x.info) := by
    rw [← packedWordRev]
    exact v46
  have r46 := one_store8 e p46 (by decide) (base := 6) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.slot a.x + 16) writePtr value 16 rfl
    rfl (fieldWrite e field) field.aligned
  let u47 := storeStep load.actualEntry 128 u46 (a.physical (a.b.slot a.x + 16)) 8
    ((BitVec.ofNat 64 (a.x.info)).setWidth (8*8))
  have p47 : At (a := a) load u47 132 := r46.2
  obtain ⟨frame,mem⟩ := store_at (s := u46) (t := u47) e
    (c.frame.mem p46.frame rfl) p47.frame (fieldWrite e field)
    (off := 128) (w := BitVec.ofNat 64 (a.x.info)) rfl
  obtain ⟨view,spill⟩ := stateWrite (t := u47) e c field (small) mem
  refine ⟨u47,?_,⟨frame,view,spill,
      (((((((((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,
      (((((((((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,
      (((((((((((c.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,
      (((((((((((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep⟩,?_,writePtr.storeKeep,
      ((((((((((v36.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,
      (((((((((v37.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep⟩
  · have run := (((((((((((r35.1.append r36.1).append r37.1).append r38.1).append r39.1).append r40.1).append r41.1).append r42.1).append r43.1).append r44.1).append r45.1).append r46.1)
    simp only [observe,e.width,reg18 req35,reg18 req36,reg18 req37,reg18 req38,reg6 writePtr,List.cons_append,List.nil_append] at run
    unfold packSlotLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p47.pc

end Quic.RecordSent.RISCV64
