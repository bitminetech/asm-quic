import Proofs.QuicRecordSentRISCV64LoadSlot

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
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem reg6 {v : Address} (h : HasWord s 6 v) : reg s .x6 = v := by
  change s.regs.get? .x6 = some v at h
  simp [reg,h]

theorem reg9 {v : Address} (h : HasWord s 9 v) : reg s .x9 = v := by
  change s.regs.get? .x9 = some v at h
  simp [reg,h]

theorem reg31 {v : Address} (h : HasWord s 31 v) : reg s .x31 = v := by
  change s.regs.get? .x31 = some v at h
  simp [reg,h]

theorem reg19 {v : Address} (h : HasWord s 19 v) : reg s .x19 = v := by
  change s.regs.get? .x19 = some v at h
  simp [reg,h]

theorem reg20 {v : Address} (h : HasWord s 20 v) : reg s .x20 = v := by
  change s.regs.get? .x20 = some v at h
  simp [reg,h]

def reserveSlotLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 62, 4, []⟩,
   ⟨p.entry + 66, 4, [(.read,p.conn x + 2216,8)]⟩,
   ⟨p.entry + 70, 2, []⟩,
   ⟨p.entry + 72, 4, []⟩,
   ⟨p.entry + 76, 4, [(.write,p.conn x + 2216,8)]⟩]

theorem reserveSlot (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.arena) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 62))
    (ptr : HasWord s 6 (a.b.slot a.x)) :
    ∃ t, Runs a (reserveSlotLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.reserve) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 80) ∧
      HasWord t 6 (a.b.slot a.x) := by
  have g := e.geometry
  have field := e.input.usedWord g
  have input := field
  have read : wordAt (bytes a s) (a.b.conn a.x + 2216) = BitVec.ofNat 64 a.x.used :=
    input.read g c.view
  have fit : (a.b.conn a.x + 2216).toNat + 8 ≤ 2^64 := input.fit g
  have p26 := c.atPC e (off := 62) pc
  have align := input.aligned
  have hit := input.hit
  have r26 := one_addi e p26 (by decide) (src := 19) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.conn 2047 rfl
  let u27 := regStep load.actualEntry 62 s 31 (a.b.conn a.x + 2047)
  have p27 : At (a := a) load u27 66 := r26.2
  have v27 : HasWord u27 31 (a.b.conn a.x + 2047) := word_set (validReg _ (by decide)) _
  have r27 := one_load8 e p27 (by decide) (src := 31) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ v27 169 rfl (a.b.conn a.x + 2216) (by rw [BitVec.add_assoc]; rfl)
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r27
  rw [mappedWord (a := a) (s := u27) fit (show bytes a u27 = bytes a s from rfl),read] at r27
  let u28 := regStep load.actualEntry 66 u27 5 (BitVec.ofNat 64 a.x.used)
  have p28 : At (a := a) load u28 70 := r27.2
  have v28 : HasWord u28 5 (BitVec.ofNat 64 a.x.used) := word_set (validReg _ (by decide)) _
  have r28 := one_addi e p28 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v28 1 rfl
  let u29 := regStep load.actualEntry 70 u28 5 (BitVec.ofNat 64 a.x.used + 1)
  have p29 : At (a := a) load u29 72 := r28.2
  have v29 : HasWord u29 5 (BitVec.ofNat 64 a.x.used + 1) := word_set (validReg _ (by decide)) _
  have r29 := one_addi e p29 (by decide) (src := 19) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 2047 rfl
  let u30 := regStep load.actualEntry 72 u29 31 (a.b.conn a.x + 2047)
  have p30 : At (a := a) load u30 76 := r29.2
  have v30 : HasWord u30 31 (a.b.conn a.x + 2047) := word_set (validReg _ (by decide)) _
  have data : HasWord u30 5 (BitVec.ofNat 64 (a.x.used+1)) := by
    rw [BitVec.ofNat_add]
    exact v29.regKeep (by decide)
  have r30 := one_store8 e p30 (by decide) (base := 31) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.conn a.x + 2216) v30 data 169 rfl
    (by rw [BitVec.add_assoc]; rfl) (fieldWrite e field) field.aligned
  let u31 := storeStep load.actualEntry 76 u30 (a.physical (a.b.conn a.x + 2216)) 8
    ((BitVec.ofNat 64 (a.x.used + 1)).setWidth (8*8))
  have p31 : At (a := a) load u31 80 := r30.2
  obtain ⟨frame,mem⟩ := store_at (s := u30) (t := u31) e
    (c.frame.mem p30.frame rfl) p31.frame (fieldWrite e field)
    (off := 76) (w := BitVec.ofNat 64 (a.x.used + 1)) rfl
  obtain ⟨view,spill⟩ := stateWrite (t := u31) e c field (reservedSmall e.input.valid) mem
  refine ⟨u31,?_,⟨frame,view,spill,
      ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,
      ((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,
      ((((c.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,
      ((((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep⟩,?_,((((ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep⟩
  · have run := ((((r26.1.append r27.1).append r28.1).append r29.1).append r30.1)
    simp only [observe,e.width,reg31 v27,reg31 v30,BitVec.add_assoc,List.cons_append,List.nil_append] at run
    unfold reserveSlotLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p31.pc

end Quic.RecordSent.RISCV64
