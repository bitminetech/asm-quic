import Proofs.QuicRecordSentRISCV64SelectSpace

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
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def incSpaceLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 206, 4, [(.read,p.selected x + 488,8)]⟩,
   ⟨p.entry + 210, 2, []⟩,
   ⟨p.entry + 212, 4, [(.write,p.selected x + 488,8)]⟩]

theorem incSpace (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.accounted) s)
    (savedFlags : HasWord s 20 (BitVec.ofNat 64 a.x.flags))
    (pc : s.regs.get? .PC = some (address (buffers a).entry 206))
    (ptr : HasWord s 6 (a.b.selected a.x)) (yes : a.x.eliciting) :
    ∃ t, Runs a (incSpaceLog a.b a.x) s t ∧ Control a (placed a.b (original a) a.x.incremented) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 216) ∧
      HasWord t 6 (a.b.selected a.x) ∧
      HasWord t 20 (BitVec.ofNat 64 a.x.flags) := by
  have g := e.geometry
  have field : Field a.b (a.b.selected a.x + 488) (a.x.base + 488) :=
    e.input.spaceField g (d := 488) (by decide) (by decide)
  have input := field
  have read : wordAt (bytes a s) (a.b.selected a.x + 488) = BitVec.ofNat 64 a.x.outstanding := by
    rw [input.read g c.view,outstandingRead e.input.valid]
  have fit : (a.b.selected a.x + 488).toNat + 8 ≤ 2^64 := input.fit g
  have p68 := c.atPC e (off := 206) pc
  have align := input.aligned
  have hit := input.hit
  have r68 := one_load8 e p68 (by decide) (src := 6) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 488 rfl (a.b.selected a.x + 488) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r68
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),read] at r68
  let u69 := regStep load.actualEntry 206 s 5 (BitVec.ofNat 64 a.x.outstanding)
  have p69 : At (a := a) load u69 210 := r68.2
  have v69 : HasWord u69 5 (BitVec.ofNat 64 a.x.outstanding) := word_set (validReg _ (by decide)) _
  have r69 := one_addi e p69 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v69 1 rfl
  let u70 := regStep load.actualEntry 210 u69 5 (BitVec.ofNat 64 a.x.outstanding + 1)
  have p70 : At (a := a) load u70 212 := r69.2
  have v70 : HasWord u70 5 (BitVec.ofNat 64 a.x.outstanding + 1) := word_set (validReg _ (by decide)) _
  have data : HasWord u70 5 (BitVec.ofNat 64 (a.x.outstanding+1)) := by
    rw [BitVec.ofNat_add]
    exact v70
  have wp : HasWord u70 6 (a.b.selected a.x) := ((ptr.regKeep (by decide)).regKeep (by decide))
  have r70 := one_store8 e p70 (by decide) (base := 6) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.selected a.x + 488) wp data 488 rfl
    rfl (fieldWrite e field) field.aligned
  let u71 := storeStep load.actualEntry 212 u70 (a.physical (a.b.selected a.x + 488)) 8
    ((BitVec.ofNat 64 (a.x.outstanding + 1)).setWidth (8*8))
  have p71 : At (a := a) load u71 216 := r70.2
  obtain ⟨frame,mem⟩ := store_at (s := u70) (t := u71) e
    (c.frame.mem p70.frame rfl) p71.frame (fieldWrite e field)
    (off := 212) (w := BitVec.ofNat 64 (a.x.outstanding + 1)) rfl
  obtain ⟨view,spill⟩ := stateWrite (t := u71) e c field (e.input.valid.roomEliciting yes) mem
  refine ⟨u71,?_,⟨frame,view,spill,
      ((c.sp.regKeep (by decide)).regKeep (by decide)).storeKeep,
      ((c.state.regKeep (by decide)).regKeep (by decide)).storeKeep,
      ((c.request.regKeep (by decide)).regKeep (by decide)).storeKeep,
      ((c.conn.regKeep (by decide)).regKeep (by decide)).storeKeep⟩,?_,wp.storeKeep,
      ((savedFlags.regKeep (by decide)).regKeep (by decide)).storeKeep⟩
  · have run := ((r68.1.append r69.1).append r70.1)
    simp only [observe,e.width,reg6 wp,reg6 ptr,List.cons_append,List.nil_append] at run
    unfold incSpaceLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p71.pc

end Quic.RecordSent.RISCV64
