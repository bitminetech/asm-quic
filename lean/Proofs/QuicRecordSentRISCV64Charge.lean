import Proofs.QuicRecordSentRISCV64FlagTests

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

def chargeLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 164, 4, [(.read,p.conn x + 2224,8)]⟩,
   ⟨p.entry + 168, 4, [(.read,p.request + 40,8)]⟩,
   ⟨p.entry + 172, 4, []⟩,
   ⟨p.entry + 174, 4, []⟩,
   ⟨p.entry + 178, 4, [(.write,p.conn x + 2224,8)]⟩]

theorem charge (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.copied) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 160))
    (flags : HasWord s 20 (BitVec.ofNat 64 a.x.flags)) (yes : a.x.inFlight) :
    ∃ t, Runs a (chargeLog a.b a.x) s t ∧ Control a (placed a.b (original a) ((Write.mk (a.x.conn + 2224) 8 (a.x.flight + a.x.size)).apply a.x.copied)) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 182) ∧
      HasWord t 20 (BitVec.ofNat 64 a.x.flags) := by
  have g := e.geometry
  have field : Field a.b (a.b.conn a.x + 2224) (a.x.conn + 2224) := e.input.connField g (d := 2224) (by decide) (by decide)
  have input := g.requestWord (d := 40) (by decide) (by decide)
  have read : wordAt (bytes a s) (a.b.conn a.x + 2224) = BitVec.ofNat 64 a.x.flight := by
    rw [field.read g c.view,flightRead e.input.valid]
  have packet : wordAt (bytes a s) (a.b.request + 40) = BitVec.ofNat 64 a.x.size :=
    e.input.requestRead g c.view (d := 40) (by decide) (by decide)
  have fit : (a.b.request + 40).toNat + 8 ≤ 2^64 := subvalid g.event input.hit
  have bound := e.input.valid.room yes
  have p55 := c.atPC e (off := 160) pc
  have r55 := one_addi e p55 (by decide) (src := 19) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ c.conn 2047 rfl
  let u56 := regStep load.actualEntry 160 s 31 (a.b.conn a.x + 2047)
  have p56 : At (a := a) load u56 164 := r55.2
  have v56 : HasWord u56 31 (a.b.conn a.x + 2047) := word_set (validReg _ (by decide)) _
  have r56 := one_load8 e p56 (by decide) (src := 31) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ v56 177 rfl (a.b.conn a.x + 2224) (by rw [BitVec.add_assoc]; rfl)
    ⟨.inr (.inr rfl),field.aligned,(.inr (.inl field.hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r56
  rw [mappedWord (a := a) (s := u56) (field.fit g) (show bytes a u56 = bytes a s from rfl),read] at r56
  let u57 := regStep load.actualEntry 164 u56 5 (BitVec.ofNat 64 a.x.flight)
  have p57 : At (a := a) load u57 168 := r56.2
  have v57 : HasWord u57 5 (BitVec.ofNat 64 a.x.flight) := word_set (validReg _ (by decide)) _
  have req : HasWord u57 18 a.b.request := ((c.request.regKeep (by decide)).regKeep (by decide))
  have r57 := one_load8 e p57 (by decide) (src := 18) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ req 40 rfl (a.b.request + 40) rfl
    ⟨.inr (.inr rfl),input.aligned,(.inl input.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r57
  rw [mappedWord (a := a) (s := u57) fit (show bytes a u57 = bytes a s from rfl),packet] at r57
  let u58 := regStep load.actualEntry 168 u57 6 (BitVec.ofNat 64 a.x.size)
  have p58 : At (a := a) load u58 172 := r57.2
  have v58 : HasWord u58 6 (BitVec.ofNat 64 a.x.size) := word_set (validReg _ (by decide)) _
  have r58 := one_add e p58 (by decide) (lhs := 5) (rhs := 6) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (v57.regKeep (by decide)) v58 rfl
  let u59 := regStep load.actualEntry 172 u58 5 (BitVec.ofNat 64 a.x.flight + BitVec.ofNat 64 a.x.size)
  have p59 : At (a := a) load u59 174 := r58.2
  have v59 : HasWord u59 5 (BitVec.ofNat 64 a.x.flight + BitVec.ofNat 64 a.x.size) := word_set (validReg _ (by decide)) _
  have r59 := one_addi e p59 (by decide) (src := 19) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 2047 rfl
  let u60 := regStep load.actualEntry 174 u59 31 (a.b.conn a.x + 2047)
  have p60 : At (a := a) load u60 178 := r59.2
  have v60 : HasWord u60 31 (a.b.conn a.x + 2047) := word_set (validReg _ (by decide)) _
  have data : HasWord u60 5 (BitVec.ofNat 64 (a.x.flight+a.x.size)) := by
    rw [BitVec.ofNat_add]
    exact v59.regKeep (by decide)
  have r60 := one_store8 e p60 (by decide) (base := 31) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ (a.b.conn a.x + 2224) v60 data 177 rfl
    (by rw [BitVec.add_assoc]; rfl) (fieldWrite e field) field.aligned
  let u61 := storeStep load.actualEntry 178 u60 (a.physical (a.b.conn a.x + 2224)) 8
    ((BitVec.ofNat 64 (a.x.flight + a.x.size)).setWidth (8*8))
  have p61 : At (a := a) load u61 182 := r60.2
  obtain ⟨frame,mem⟩ := store_at (s := u60) (t := u61) e
    (c.frame.mem p60.frame rfl) p61.frame (fieldWrite e field)
    (off := 178) (w := BitVec.ofNat 64 (a.x.flight + a.x.size)) rfl
  obtain ⟨view,spill⟩ := stateWrite (t := u61) e c field (bound) mem
  refine ⟨u61,?_,⟨frame,view,spill,
      (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,
      (((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,
      (((((c.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep,
      (((((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep⟩,?_,(((((flags.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep⟩
  · have run := (((((r55.1.append r56.1).append r57.1).append r58.1).append r59.1).append r60.1)
    simp only [observe,e.width,reg31 v56,reg18 req,reg31 v60,BitVec.add_assoc,List.cons_append,List.nil_append] at run
    unfold chargeLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p61.pc

end Quic.RecordSent.RISCV64
