import Proofs.QuicRecordSentRISCV64Length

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

def copySetupLog (p : Buffers) : List Event :=
  [⟨p.entry + 132, 4, []⟩,
   ⟨p.entry + 136, 4, []⟩,
   ⟨p.entry + 140, 4, []⟩,
   ⟨p.entry + 144, 4, [(.write,frameBase p + 120,8)]⟩,
   ⟨p.entry + 146, 2, []⟩]

theorem copySetup (e : Loaded load a) (c : Control a (placed a.b (original a) a.x.header) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 132))
    (ptr : HasWord s 6 (a.b.slot a.x))
    (flags : HasWord s 20 (BitVec.ofNat 64 a.x.flags))
    (count : HasWord s 7 (BitVec.ofNat 64 a.x.count)) :
    ∃ t, Runs a (copySetupLog a.b) s t ∧ Control a (placed a.b (original a) a.x.header) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 148) ∧
      HasWord t 20 (BitVec.ofNat 64 a.x.flags) ∧
      HasWord t 10 (a.b.slot a.x + 24) ∧
      HasWord t 11 (a.b.request + 48) ∧
      HasWord t 12 (a.b.length .linuxRV) ∧
      wordAt (bytes a t) (a.b.length .linuxRV) = BitVec.ofNat 64 a.x.refBytes := by
  have g := e.geometry
  have len := g.length
  have addr := lenPos a.b
  have p47 := c.atPC e (off := 132) pc
  have r47 := one_addi e p47 (by decide) (src := 6) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ptr 24 rfl
  let u48 := regStep load.actualEntry 132 s 10 (a.b.slot a.x + 24)
  have p48 : At (a := a) load u48 136 := r47.2
  have v48 : HasWord u48 10 (a.b.slot a.x + 24) := word_set (validReg _ (by decide)) _
  have r48 := one_addi e p48 (by decide) (src := 18) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (c.request.regKeep (by decide)) 48 rfl
  let u49 := regStep load.actualEntry 136 u48 11 (a.b.request + 48)
  have p49 : At (a := a) load u49 140 := r48.2
  have v49 : HasWord u49 11 (a.b.request + 48) := word_set (validReg _ (by decide)) _
  have r49 := one_slli e p49 (by decide) (src := 7) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((count.regKeep (by decide)).regKeep (by decide)) 4 rfl
  let u50 := regStep load.actualEntry 140 u49 5 (BitVec.ofNat 64 a.x.count <<< 4)
  have p50 : At (a := a) load u50 144 := r49.2
  have v50 : HasWord u50 5 (BitVec.ofNat 64 a.x.count <<< 4) := word_set (validReg _ (by decide)) _
  have p : HasWord u50 2 (frameBase a.b) := (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have w : HasWord u50 5 (BitVec.ofNat 64 a.x.refBytes) := by rw [←refWord]; exact v50
  have ok : canWrite a.b (a.b.length .linuxRV) 8 :=
    ⟨.inr (.inr rfl),len.2.2,.inr len.1⟩
  have r50 := one_store8 e p50 (by decide) (base := 2) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ _ _ p w 120 rfl addr ok len.2.2
  let u51 := storeStep load.actualEntry 144 u50 (a.physical (a.b.length .linuxRV)) 8
    ((BitVec.ofNat 64 a.x.refBytes).setWidth (8*8))
  have p51 : At (a := a) load u51 146 := r50.2
  obtain ⟨fw,mem⟩ := store_at (s := u50) (t := u51) e
    (c.frame.mem p50.frame rfl) p51.frame ok
    (off := 144) (w := BitVec.ofNat 64 a.x.refBytes) rfl
  obtain ⟨view,spill,result⟩ := lengthEffects e c.view c.spill mem
  have r51 := one_addi e p51 (by decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ p.storeKeep 120 rfl
  let u52 := regStep load.actualEntry 146 u51 12 (frameBase a.b + 120)
  have p52 : At (a := a) load u52 148 := r51.2
  have v52 : HasWord u52 12 (frameBase a.b + 120) := word_set (validReg _ (by decide)) _
  have frame : Framed a u52 := fw.mem p52.frame rfl
  have savedLen : HasWord u52 12 (a.b.length .linuxRV) := by rw [←addr]; exact v52
  refine ⟨u52,?_,⟨frame,view,spill,
      ((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)),
      ((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)),
      ((((c.request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)),
      ((((c.conn.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide))⟩,?_,((((flags.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)),
      (((v48.regKeep (by decide)).regKeep (by decide)).storeKeep.regKeep (by decide)),((v49.regKeep (by decide)).storeKeep.regKeep (by decide)),savedLen,result⟩
  · have run := ((((r47.1.append r48.1).append r49.1).append r50.1).append r51.1)
    simp only [observe,e.width,reg2 p,List.cons_append,List.nil_append] at run
    unfold copySetupLog
    rw [e.located.entry]
    exact run
  · rw [e.entry]; exact p52.pc

end Quic.RecordSent.RISCV64
