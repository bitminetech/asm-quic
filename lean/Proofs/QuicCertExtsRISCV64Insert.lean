import Proofs.QuicCertExtsInserted
import Proofs.QuicCertExtsRISCV64HalfStore

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



variable {d : Target} {i start : Nat} {critical : Bool}

structure Posted (a : Invocation) (s : RAMMachine) (pc : Nat) (d : Target) (i start : Nat)
    (critical : Bool) : Prop where
  ready : Ready a s pc i (d.count+1)
  limit : HasWord s 20 (BitVec.ofNat 64 d.stop)
  first : HasWord s 23 (BitVec.ofNat 64 d.pos)
  widthWord : HasWord s 24 (BitVec.ofNat 64 d.width)
  packedWord : HasWord s 26 (d.suffix)
  criticalWord : HasWord s 25 ((if critical then 1 else 0))
  lo : HasWord s 14 (BitVec.ofNat 64 start)
  hi : HasWord s 15 (BitVec.ofNat 64 d.stop)

def insertLog (b : Buffers)  (d : Target) : List Event :=
  [⟨b.entry + 408,4,[(.write,rowAt .linuxRV b d.count,2)]⟩,
   ⟨b.entry + 412,4,[(.write,rowAt .linuxRV b d.count + 2,2)]⟩,
   ⟨b.entry + 416,4,[]⟩]

theorem insertScope (e : Loaded load a) {d : Target} (cap : d.count < 292) :
    Scoped .linuxRV a.b (insertLog a.b d) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 408) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,rowAt .linuxRV a.b d.count,2) from .inr (cells g cap).1.scratch))) ?_
  refine Scoped.cons (g.observed (d := 412) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,rowAt .linuxRV a.b d.count + 2,2) from .inr (cells g cap).2.scratch))) ?_
  refine Scoped.cons (g.observed (d := 416) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem insert (e : Loaded load a) (c : Pending a s 408 d i critical)
    (vals : Values s 4 start d.stop) (cap : d.count < 292)
    (pos : d.pos < 2056) (len : d.width ≤ 2048) :
    ∃ t, Runs a (insertLog a.b d) s t ∧ Inserted .linuxRV a.b (bytes a s) (bytes a t) d ∧
      Posted a t 418 d i start critical := by
  have b := c.ready
  have h := b.active
  obtain ⟨left,right⟩ := cells e.geometry cap
  have p148 : At (a := a) load s 408 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have table148 : HasWord s 22 (rowAt .linuxRV a.b d.count) := b.table
  have see148 : reg s .x22 = rowAt .linuxRV a.b d.count := by
    change s.regs.get? .x22 = some (rowAt .linuxRV a.b d.count) at table148
    simp [reg,table148]
  have value148 : HasWord s 23 (BitVec.ofNat 64 d.pos) := c.first
  have grant148 : canWrite a.b (rowAt .linuxRV a.b d.count) 2 :=
    ⟨.inr (.inl rfl),left.aligned,.inr left.scratch⟩
  obtain ⟨r148,p149⟩ := one_store2 e p148 (by decide) (base := 22) (src := 23)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (rowAt .linuxRV a.b d.count) table148 value148 0 rfl (BitVec.add_zero _) grant148 left.aligned
  let u149 := storeStep load.actualEntry 408 s (a.physical (rowAt .linuxRV a.b d.count)) 2
    ((BitVec.ofNat 64 d.pos).setWidth 16)
  change At (a := a) load u149 412 at p149
  obtain ⟨fr148,mem148⟩ := putHalf e (off := 408) (k := d.pos) left (by omega)
    h.frame p149.frame rfl
  have table149 : HasWord u149 22 (rowAt .linuxRV a.b d.count) := b.table.storeKeep
  have see149 : reg u149 .x22 = rowAt .linuxRV a.b d.count := by
    change u149.regs.get? .x22 = some (rowAt .linuxRV a.b d.count) at table149
    simp [reg,table149]
  have value149 : HasWord u149 24 (BitVec.ofNat 64 d.width) := c.widthWord.storeKeep
  have grant149 : canWrite a.b (rowAt .linuxRV a.b d.count + 2) 2 :=
    ⟨.inr (.inl rfl),right.aligned,.inr right.scratch⟩
  obtain ⟨r149,p150⟩ := one_store2 e p149 (by decide) (base := 22) (src := 24)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (rowAt .linuxRV a.b d.count + 2) table149 value149 2 rfl rfl grant149 right.aligned
  let u150 := storeStep load.actualEntry 412 u149 (a.physical (rowAt .linuxRV a.b d.count + 2)) 2
    ((BitVec.ofNat 64 d.width).setWidth 16)
  change At (a := a) load u150 416 at p150
  obtain ⟨fr149,mem149⟩ := putHalf e (off := 412) (k := d.width) right (by omega)
    fr148 p150.frame rfl
  have cursor : HasWord u150 22 (rowAt .linuxRV a.b d.count) := table149.storeKeep
  obtain ⟨r150,p151⟩ := one_addi e p150 (by decide) (src := 22) (dst := 22)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ cursor 4 rfl
  let u151 := regStep load.actualEntry 416 u150 22 (rowAt .linuxRV a.b d.count + 4)
  change At (a := a) load u151 418 at p151
  have run := r148.append (r149.append r150)
  simp only [observe,e.width,List.cons_append,List.nil_append,see148,see149] at run
  have post : Inserted .linuxRV a.b (bytes a s) (bytes a u151) d := by
    change Inserted .linuxRV a.b (bytes a s) (bytes a u150) d
    rw [mem149,mem148]
    exact putRow _ _ _ pos len
  have bank := bank_update e h.bank (post.localChange cap)
  refine ⟨u151,?_,post,⟨⟨?_,fr149.mem p151.frame rfl,?_,bank,?_⟩,?_,?_,?_,?_⟩,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · unfold insertLog;rw [e.link.current];exact run
  · rw [e.link.current];exact p151.pc
  · exact h.stack.storeKeep.storeKeep.regKeep (by decide)
  · exact h.out.storeKeep.storeKeep.regKeep (by decide)
  · exact b.base.storeKeep.storeKeep.regKeep (by decide)
  · exact b.pos.storeKeep.storeKeep.regKeep (by decide)
  · exact b.stop.storeKeep.storeKeep.regKeep (by decide)
  · change HasWord u151 22 (rowAt .linuxRV a.b (d.count+1))
    rw [←rowNext];exact word_set (validReg _ (by decide)) _
  · exact c.limit.storeKeep.storeKeep.regKeep (by decide)
  · exact c.first.storeKeep.storeKeep.regKeep (by decide)
  · exact c.widthWord.storeKeep.storeKeep.regKeep (by decide)
  · exact c.packedWord.storeKeep.storeKeep.regKeep (by decide)
  · exact c.criticalWord.storeKeep.storeKeep.regKeep (by decide)
  · exact vals.firstWord.storeKeep.storeKeep.regKeep (by decide)
  · exact vals.lastWord.storeKeep.storeKeep.regKeep (by decide)

end Quic.CertExts.RISCV64
