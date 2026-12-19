import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Activate

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

structure Destination (a : Invocation) (h : Prefix) (d : Controls) (id : Nat) (m : Bytes)
    (off : Nat) (s : RAMMachine) : Prop where
  plan : Planned a h d id m s
  dst : HasWord s 10 (slotBase a.b + BitVec.ofNat 64 off)

def currentLog (p : Buffers) : List Event :=
  [⟨p.entry + 248, 4, []⟩]

theorem currentTarget (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Planned a h d id m s) (p84 : At (a := a) load s 248) :
    ∃ t, Runs a (currentLog a.b) s t ∧
      Destination a h d id m 104 t ∧ At (a := a) load t 252 := by
  have c := q.base
  obtain ⟨r84,p85⟩ := one_addi e p84 (by decide) (src := 9) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ q.conn 104 rfl
  let u85 := regStep load.actualEntry 248 s 10 (slotBase a.b + 104)
  change At (a := a) load u85 252 at p85
  have w84 : HasWord u85 10 (slotBase a.b + 104) := word_set (validReg _ (by decide)) _
  have run := r84
  refine ⟨u85,?_,⟨⟨⟨c.frame.mem p85.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide))⟩,(q.conn).regKeep (by decide),(q.src).regKeep (by decide),(q.output).regKeep (by decide),(q.next).regKeep (by decide),(q.seq).regKeep (by decide),(q.prior).regKeep (by decide),(q.len).regKeep (by decide),(q.queued).regKeep (by decide),(q.live).regKeep (by decide),(q.spare).regKeep (by decide),q.init.write⟩,w84⟩,p85⟩
  · simpa only [observe,currentLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def spareLog (p : Buffers) : List Event :=
  [⟨p.entry + 364, 4, []⟩]

theorem spareTarget (e : Loaded load a) {h : Prefix} {d : Controls} {id : Nat} {m : Bytes}
    (q : Planned a h d id m s) (p117 : At (a := a) load s 364) :
    ∃ t, Runs a (spareLog a.b) s t ∧
      Destination a h d id m 160 t ∧ At (a := a) load t 368 := by
  have c := q.base
  obtain ⟨r117,p118⟩ := one_addi e p117 (by decide) (src := 9) (dst := 10)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ q.conn 160 rfl
  let u118 := regStep load.actualEntry 364 s 10 (slotBase a.b + 160)
  change At (a := a) load u118 368 at p118
  have w117 : HasWord u118 10 (slotBase a.b + 160) := word_set (validReg _ (by decide)) _
  have run := r117
  refine ⟨u118,?_,⟨⟨⟨c.frame.mem p118.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide))⟩,(q.conn).regKeep (by decide),(q.src).regKeep (by decide),(q.output).regKeep (by decide),(q.next).regKeep (by decide),(q.seq).regKeep (by decide),(q.prior).regKeep (by decide),(q.len).regKeep (by decide),(q.queued).regKeep (by decide),(q.live).regKeep (by decide),(q.spare).regKeep (by decide),q.init.write⟩,w117⟩,p118⟩
  · simpa only [observe,spareLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
