import Proofs.QuicAppFramesIndexReplay
import Proofs.QuicStreamAtRV
import Proofs.QuicAppFramesRISCV64IndexGrant

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.Baseline (Equal)

open Quic.StreamFree.Registered (wordAt)
variable {x : Slot} {m : Bytes}

structure IndexResult (x : Slot) (a : Invocation) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (resume a.b .lookup)
  kept : ∀ q : Register, q ≠ .PC → q ≠ .nextPC → q ≠ .x10 → q ≠ .x13 → q ≠ .x14 → q ≠ .x15 →
    t.regs.get? q = s.regs.get? q
  memory : t.mem = (patchWord s (a.physical (indexOutput .linuxRV a.b))
    (BitVec.ofNat 64 (a.b.streamOffset x.index))).mem
  status : t.regs.get? .x10 = some 0
  present : RetainsRegs s t

open StreamAt.RISCV64 in
theorem indexPreserves (p : StreamAt.RISCV64.CallState) :
    RetainsRegs p.entry (StreamAt.RISCV64.call8 p) := by
  have step (u : RAMMachine) (pc : Address) (q : Register) (v : RegisterType q)
      (prev : RetainsRegs p.entry u) : RetainsRegs p.entry (advance u pc q v) :=
    ((prev.set _ _).set _ _).set _ _
  have first : RetainsRegs p.entry (call5 p) := by
    iterate 5 (apply step)
    exact .refl _
  have store : RetainsRegs p.entry (call6 p) :=
    ((first.set _ _).wordStore _ _).set _ _
  have last : RetainsRegs p.entry (call7 p) := step _ _ _ _ store
  exact ((last.set _ _).set _ _).set _ _

theorem runIndex (e : Loaded l a) (img : IndexImage a) (rest : Children RAMMachine)
    (h : AtLookup a m x s) (hx : x ∈ a.b.slots)
    (val : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table) :
    ∃ t, Route engine .linuxRV a.b (indexChildren a rest)
      [.nested .index (.inl (indexLog .linuxRV a.b a.calls))] s t ∧ IndexResult x a s t := by
  obtain ⟨c,init,map,phys,tab,inp,dst,stack,v,w,entry⟩ := h.granted e img hx val
  let load := a.calls (indexSite .linuxRV)
  let state : StreamAt.RISCV64.State := ⟨c,s⟩
  have ret : resume a.b .lookup = load.actualCall + 4 := resume_eq e _
  have key : StreamAt.RISCV64.registered.publicKey load state = indexKey .linuxRV a.b a.calls := by
    change StreamAt.Registered.Public.mk load.actualEntry c.p.tablePtr c.p.indexPtr c.p.output
      c.stack (load.actualCall + 4) = _
    have dest : load.actualEntry = a.b.child .index := indexTarget e.located
    rw [tab,inp,dst,stack,dest];rfl
  obtain ⟨t,run,status,⟨pc,kept⟩,post,safe⟩ :=
    indexReplay StreamAt.RISCV64.registered StreamAt.RISCV64.linux_equal load state entry
  have ran : indexRun s t.machine := run.2.1
  have same : t.machine = StreamAt.RISCV64.call8 c.p := by
    have other := (StreamAt.RISCV64.replayAt load state entry).1.2.1
    have eq := ran.symm.trans other
    injection eq
  have keep : RetainsRegs s t.machine := by
    have keep := indexPreserves c.p
    rw [init] at keep
    rw [same]
    exact keep
  have output : t.machine.mem = (patchWord s c.p.physical (StreamAt.result
      (mappedBytes c.mapping c.p.tablePtr 8) (mappedBytes c.mapping c.p.indexPtr 8))).mem := post.1
  rw [← c.table,← c.index,phys,v,w,indexResult e.geometry] at output
  have cert : StreamAt.RISCV64.registered.fetched load state (indexLog .linuxRV a.b a.calls)
      ⟨c,t.machine⟩ := by
    rw [indexLog,← key]
    exact ⟨rfl,run.2⟩
  refine ⟨t.machine,.call .index (Call.lookup.present _) h.pc ran
      ⟨c,init,map,phys,entry,cert,safe⟩ ?_,by rw [ret];exact pc,kept,output,status,keep⟩
  intro u alt
  change indexRun s u at alt
  have eq := ran.symm.trans alt
  injection eq

end Quic.AppFrames.RISCV64
