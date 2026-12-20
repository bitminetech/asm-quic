import Proofs.QuicStreamIndexRV
import Proofs.QuicStreamOutRISCV64IndexGrant

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.Baseline (Equal)

def lookupKey (b : Buffers) : StreamIndex.Registered.Public :=
  ⟨b.child .index,tablePtr b,indexInput .linuxRV b,indexOutput .linuxRV b,
    childSP .linuxRV b,resume b .lookup⟩

def lookupTrace (b : Buffers) := StreamIndex.Registered.trace .linuxRV (lookupKey b)

theorem lookupLength (b : Buffers) : (lookupTrace b).length = 10 := rfl

structure IndexResult (a : Invocation) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (resume a.b .lookup)
  kept : ∀ q : Register, q ≠ .PC → q ≠ .nextPC → q ≠ .x10 → q ≠ .x13 → q ≠ .x14 → q ≠ .x15 →
    t.regs.get? q = s.regs.get? q
  memory : t.mem = (patchWord s (a.physical (indexOutput .linuxRV a.b))
    (a.b.q.slot.toBitVec.setWidth 64)).mem
  status : t.regs.get? .x10 = some 0
  present : RetainsRegs s t

open StreamIndex.RISCV64 in
theorem indexPreserves (p : StreamIndex.RISCV64.CallState) :
    RetainsRegs p.entry (StreamIndex.RISCV64.call10 p) := by
  have step (u : RAMMachine) (pc : Address) (q : Register) (v : RegisterType q)
      (prev : RetainsRegs p.entry u) : RetainsRegs p.entry (advance u pc q v) :=
    ((prev.set _ _).set _ _).set _ _
  have first : RetainsRegs p.entry (call7 p) := by
    iterate 7 (apply step)
    exact .refl _
  have store : RetainsRegs p.entry (call8 p) :=
    ((first.set _ _).wordStore _ _).set _ _
  have last : RetainsRegs p.entry (call9 p) := step _ _ _ _ store
  exact ((last.set _ _).set _ _).set _ _

theorem indexDeterministic {s t u : RAMMachine} {es zs : List StreamIndex.Registered.TraceEvent}
    (left : indexRun a s es t) (right : indexRun a s zs u) : t = u := by
  cases left.1.symm.trans right.1
  rfl

theorem runIndex (e : Loaded l a) (img : IndexImage a) (rest : Children RAMMachine)
    (h : LiveIndex a s) :
    ∃ t, Route engine .linuxRV a.b (indexChild a rest)
      [.nested .index (.inl (lookupTrace a.b))] s t ∧ IndexResult a s t ∧
      StreamIndex.Registered.Footprint .linuxRV (lookupKey a.b) := by
  obtain ⟨c,init,map,stack,entry,grant⟩ := grantIndex e img h
  let load := a.calls (indexSite .linuxRV)
  let state : StreamIndex.RISCV64.State := ⟨c,s⟩
  have ret : resume a.b .lookup = load.actualCall + 4 := resume_eq e _
  have key : StreamIndex.RISCV64.registered.publicKey load state = lookupKey a.b := by
    change StreamIndex.Registered.Public.mk load.actualEntry c.p.tablePtr c.p.indexPtr c.p.output
      c.stack (load.actualCall + 4) = _
    have dest : a.b.child .index = load.actualEntry := indexTarget e
    rw [init,stack,← ret,← dest]; rfl
  obtain ⟨t,run,status,⟨pc,kept⟩,post,safe⟩ :=
    indexReplay StreamIndex.RISCV64.registered StreamIndex.RISCV64.linux_equal load state entry
  rw [key] at run safe
  have ran : indexRun a s (lookupTrace a.b) t.machine := ⟨run.2.1,c,run.2.2.1⟩
  have same : t.machine = StreamIndex.RISCV64.call10 c.p := by
    have other := (StreamIndex.RISCV64.replayAt load state entry).1.2.1
    have eq := ran.1.symm.trans other
    injection eq
  have keep : RetainsRegs s t.machine := by
    rw [same,init]
    exact indexPreserves (indexState a s)
  have output : t.machine.mem = (patchWord s c.p.physical (StreamIndex.result
      (mappedBytes c.mapping c.p.tablePtr 8) (mappedBytes c.mapping c.p.indexPtr 8))).mem := post.1
  rw [← c.table,← c.index,init] at output
  change t.machine.mem = (patchWord s (a.physical (indexOutput .linuxRV a.b))
    (StreamIndex.result (BitVec.ofNat 64 a.b.table) (BitVec.ofNat 64 a.b.streamOffset))).mem at output
  rw [e.geometry.inverse] at output
  refine ⟨t.machine,.call .index (Call.lookup.present _) h.pc ⟨_,ran⟩ ⟨grant,ran⟩ ?_,
    ⟨by rw [ret];exact pc,kept,output,status,keep⟩,safe⟩
  rintro u ⟨xs,other⟩
  exact indexDeterministic ran other

end Quic.StreamOut.RISCV64
