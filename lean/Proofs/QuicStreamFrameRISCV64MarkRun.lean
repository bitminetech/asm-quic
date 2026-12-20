import Proofs.QuicElicitRVBaseline
import Expected.QuicStreamFrameRISCV64MarkCall
import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64MarkGrant

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {fit : representable a.b.q}

open Quic.Elicit.RISCV64 (registered)

structure MarkPost (a : Invocation) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (resume a.b .elicit)
  regs : ∀ i : Register, i ≠ .PC → i ≠ .nextPC → i ≠ .x10 → i ≠ .x5 → t.regs.get? i = s.regs.get? i
  status : t.regs.get? .x10 = some 0
  store : t.mem = (patchWord s (a.physical (a.b.packet+40)) (Elicit.mark a.b.q.gate.packetFlags.toBitVec)).mem
  frame : ∀ v, (∀ i < 8, v ≠ (a.physical (a.b.packet+40) + BitVec.ofNat 64 i).toNat) →
    t.mem[v]? = s.mem[v]?
  flags : ∀ i < 8, t.mem[(a.physical (a.b.packet+40) + BitVec.ofNat 64 i).toNat]? =
    some (AddRef.littleEndianByte (Elicit.mark a.b.q.gate.packetFlags.toBitVec) i)

theorem AtMark.run (h : AtMark a fit s) (e : Loaded l a) (z : MarkImage a) :
    ∃ t, markRun s t ∧ (markChildren a).witness .mark s t (markLog .linuxRV a.b a.calls) ∧
      (∀ v, markRun s v → t = v) ∧ MarkPost a s t := by
  obtain ⟨c,entry,map,phys,flags,top,grant⟩ := h.granted e z
  let d := a.calls (markSite .linuxRV)
  let u : Elicit.RISCV64.State := ⟨c,s⟩
  have eq : Quic.Baseline.Equal registered.Requirements := Elicit.RISCV64.linux_equal
  have exec : registered.Execution := eq.terminationAndBounds
  obtain ⟨⟨c',t⟩,run⟩ := exec.1 d u grant
  have same : c' = c := run.1
  subst c'
  have key : registered.publicKey d u = markKey .linuxRV a.b a.calls := by
    change Quic.Put24.Contract.Public.mk d.actualEntry c.p.flags c.p.flags c.stack (d.actualCall+4) = _
    rw [flags,top,show d.actualEntry = _ from markTarget e.located]
    rfl
  rw [key] at run
  have bounds : registered.All (fun l s _ => Elicit.Registered.Footprint .linuxRV
      (registered.publicKey l s)) := eq.memoryBounds
  have abi : registered.All registered.returned := eq.callingConvention.2
  have output : registered.All (fun _ s t => registered.Output s t) := eq.referenceOutput
  have status : registered.All (fun _ _ t => registered.status t = some Elicit.status) := eq.referenceStatus
  have raw : markRun s t := run.2.1
  refine ⟨t,raw,⟨rfl,c,entry,map,phys,grant,run,bounds d u _ _ grant run⟩,?_,?_⟩
  · intro v alt
    unfold markRun at raw alt
    exact (EStateM.Result.ok.inj (raw.symm.trans alt)).2
  obtain ⟨pc,regs⟩ := abi d u _ _ grant run
  obtain ⟨store,frame,bytes⟩ := output d u _ _ grant run
  have prior : registered.word u = Elicit.mark a.b.q.gate.packetFlags.toBitVec := by
    change Elicit.mark (mappedBytes c.mapping c.p.flags 8) = _
    rw [map,flags,h.flagWord e]
  rw [prior] at store bytes
  simp only [registered,u] at store frame bytes
  rw [phys] at store frame bytes
  have back : resume a.b .elicit = d.actualCall+4 := resume_eq e .elicit
  exact ⟨pc.trans (congrArg some back.symm),regs,status d u _ _ grant run,store,frame,bytes⟩

end Quic.StreamFrame.RISCV64
