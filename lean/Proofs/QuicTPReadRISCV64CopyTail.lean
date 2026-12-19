import Proofs.QuicTPReadRISCV64CopyFrame

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


abbrev readerChildren (a : Invocation) := decodedChildren a (cidChildren a (copyChildren a))

def copyTrace (b : Buffers) (cur : Address) : CopyTrace :=
  Quic.Copy.RISCV64.traceAt (copyKey .linuxRV b cur (copyResume b))

open Quic.Copy.RISCV64 (callEvents Snapshot RegistersPreserved)

theorem CopyArrived.execute (h : CopyArrived a s cur last wire q) (e : Loaded l a)
    (z : CopyGrant a) (seg : Segment a.b (bytes a a.initial) cur last v) (sz : v.length = 16)
    (aligned : tokenMask .linuxRV a.b cur = 0) :
    ∃ t, Route engine .linuxRV a.b (readerChildren a)
        [.nested .copy (.inr (.inr (copyTrace a.b cur)))] s t ∧
      (copyTrace a.b cur).length ≤ 121 ∧
      t.regs.get? .PC = some (copyResume a.b) ∧ RegistersPreserved s t ∧
      Snapshot (copyInput a s cur).call (mapping a s) a.physical t := by
  have ready := h.certify e z seg sz aligned
  have ret := (copyBinding e).2.1
  let input := copyInput a s cur
  have key := h.keyEq e
  have num : (input.call.remaining input.map).toNat = 16 := h.size e
  obtain ⟨t,run,len,pc,zero,mem,regs⟩ :=
    Quic.Copy.RISCV64.callObserved input.call input.map input.physicalAt
      (Quic.Copy.Registered.continuation (copyCall a)) ready.ready ready.targetEven ready.loan ready.placement
  have endPC : t.regs.get? .PC = some (copyResume a.b) := pc.trans (congrArg some ret)
  have trace : copyTrace a.b cur = (callEvents input.call input.map).map Quic.Copy.RISCV64.registeredAccess := by
    rw [copyTrace,← key];rfl
  have length : (copyTrace a.b cur).length ≤ 121 := by
    rw [trace,List.length_map]
    rw [num] at len
    exact len
  have witness : copyWitness a s t (copyTrace a.b cur) := by
    refine ⟨tokenSite,rfl,input,rfl,rfl,rfl,num,ready,⟨?_,rfl,run⟩,pc,regs,zero,length⟩
    rw [copyTrace,← key];rfl
  have exec : copyReturn a s t := by
    refine ⟨_,h.returning,_,run,endPC,?_⟩
    intro ev inside hit
    have access := Quic.Copy.RISCV64.callerTrace _ ready.geometry
      (Quic.Copy.RISCV64.registeredAccess ev) (List.mem_map.mpr ⟨ev,inside,rfl⟩)
    have site : (Quic.Baseline.Region.mk (a.b.child .copy) 50).Contains ev.pc := access.1
    apply z.code.outside
    rw [← hit]
    exact ⟨site.1,Nat.lt_of_lt_of_le site.2 (Nat.add_le_add_left (by decide : 50 ≤ 52) _)⟩
  exact ⟨t,.call .copy copyPresent h.pc exec witness (fun _ x => copyUnique exec x),length,endPC,regs,mem⟩

end Quic.TPRead.RISCV64
