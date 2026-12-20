import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64AddRun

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

variable {fit : representable a.b.q} {t : RAMMachine}

theorem addPacket (z : AddImage a) (s : RAMMachine) (i : Nat) (hi : i < 160) :
    packetAt a.b (byteView (bytes a s)) i =
      AddRef.RISCV64.physicalByte s (a.physical a.b.packet + BitVec.ofNat 64 i) := by
  rw [packetAt,byteView,rvByte,← z.linear _ hi]
  rfl

theorem packetMiss (e : Loaded l a) {v p : Address} (access : canWrite a.b p 8)
    (area : inside a.b.record p 8) (away : ¬ a.b.record.Contains v) :
    ∀ j < 8, (a.physical v).toNat ≠ (a.physical p + BitVec.ofNat 64 j).toNat := by
  intro j hj eq
  rw [← e.writeLinear _ _ access _ hj] at eq
  have same := e.writeInjective _ _ _ access _ hj (BitVec.eq_of_toNat_eq eq.symm)
  apply away
  rw [← same]
  exact offset_in e.geometry.record area hj

theorem AtAdd.effect (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a)
    (run : AddRef.RISCV64.run (addArgs a s) t) :
    Appended a.b fit (bytes a s) (bytes a t) ∧ RecordOnly a.b (bytes a s) (bytes a t) := by
  obtain ⟨grant,backing⟩ := h.granted e z
  have g := e.geometry
  have gate := h.stage.ready.wire.reach.1
  have out : AddRef.RISCV64.output := AddRef.RISCV64.linux_equal.referenceOutput
  have frame : AddRef.RISCV64.frame := AddRef.RISCV64.linux_equal.memoryBounds.2
  constructor
  · have result : AddRef.RISCV64.referenceBytes (addArgs a s) grant t := out _ grant t run
    unfold AddRef.RISCV64.referenceBytes at result
    rw [backing,h.countWord e,h.value e] at result
    intro i hi
    rw [addPacket z _ _ hi,result i hi]
    unfold AddRef.append
    change (if _ then _ else if _ then _ else
      AddRef.RISCV64.physicalByte s (a.physical a.b.packet + BitVec.ofNat 64 i)) = _
    rw [← addPacket z _ _ hi]
    rfl
  · intro v away
    have lo := g.slotLow gate
    have high := g.slotHigh gate
    have eq := frame _ grant t run (a.physical v).toNat
      (packetMiss e ⟨by decide,(g.slotAlign gate).1,.inl lo⟩ lo away)
      (packetMiss e ⟨by decide,(g.slotAlign gate).2,.inl high⟩ high away)
      (packetMiss e (addCounter g) g.usedRange away)
    rw [rvByte,rvByte,mappedRead,mappedRead,eq];rfl

theorem patchResident (s : RAMMachine) (p w : Address) : RetainsRAM s (patchWord s p w) :=
  RetainsRAM.patchList s p (List.range 8) (fun i => (w >>> (8 * i)).setWidth 8)

theorem addResident (c : AddRef.RISCV64.Call) :
    RetainsRAM c.initial (AddRef.RISCV64.returned c) := by
  have lo := patchResident c.initial c.lowPhysical (AddRef.RISCV64.lo c)
  have hi := patchResident (patchWord c.initial c.lowPhysical (AddRef.RISCV64.lo c))
    c.highPhysical (AddRef.RISCV64.hi c)
  have ct := patchResident (patchWord (patchWord c.initial c.lowPhysical (AddRef.RISCV64.lo c))
    c.highPhysical (AddRef.RISCV64.hi c)) c.countPhysical (AddRef.RISCV64.used c+1)
  exact (lo.trans hi).trans ct

theorem AtAdd.platform (h : AtAdd a fit s) (e : Loaded l a) (z : AddImage a) :
    let c := addArgs a s
    let u := AddRef.RISCV64.returned c
    CallFrame a u u := by
  intro c u
  obtain ⟨grant,_⟩ := h.granted e z
  have g := e.geometry
  have gate := h.stage.ready.wire.reach.1
  have lo : canWrite a.b (recordSlot a.b) 8 :=
    ⟨by decide,(g.slotAlign gate).1,.inl (g.slotLow gate)⟩
  have hi : canWrite a.b (recordSlot a.b+8) 8 :=
    ⟨by decide,(g.slotAlign gate).2,.inl (g.slotHigh gate)⟩
  have frame : AddRef.RISCV64.frame := AddRef.RISCV64.linux_equal.memoryBounds.2
  have outside := frame c grant u (AddRef.RISCV64.fetched_retirement grant)
  refine ⟨?_,?_,h.frame.retains.trans (addResident c),.refl _⟩
  · intro reg no
    refine (h.frame.regs reg no).trans (AddRef.RISCV64.returned_regs c reg ?_ ?_ ?_ ?_ ?_ ?_ ?_).symm
    all_goals intro eq;subst reg;exact no (by simp [duringCall,volatileReg,ScratchRegister])
  · intro i live
    have miss {v : Address} (ok : canWrite a.b v 8) :
        ∀ j < 8, i ≠ (a.physical v + BitVec.ofNat 64 j).toNat :=
      fun j hj eq => addApart e ok j hj (eq ▸ live)
    exact (h.frame.ram _ live).trans (outside i (miss lo) (miss hi) (miss (addCounter g))).symm

end Quic.StreamFrame.RISCV64
