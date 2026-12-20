import Proofs.QuicStreamOutGateProtect
import Expected.QuicStreamOutRISCV64GateImage
import Proofs.QuicStreamOutRISCV64RecordRun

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
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {c : Control} {count : UInt64} {t : RAMMachine}

theorem recordPacket (z : RecordImage a) (s : RAMMachine) (i : Nat) (hi : i < 160) :
    packetAt a.b (byteView (bytes a s)) i =
      StreamRef.RISCV64.physicalByte s (a.physical a.b.packet + BitVec.ofNat 64 i) := by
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

theorem AtRecord.effect (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count)
    (run : StreamRef.RISCV64.run (recordArgs a s) t) :
    Appended a.b c count (bytes a s) (bytes a t) ∧ RecordOnly a.b (bytes a s) (bytes a t) := by
  obtain ⟨grant,backing⟩ := h.granted e z data
  have g := e.geometry
  have loc : (recordArgs a s).lowPhysical = a.physical (refAddress a.b count) ∧
      (recordArgs a s).highPhysical = a.physical (refAddress a.b count+8) := by
    have value : mappedBytes (mapping a s) (a.b.packet+48) 8 = count.toBitVec := h.countWord e data
    simp only [recordArgs,value]
    exact ⟨trivial,trivial⟩
  have gate := data.space
  have out : StreamRef.RISCV64.output := StreamRef.RISCV64.linux_equal.referenceOutput
  have frame : StreamRef.RISCV64.frame := StreamRef.RISCV64.linux_equal.memoryBounds.2
  constructor
  · have result : StreamRef.RISCV64.referenceBytes (recordArgs a s) grant t := out _ grant t run
    unfold StreamRef.RISCV64.referenceBytes at result
    rw [backing,h.countWord e data,h.value e data] at result
    intro i hi
    rw [recordPacket z _ _ hi,result i hi]
    unfold AddRef.append
    change (if _ then _ else if _ then _ else
      StreamRef.RISCV64.physicalByte s (a.physical a.b.packet + BitVec.ofNat 64 i)) = _
    rw [← recordPacket z _ _ hi]
    rfl
  · intro v away
    have lo := g.slotLow gate
    have high := g.slotHigh gate
    have eq := frame _ grant t run (a.physical v).toNat
    rw [loc.1,loc.2] at eq
    specialize eq
      (packetMiss e ⟨by decide,(g.slotAlign gate).1,.inr (.inl lo)⟩ lo away)
      (packetMiss e ⟨by decide,(g.slotAlign gate).2,.inr (.inl high)⟩ high away)
      (packetMiss e (recordCounter g) g.usedRange away)
    rw [rvByte,rvByte,mappedRead,mappedRead,eq];rfl

theorem patchResident (s : RAMMachine) (p w : Address) : RetainsRAM s (patchWord s p w) :=
  RetainsRAM.patchList s p (List.range 8) (fun i => (w >>> (8 * i)).setWidth 8)

theorem recordResident (c : StreamRef.RISCV64.Call) :
    RetainsRAM c.initial (StreamRef.RISCV64.returned c) := by
  have lo := patchResident c.initial c.lowPhysical (StreamRef.RISCV64.lo c)
  have hi := patchResident (patchWord c.initial c.lowPhysical (StreamRef.RISCV64.lo c))
    c.highPhysical (StreamRef.RISCV64.hi c)
  have ct := patchResident (patchWord (patchWord c.initial c.lowPhysical (StreamRef.RISCV64.lo c))
    c.highPhysical (StreamRef.RISCV64.hi c)) c.countPhysical (StreamRef.RISCV64.used c+1)
  exact (lo.trans hi).trans ct

theorem AtRecord.platform (h : AtRecord a m c s) (e : Loaded l a) (z : RecordImage a)
    (data : RecordData a.b m count) :
    let c := recordArgs a s
    let u := StreamRef.RISCV64.returned c
    CallFrame a u := by
  intro c u
  obtain ⟨grant,_⟩ := h.granted e z data
  have g := e.geometry
  have loc : (recordArgs a s).lowPhysical = a.physical (refAddress a.b count) ∧
      (recordArgs a s).highPhysical = a.physical (refAddress a.b count+8) := by
    have value : mappedBytes (mapping a s) (a.b.packet+48) 8 = count.toBitVec := h.countWord e data
    simp only [recordArgs,value]
    exact ⟨trivial,trivial⟩
  have gate := data.space
  have lo : canWrite a.b (refAddress a.b count) 8 :=
    ⟨by decide,(g.slotAlign gate).1,.inr (.inl (g.slotLow gate))⟩
  have hi : canWrite a.b (refAddress a.b count+8) 8 :=
    ⟨by decide,(g.slotAlign gate).2,.inr (.inl (g.slotHigh gate))⟩
  have frame : StreamRef.RISCV64.frame := StreamRef.RISCV64.linux_equal.memoryBounds.2
  have outside := frame c grant u (StreamRef.RISCV64.fetched_retirement grant)
  dsimp only [c] at outside
  rw [loc.1,loc.2] at outside
  refine ⟨?_,?_,h.frame.retains.trans (recordResident c),?_⟩
  · intro reg no
    refine (h.frame.regs reg no).trans (StreamRef.RISCV64.returned_regs c reg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).symm
    all_goals intro eq;subst reg;exact no (by simp [duringCall,volatileReg,ScratchRegister])
  · intro i live
    have miss {v : Address} (ok : canWrite a.b v 8) :
        ∀ j < 8, i ≠ (a.physical v + BitVec.ofNat 64 j).toNat :=
      fun j hj eq => recordApart e ok j hj (eq ▸ live)
    exact (h.frame.ram _ live).trans (outside i (miss lo) (miss hi) (miss (recordCounter g))).symm
  · intro r hr live
    have same : u.regs.get? r = s.regs.get? r := by
      refine StreamRef.RISCV64.returned_regs c r ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals intro bad;subst r;simp at hr
    rw [same]
    exact h.frame.present r hr live

end Quic.StreamOut.RISCV64
