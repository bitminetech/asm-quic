import Proofs.QuicFrameAckRISCV64RecoveryRun
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64PairSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

open Quic.OnAck.Registered (Batch)

variable {s t : RAMMachine} {m : Bytes} {xs ys : Slots} {next : Address}
    {d : Batch} {loss : DetectLoss.Expected.Input} {es : RecoveryTrace}

theorem recoveryBack (e : Loaded l a) (z : Recovery a)
    (h : Launched a m xs ys .recover s)
    (savedWords : ∀ v ∈ held a, v ∈ xs)
    (ptr : HasWord s 18 (a.b.packet+next))
    (w : Quic.OnAck.RISCV64.Checked (z.invokeAt s) d loss
      (z.grant s h.frame).gone (z.grant s h.frame).detect es t) :
    AtResult (origin := t) l a t 472 ∧ HasWord t 18 (a.b.packet+next) ∧
      (∀ v : Address, untouched .linuxRV a.b v → bytes a t v.toNat = m v.toNat) := by
  have frame : ∀ v, OnAck.Registered.untouched .linuxRV z.b v →
      bytes a t v.toNat = bytes a s v.toNat := w.frame
  obtain ⟨saved,fixed⟩ := z.layout.kept e.geometry (h.bank.restrict savedWords) frame
  obtain ⟨out,result,abi,_,_⟩ := w.effect
  obtain ⟨pc,keep,ram,retains⟩ := abi
  have back : t.regs.get? .PC = some (address l.actualEntry 472) := by
    rw [← e.located.entry]
    exact pc.trans (congrArg some z.ret)
  have after : CallFrame a t t := by
    refine ⟨fun r hr => (h.frame.regs r hr).trans (keep r (fun hv => hr (.inl hv))),
      fun n hn => (h.frame.ram n hn).trans (ram n (z.protect _ hn)),
      h.frame.retains.trans retains,fun _ _ hv => hv⟩
  have stack : HasWord t 2 (a.b.fp .linuxRV) := by
    change t.regs.get? .x2 = some _
    rw [← keep _ (by simp [Quic.OnAck.RISCV64.volatileReg,ScratchRegister])]
    have sp : s.regs.get? .x2 = some (childSP .linuxRV a.b) := h.sp
    have eq : childSP .linuxRV a.b = a.b.fp .linuxRV := by
      change a.b.fp .linuxRV - (0 : Address) = _
      simp
    rw [eq] at sp
    exact sp
  have cursor : HasWord t 18 (a.b.packet+next) := by
    change t.regs.get? .x18 = some _
    rw [← keep _ (by simp [Quic.OnAck.RISCV64.volatileReg,ScratchRegister])]
    exact ptr
  exact ⟨⟨⟨back,after⟩,stack,saved⟩,cursor,fixed⟩

end Quic.FrameAck.RISCV64
