import Proofs.QuicOnAckRISCV64Setup
import Proofs.QuicOnAckRISCV64RestoreFrame
import Proofs.QuicOnAckRISCV64TimerSites

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

structure Ending (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (origin : RAMMachine := a.initial) : Prop where
  pc : At (origin := origin) (a := a) l s 720
  sp : HasWord s 2 (a.b.fp .linuxRV)
  bank : Saved .linuxRV a.b (bytes a s) (saved a.initial)

def successLog (b : Buffers) : List Event :=
  [⟨address b.entry 720,fetchWidth (address b.entry 720) 720,[]⟩]

theorem successScope (e : Loaded l a) : Scoped .linuxRV a.b (successLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 720)
    (by change 720 + _ ≤ 752;have := (fw 720).2;omega) (fw 720).1 noAccess) ?_
  exact .empty

def endLog (b : Buffers) := successLog b ++ restoreLog b

theorem finish (e : Loaded l a) (h : Ending l a s) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((endLog a.b).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧ bytes a t = bytes a s := by
  obtain ⟨run,pc⟩ := one_addi e h.pc (src := 0) (dst := 10) (by decide +kernel)
    (inst720 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u := regStep l.actualEntry 720 s 10 0
  have path : Path engine .linuxRV a.b (successLog a.b) s u := by
    have r0 := run.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 720,
      fetchWidth (address l.actualEntry 720) 720,[]⟩] s u at r0
    rw [← e.located.entry] at r0
    exact r0
  have ready : Ready l a u := ⟨pc,h.sp.regKeep (by decide),h.bank⟩
  have status : HasWord u 10 0 := word_set (validReg _ (by decide)) _
  obtain ⟨t,route,done,zero,same⟩ := epilogue e ready c status
  unfold endLog
  rw [List.map_append]
  exact ⟨t,.append (.block path (successScope e)) route,done,zero,same⟩

end Quic.OnAck.RISCV64
