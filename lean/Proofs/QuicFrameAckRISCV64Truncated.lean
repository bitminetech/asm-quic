import Proofs.QuicFrameAckRISCV64Publish
import Proofs.QuicFrameAckRISCV64ResultSites
import Proofs.QuicFrameAckRISCV64RestoreFrame
import Proofs.QuicFrameAckOutput

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Baseline (Region Equal)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.TPRead.Registered (readsImage)
open Quic.Lookup (atByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 7000000


open Quic.HeapFree.Registered (Event)


variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}


def truncLog (b : Buffers) : List Event :=
  [⟨address b.entry 490,fetchWidth (address b.entry 490) 490,[]⟩,⟨address b.entry 492,fetchWidth (address b.entry 492) 492,[]⟩]

theorem truncScope (e : Loaded l a) : Scoped .linuxRV a.b (truncLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 490) (by change 490+_ ≤ 536;have := (fw 490).2;omega) (fw 490).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 492) (by change 492+_ ≤ 536;have := (fw 492).2;omega) (fw 492).1 noAccess) ?_
  exact .empty

theorem truncated (e : Loaded l a) (h : AtResult l a s 490) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c
      ((truncLog a.b ++ (resultLog a.b ++ restoreLog a.b)).map Observation.step) s t ∧
      restores a t ∧ HasWord t 10 0 ∧
      bytes a t = finishBytes a.b (bytes a s) 0 7 := by
  have p0 := h.pc
  obtain ⟨mv0,p1⟩ := one_addi e p0 (src := 0) (dst := 5) (by decide +kernel)
    (inst490 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep l.actualEntry 490 s 5 0
  change At (a := a) l u1 492 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 490,
    fetchWidth (address l.actualEntry 490) 490,[]⟩] s u1 at r0
  rw [← e.located.entry] at r0
  obtain ⟨mv1,p2⟩ := one_addi e p1 (src := 0) (dst := 11) (by decide +kernel)
    (inst492 u1 (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 7 rfl
  let u2 := regStep l.actualEntry 492 u1 11 7
  change At (a := a) l u2 494 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 492,
    fetchWidth (address l.actualEntry 492) 492,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.regKeep (by decide)
  have ready : AtResult l a u2 494 := ⟨p2,sp1.regKeep (by decide),h.bank⟩
  have low : HasWord u1 5 0 := word_set (validReg _ (by decide)) _
  have high : HasWord u2 11 7 := word_set (validReg _ (by decide)) _
  obtain ⟨t,tail,abi,status,out⟩ := publish e ready (low.regKeep (by decide)) high c
  have path : Path engine .linuxRV a.b (truncLog a.b) s u2 := r0.append r1
  rw [List.map_append]
  exact ⟨t,(Route.block path (truncScope e)).append tail,abi,status,out⟩

end Quic.FrameAck.RISCV64
