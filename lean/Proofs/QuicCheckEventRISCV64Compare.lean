import Proofs.QuicCheckEventRISCV64Prepare

noncomputable section
namespace Quic.CheckEvent.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


set_option linter.unusedSimpArgs false
open Sail.ConcurrencyInterfaceV1.PreSail


def jumped (c : Call) (s : RAMMachine) (fall dest : Nat) (taken : Bool) :=
  let q := phase c s fall
  if taken then setReg (phase c q dest) .PC (atByte c.g.d.a.entry dest)
  else setReg q .PC (atByte c.g.d.a.entry fall)

theorem Live.jumpedAt (h : Live c s) (fall dest : Nat) (taken : Bool) :
    Live c (jumped c s fall dest taken) := by
  have pc (q : RAMMachine) (k : Nat) (ready : Live c q) :
      Live c (setReg (phase c q k) .PC (atByte c.g.d.a.entry k)) := by
    refine ⟨(ready.kept.phaseAt k).set .PC _ (by simp [scratch]),?_,ready.lr,?_,?_,?_⟩
    all_goals simp (disch := decide) only [phase,setReg,read_put_other,
      ready.sp,ready.event,ready.room,ready.output]
  cases taken
  · exact pc s fall h
  · apply pc (phase c s fall)
    refine ⟨h.kept.phaseAt fall,?_,h.lr,?_,?_,?_⟩
    all_goals simp (disch := decide) only [phase,setReg,read_put_other,
      h.sp,h.event,h.room,h.output]

end Quic.CheckEvent.RVBody
