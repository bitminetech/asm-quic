import Expected.QuicPacketBuildBudget
import Proofs.QuicPacketBuildRISCV64Suffix

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap .linuxRV} {t : RAMMachine} {es : FramesLog}

open Quic.StreamFree.Registered (wordAt written)

variable {ys log : List (Observation FullLog)} {img : Images a d}

theorem Suffix.bound (h : Suffix a d ys) :
    cost (fullCharge .linuxRV) ys ≤
      14360 + 32*a.b.slots.length + AppFrames.Registered.scanBudget a.b.q.arena a.b.slots := by
  unfold Suffix at h
  split at h
  · rw [h]
    exact Nat.zero_le _
  obtain ⟨events,seen,rfl⟩ := h
  have charged : cost (fullCharge .linuxRV)
      [.step (callEvent a.b .frames),.nested .frames (.inr (.inr (.inr events)))] =
      1 + FramesOut.Registered.cost (FramesOut.RISCV64.fullCharge .linuxRV) events := by
    change 1 + (_ + 0) = 1 + _
    rw [Nat.add_zero]
    rfl
  have report (n : Nat) : (reportLog a.b n).length ≤ 8 := by
    unfold reportLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  have pn (n : Nat) : (pnLog a.b n).length ≤ 20 := by exact Nat.le_of_ble_eq_true rfl
  have setup : (framesSetupLog a.b).length ≤ 20 := by exact Nat.le_of_ble_eq_true rfl
  rw [emitRoute,costAppend,costAppend,costAppend,costSteps,costSteps,charged,costSteps]
  have := seen.bound
  have := report (payloadSize a.b (bytes a a.initial))
  have := pn (payloadStart a.b - a.b.start - 4)
  omega

noncomputable def combinedLog (a : Invocation) (ys : List (Observation FullLog)) :=
  (frontRoute FramesLog a ++ ys) ++ (finishLog a.b).map Observation.step

structure Complete {a : Invocation} {d : FrameMap .linuxRV}
    (img : Images a d) (log : List (Observation FullLog)) (t : RAMMachine) : Prop where
  run : Route engine .linuxRV a.b (children img) log a.initial t
  first : First engine .linuxRV a.b (children img) a.initial t
  unique : ∀ u, First engine .linuxRV a.b (children img) a.initial u → t = u
  bound : cost (fullCharge .linuxRV) log ≤ budget a.b
  returned : restores a t
  status : HasWord t 10 0
  sent : Published .linuxRV a.b (bytes a a.initial) (bytes a t) (kept a)
  seen : ∃ ys, Suffix a d ys ∧ log = combinedLog a ys

theorem complete (e : Loaded l a) (img : Images a d) :
    ∃ log t, Complete img log t := by
  obtain ⟨s,front,c,lim⟩ := throughFront e img.space img.zero img.put (framesChildren a d)
  obtain ⟨ys,u,middle,seen,done⟩ := throughSuffix e img c
  obtain ⟨t,exit,regs,out,sent⟩ := throughReturn e done (children img)
  have run : Route engine .linuxRV a.b (children img) (combinedLog a ys) a.initial t :=
    (front.append middle).append exit
  have stop : engine.pc t = some a.b.ret := regs.1
  obtain ⟨first,uniq⟩ := run.complete e.geometry.separate deterministic stop
  refine ⟨_,t,run,first,uniq,?_,regs,out,sent,ys,seen,rfl⟩
  have before : cost (fullCharge .linuxRV) (frontRoute FramesLog a) ≤ 9600 :=
    frontCost (FramesOut.Registered.cost (FramesOut.RISCV64.fullCharge .linuxRV)) e lim
  have after : (finishLog a.b).length ≤ 40 := by exact Nat.le_of_ble_eq_true rfl
  have := seen.bound
  rw [combinedLog,costAppend,costAppend,costSteps,budget]
  omega

end Quic.PacketBuild.RISCV64
