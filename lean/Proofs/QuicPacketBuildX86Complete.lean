import Expected.QuicPacketBuildBudget
import Proofs.QuicPacketBuildX86Suffix

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile} {t : Cpu} {es : FramesLog}

open Quic.StreamFree.Registered (wordAt written)
open Quic.TPWrite.X86_64 (read_word)

variable {ys log : List (Observation FullLog)} {img : Images a d}

theorem Suffix.bound (h : Suffix a d ys) :
    cost (fullCharge os.profile) ys ≤
      14360 + 32*a.b.slots.length + AppFrames.Registered.scanBudget a.b.q.arena a.b.slots := by
  unfold Suffix at h
  split at h
  · rw [h]
    exact Nat.zero_le _
  obtain ⟨events,seen,rfl⟩ := h
  have charged : cost (fullCharge os.profile)
      [.step (callEvent os.profile a.b .frames),.nested .frames (.inr (.inr (.inr events)))] =
      1 + FramesOut.Registered.cost (FramesOut.X86_64.fullCharge os.profile) events := by
    change 1 + (_ + 0) = 1 + _
    rw [Nat.add_zero]
    rfl
  have report (n : Nat) : (reportLog a.b n os.profile).length ≤ 8 := by
    unfold reportLog
    split <;> exact Nat.le_of_ble_eq_true rfl
  have pn (n : Nat) : (pnLog os.profile a.b n).length ≤ 20 := by exact Nat.le_of_ble_eq_true rfl
  have setup : (framesSetupLog os.profile a.b).length ≤ 20 := by exact Nat.le_of_ble_eq_true rfl
  rw [emitRoute,costAppend,costAppend,costAppend,costSteps,costSteps,charged,costSteps]
  have := seen.bound
  have := report (payloadSize a.b (bytes a.initial.mem))
  have := pn (payloadStart a.b - a.b.start - 4)
  omega

noncomputable def combinedLog (a : Invocation os) (ys : List (Observation FullLog)) :=
  (frontRoute FramesLog a ++ ys) ++ (finishLog os.profile a.b).map Observation.step

structure Complete {a : Invocation os} {d : FrameMap os.profile}
    (img : Images a d) (log : List (Observation FullLog)) (t : Cpu) : Prop where
  run : Route engine os.profile a.b (children img) log a.initial t
  first : First engine os.profile a.b (children img) a.initial t
  unique : ∀ u, First engine os.profile a.b (children img) a.initial u → t = u
  bound : cost (fullCharge os.profile) log ≤ budget a.b
  returned : restores a t
  status : t.regs.rax = 0
  sent : Published os.profile a.b (bytes a.initial.mem) (bytes t.mem) (kept a)
  seen : ∃ ys, Suffix a d ys ∧ log = combinedLog a ys

theorem complete (e : Loaded l a) (img : Images a d) :
    ∃ log t, Complete img log t := by
  obtain ⟨s,front,c,lim⟩ := throughFront e img.space img.zero img.put (framesChildren a d)
  obtain ⟨ys,u,middle,seen,done⟩ := throughSuffix e img c
  obtain ⟨t,exit,regs,out,sent⟩ := throughReturn e done (children img)
  have run : Route engine os.profile a.b (children img) (combinedLog a ys) a.initial t :=
    (front.append middle).append exit
  have stop : engine.pc t = some a.b.ret := congrArg some regs.1
  obtain ⟨first,uniq⟩ := run.complete e.geometry.separate deterministic stop
  refine ⟨_,t,run,first,uniq,?_,regs,out,sent,ys,seen,rfl⟩
  have before : cost (fullCharge os.profile) (frontRoute FramesLog a) ≤ 9600 :=
    frontCost (FramesOut.Registered.cost (FramesOut.X86_64.fullCharge os.profile)) e lim
  have after : (finishLog os.profile a.b).length ≤ 40 := by exact Nat.le_of_ble_eq_true rfl
  have := seen.bound
  rw [combinedLog,costAppend,costAppend,costSteps,budget]
  omega

end Quic.PacketBuild.X86_64
