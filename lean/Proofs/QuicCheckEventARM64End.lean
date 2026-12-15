import Proofs.QuicCheckEventARM64Setup

namespace Quic.CheckEvent.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)


set_option linter.unusedSimpArgs false

theorem exitaddr24 (h : At c (.last .addr24) s) :
    ∃ t, Route c s ((blocks c.d.a).last .addr24) t ∧
      Finished (model os) c t (CheckAddr.word (field c 24) (field c (24+8))) := by
  have fit : 64 ≤ c.d.a.count := h.fact
  obtain ⟨z,first,g⟩ := setup24 h
  obtain ⟨u,child,ret,post⟩ := nestedRun (link24 c (by omega)) g
  have here : u.pc = atByte c.d.a.entry 160 := by rw [ret];simp [atByte,BitVec.add_assoc]
  have jump := go160 post.kept post.running here
  have ready : Returning c (CheckAddr.word (field c 24) (field c (24+8)))
      (u.setPC (atByte c.d.a.entry 292)) := by
    exact ⟨post.kept,post.running,post.sp,post.vec,post.saved,post.fp,post.lr,post.zero,post.value⟩
  obtain ⟨t,last,out⟩ := exitRun ready rfl
  exact ⟨_,(first.append child).append (jump.append last),out⟩

theorem exitaddr32 (h : At c (.last .addr32) s) :
    ∃ t, Route c s ((blocks c.d.a).last .addr32) t ∧
      Finished (model os) c t (CheckAddr.word (field c 32) (field c (32+8))) := by
  have fit : 120 ≤ c.d.a.count := h.fact
  obtain ⟨z,first,g⟩ := setup32 h
  obtain ⟨u,child,ret,post⟩ := nestedRun (link32 c (by omega)) g
  have here : u.pc = atByte c.d.a.entry 196 := by rw [ret];simp [atByte,BitVec.add_assoc]
  have jump := go196 post.kept post.running here
  have ready : Returning c (CheckAddr.word (field c 32) (field c (32+8)))
      (u.setPC (atByte c.d.a.entry 292)) := by
    exact ⟨post.kept,post.running,post.sp,post.vec,post.saved,post.fp,post.lr,post.zero,post.value⟩
  obtain ⟨t,last,out⟩ := exitRun ready rfl
  exact ⟨_,(first.append child).append (jump.append last),out⟩

theorem finishAll {e : Exit} (h : At c (.last e) s) :
    ∃ t, Route c s ((blocks c.d.a).last e) t ∧ Finished (model os) c t (e.value (fields (model os) c)) := by
  cases e with
  | unknown => exact exitunknown h
  | addr24 => exact exitaddr24 h
  | addr32 => exact exitaddr32 h
  | opened => exact exitopened h
  | written => exact exitwritten h
  | closed => exact exitclosed h
  | good => exact exitgood h
  | bad => exact exitbad h

end Quic.CheckEvent.ARM64
