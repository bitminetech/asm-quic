import Proofs.QuicFramesOutRISCV64KeyTests

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

def appRoute (α : Type) (b : Buffers) : List (Observation (Sum SpaceLog α)) :=
  (spaceRoute α b .application ++ (appKeyLog b).map Observation.step) ++
    (appAvailLog b).map Observation.step

def hsRoute (α : Type) (b : Buffers) : List (Observation (Sum SpaceLog α)) :=
  let base := (spaceRoute α b .handshake ++ (hsKeyLog b).map Observation.step) ++
    (hsAvailLog b).map Observation.step
  if b.handshakeKeys &&& 2 = 0 then base else base ++ (hsDiscardLog b).map Observation.step

theorem checkApp (e : Loaded l a) (z : SpaceImage a) (rest : Children RAMMachine)
    (h : Emitted l a s (spaceBegin .application)) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a rest) (appRoute rest.Log a.b) s t ∧
      Emitted l a t (if a.b.appKeys &&& 2 ≠ 0 then 970 else 418) := by
  obtain ⟨u,child,after,index⟩ := throughSpace e z rest h
  obtain ⟨v,read,mem,go,data⟩ := appKey e after.1 index (after.keys e .application)
  obtain ⟨t,branch,keep,step⟩ := appAvail e go (flags := a.b.appKeys.toBitVec) data
  have eq : a.b.appKeys.toBitVec &&& 2 = 0 ↔ a.b.appKeys &&& 2 = 0 :=
    ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  simp only [ne_eq,eq] at step
  exact ⟨t,.append (.append child (.block read (appKeyScope e))) (.block branch (appAvailScope e)),
    after.next (keep.trans mem) step⟩

def hsEnd (b : Buffers) :=
  if b.handshakeKeys &&& 2 = 0 then 460
  else if b.handshakeKeys &&& 4 = 0 then 970 else 460

theorem checkHandshake (e : Loaded l a) (z : SpaceImage a) (rest : Children RAMMachine)
    (h : Emitted l a s (spaceBegin .handshake)) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a rest) (hsRoute rest.Log a.b) s t ∧
      Emitted l a t (hsEnd a.b) := by
  obtain ⟨u,child,after,index⟩ := throughSpace e z rest h
  obtain ⟨v,read,mem,go,data⟩ := hsKey e after.1 index (after.keys e .handshake)
  obtain ⟨w,branch,keep,step,flags⟩ := hsAvail e go (flags := a.b.handshakeKeys.toBitVec) data
  have route := (child.append (.block read (hsKeyScope e))).append (.block branch (hsAvailScope e))
  have key : a.b.handshakeKeys.toBitVec &&& 2 = 0 ↔ a.b.handshakeKeys &&& 2 = 0 :=
    ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  have drop : a.b.handshakeKeys.toBitVec &&& 4 = 0 ↔ a.b.handshakeKeys &&& 4 = 0 :=
    ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  unfold hsRoute hsEnd
  by_cases none : a.b.handshakeKeys &&& 2 = 0
  · rw [if_pos (key.mpr none)] at step
    simp only [if_pos none]
    exact ⟨w,route,after.next (keep.trans mem) step⟩
  · rw [if_neg (mt key.mp none)] at step
    simp only [if_neg none]
    obtain ⟨t,last,same,done⟩ := hsDiscard e step flags
    simp only [drop] at done
    exact ⟨t,.append route (.block last (hsDiscardScope e)),
      after.next (same.trans (keep.trans mem)) done⟩

end Quic.FramesOut.RISCV64
