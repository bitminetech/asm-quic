import Proofs.QuicFramesOutClosing
import Proofs.QuicFramesOutRISCV64Fallback
import Proofs.QuicFramesOutRISCV64Phase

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

open Quic.StreamFrame.Registered (Placed)

def flavorLog (b : Buffers) :=
  if b.flags &&& 1024 = 0 then appCloseLog b else appCloseLog b ++ spaceLog b

def choiceLog (b : Buffers) := closeGuardLog b ++ flavorLog b

def choicePc (b : Buffers) :=
  if b.flags &&& 1024 = 0 then 274 else if b.space ≠ 2 then 250 else 246

theorem chooseClose (e : Loaded l a) (c : Children RAMMachine) (h : Opened l a s 206)
    (ready : ¬ deferClose a.b) :
    ∃ t, Route engine .linuxRV a.b c ((choiceLog a.b).map Observation.step) s t ∧
      Opened l a t (choicePc a.b) := by
  obtain ⟨u,lead,go⟩ := dispatchClose e c h
  rw [if_neg ready] at go
  have eq : a.b.flags.toBitVec &&& 1024 = 0 ↔ a.b.flags &&& 1024 = 0 :=
    ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  obtain ⟨v,path,mem,step⟩ := appClose e go.1 (go.controls e)
  rw [choiceLog,List.map_append,flavorLog,choicePc]
  by_cases transport : a.b.flags &&& 1024 = 0
  · rw [if_pos (eq.mpr transport)] at step
    rw [if_pos transport,if_pos transport]
    exact ⟨v,.append lead (.block path (appCloseScope e)),go.next mem step⟩
  · rw [if_neg (mt eq.mp transport)] at step
    obtain ⟨t,tail,keep,arrive⟩ := spaceGuard e step
    rw [if_neg transport,if_neg transport,List.map_append]
    exact ⟨t,.append lead (.append (.block path (appCloseScope e)) (.block tail (spaceScope e))),
      go.next (keep.trans mem) arrive⟩

def Emitted (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (i : Nat) :=
  Active l a s i (closeWire a.b (bytes a a.initial)).length ∧
  a.b.start + (closeWire a.b (bytes a a.initial)).length ≤ 1184 ∧
  ∃ m, Installed .linuxRV a.b m (bytes a s) (dataSlots a) ∧
    Placed (bytes a a.initial) m (a.b.atByte 0) (closeWire a.b (bytes a a.initial))

theorem Emitted.live {i : Nat} (e : Loaded l a) (h : Emitted l a s i) :
    Live l a s i (closeData a.b (bytes a a.initial)) := by
  obtain ⟨go,fit,m,bank,wrote⟩ := h
  refine ⟨go,m,bank,DataView.append (DataView.initialState e.geometry e.fields ?_) e.geometry fit wrote⟩
  intro v fit
  exact mappedWord fit rfl

theorem earlyClose (e : Loaded l a) (c : Children RAMMachine) (h : Opened l a s (choicePc a.b))
    (ready : ¬ deferClose a.b) (app : a.b.flags &&& 1024 ≠ 0) (early : a.b.space ≠ 2) :
    ∃ t, Route engine .linuxRV a.b c ((fallbackLog a.b 0).map Observation.step) s t ∧
      Emitted l a t 384 := by
  rw [choicePc,if_neg app,if_pos early] at h
  have fit : a.b.start + 0 + 4 ≤ 1184 := by
    have room : ¬ 1184 - a.b.start < 24 := fun bad => ready (.inr bad)
    omega
  obtain ⟨t,path,go,wrote⟩ := emitFallback e h.1 fit
  obtain ⟨m,placed,bank⟩ := h.2.placed e.geometry fit wrote
  refine ⟨t,.block path (fallbackScope e fit),?_⟩
  rw [Emitted,earlyWire app early]
  exact ⟨go,fit,m,bank,placed⟩

end Quic.FramesOut.RISCV64
