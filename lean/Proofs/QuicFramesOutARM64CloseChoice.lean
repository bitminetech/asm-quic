import Proofs.QuicFramesOutClosing
import Proofs.QuicFramesOutARM64Fallback
import Proofs.QuicFramesOutARM64Phase

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFrame.Registered (Placed)

def flavorLog (b : Buffers) :=
  if b.flags &&& 1024 = 0 then appCloseLog b else appCloseLog b ++ spaceLog b

def choiceLog (b : Buffers) := closeGuardLog b ++ flavorLog b

def choicePc (b : Buffers) :=
  if b.flags &&& 1024 = 0 then 332 else if b.space ≠ 2 then 304 else 296

theorem chooseClose (e : Loaded l a) (c : Children Arm64.State) (h : Opened a s 256)
    (ready : ¬ deferClose a.b) :
    ∃ t, Route engine os.profile a.b c ((choiceLog a.b).map Observation.step) s t ∧
      Opened a t (choicePc a.b) := by
  obtain ⟨u,lead,flags,go⟩ := dispatchClose e c h
  rw [if_neg ready] at go
  have eq : a.b.flags.toBitVec &&& 1024 = 0 ↔ a.b.flags &&& 1024 = 0 :=
    ⟨fun h => congrArg UInt64.ofBitVec h,fun h => congrArg UInt64.toBitVec h⟩
  obtain ⟨v,path,mem,step⟩ := appClose e go.1 flags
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

def Emitted (a : Invocation os) (s : Arm64.State) (i : Nat) :=
  Active a s i (closeWire a.b (bytes a.initial.mem)).length ∧
  a.b.start + (closeWire a.b (bytes a.initial.mem)).length ≤ 1184 ∧
  ∃ m, Installed os.profile a.b m (bytes s.mem) (dataSlots a) ∧
    Placed (bytes a.initial.mem) m (a.b.atByte 0) (closeWire a.b (bytes a.initial.mem))

theorem Emitted.live {i : Nat} (e : Loaded l a) (h : Emitted a s i) :
    Live a s i (closeData a.b (bytes a.initial.mem)) := by
  obtain ⟨go,fit,m,bank,wrote⟩ := h
  refine ⟨go,m,bank,DataView.append (DataView.initialState e.geometry e.fields ?_) e.geometry fit wrote⟩
  intro v fit
  exact Quic.TPWrite.ARM64.read_word _ _ fit

theorem earlyClose (e : Loaded l a) (c : Children Arm64.State) (h : Opened a s (choicePc a.b))
    (ready : ¬ deferClose a.b) (app : a.b.flags &&& 1024 ≠ 0) (early : a.b.space ≠ 2) :
    ∃ t, Route engine os.profile a.b c ((fallbackLog a.b 0).map Observation.step) s t ∧
      Emitted a t 444 := by
  rw [choicePc,if_neg app,if_pos early] at h
  have fit : a.b.start + 0 + 4 ≤ 1184 := by
    have room : ¬ 1184 - a.b.start < 24 := fun bad => ready (.inr bad)
    omega
  obtain ⟨t,path,go,wrote⟩ := emitFallback e h.1 fit
  obtain ⟨m,placed,bank⟩ := h.2.placed e.geometry fit wrote
  refine ⟨t,.block path (fallbackScope e fit),?_⟩
  rw [Emitted,earlyWire app early]
  exact ⟨go,fit,m,bank,placed⟩

end Quic.FramesOut.ARM64
