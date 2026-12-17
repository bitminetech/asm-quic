import Proofs.QuicOnOpenStreamARM64ActionData

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.StreamFree.Registered (subinside)

theorem action_entry (e : Loaded load a) (k : ActionReady a s) :
    Quic.Action.ARM64.Entry (actionOS os) (actionLoad os a.calls.action) (actionInput a s) := by
  have id := e.link.identities.2.2.2.2
  have g := e.geometry
  have geo := g.actionGeo e.input.valid e.input.capacity
  have data := action_values e k
  have f := k.held.frame
  have key := action_key e k
  have ret := actionPC e
  have base := action_base e
  have arg : (Region.mk (a.b.appendArg os.profile) 16).Valid := geo.inputValid
  refine ⟨?_,k.held.live,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases os <;> exact id
  · rw [base];exact k.pc
  · rw [base];exact (Framed.text e f).action
  · rw [key];cases os <;> exact geo
  · rw [ret];exact k.link
  · change s.sp.toNat % 16 = 0
    rw [k.held.sp,frame_eq _ os];exact g.fp_aligned
  · change s.mem.read64 (Action.Registered.address (reg s 0) 8) = _
    rw [k.actions];exact data.offset
  · change (s.mem.read64 (reg s 0)).toNat = a.b.capacity
    rw [k.actions];exact data.capacity
  · intro j n hj
    change s.mem.canRead (Action.Registered.address (reg s 0) j) n = true
    rw [k.actions]
    cases n with
    | zero => rfl
    | succ n => exact f.read e _ _ (.inr (.inr (.inl (inside_offset g.actions hj (by omega)))))
  · intro j n hj
    change s.mem.canWrite (Action.Registered.address (reg s 0) j) n = true
    rw [k.actions]
    cases n with
    | zero => rfl
    | succ n => exact f.write e _ _ (.inr (.inl (inside_offset g.actions hj (by omega))))
  · intro j n hj
    change s.mem.canRead (Action.Registered.address (reg s 1) j) n = true
    rw [k.request]
    cases n with
    | zero => rfl
    | succ n => exact f.read e _ _ (.inr (.inr (.inr (Geometry.inStack
        (subinside g.arg.1 (inside_offset arg hj (by omega)))))))
  · change s.mem.canWrite (reg s 2) 8 = true
    rw [k.output];exact f.write e _ _ (.inr (.inr g.output.1))

end Quic.OnOpenStream.ARM64
