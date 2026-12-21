import Proofs.QuicStreamTellARM64ActionReady
import Proofs.QuicActionGeometry


namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered (subvalid submem subinside)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapAlloc.Registered (inside_offset)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {i : Fin 5} {s : Arm64.State}
    {kind : Address} {count n : Nat}

theorem AtAction.establishEntry (k : AtAction a s i) (e : Loaded l a) (z : ActionImage a)
    (data : ActionData os.profile a.b (bytes s.mem) kind count n) :
    Action.ARM64.Entry (actionOS os) (actionLoad os (a.calls (actionSite os.profile i))) (actionInput a s) := by
  have id := e.link.action i
  have g := e.geometry
  have geo := data.geometry g z.span e.located e.link e.incoming.1 i
  obtain ⟨size,offset,_,_,_⟩ := k.words g data
  have f := k.frame
  have key := k.key e data
  have arg := g.frameRead (argFits _) (by decide)
  refine ⟨?_,k.live,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases os <;> exact id
  · rw [actionBase e];exact k.pc
  · rw [actionBase e]
    apply z.image _ _ (MemoryFrame.perm f)
    intro v hit
    have eq := f.outside _ (z.span.protectedData _ hit)
    exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))
  · rw [key];cases os <;> exact geo
  · rw [actionTarget];exact k.link
  · change s.sp.toNat % 16 = 0
    rw [k.sp];cases os <;> exact g.nested_aligned
  · change s.mem.read64 (Action.Registered.address (s.readReg64 .x0) 8) = _
    rw [k.actions];exact offset
  · change (s.mem.read64 (s.readReg64 .x0)).toNat = _
    rw [k.actions];exact size
  · intro j w hj
    change s.mem.canRead (Action.Registered.address (s.readReg64 .x0) j) w = true
    rw [k.actions]
    cases w with
    | zero => rfl
    | succ w => exact f.read e _ _ (.inr (.inr (.inl (inside_offset g.list hj (by omega)))))
  · intro j w hj
    change s.mem.canWrite (Action.Registered.address (s.readReg64 .x0) j) w = true
    rw [k.actions]
    cases w with
    | zero => rfl
    | succ w => exact f.write e _ _ (.inr (.inl (inside_offset g.list hj (by omega))))
  · intro j w hj
    change s.mem.canRead (Action.Registered.address (s.readReg64 .x1) j) w = true
    rw [k.request]
    cases w with
    | zero => rfl
    | succ w => exact f.read e _ _ (.inr (.inr (.inr
        (subinside arg (inside_offset (subvalid g.stack arg) hj (by omega))))))
  · change s.mem.canWrite (s.readReg64 .x2) 8 = true
    rw [k.out];exact f.write e _ _ (.inr (.inr (.inr (g.frameWord (outFits _) (by decide)))))

end Quic.StreamTell.ARM64
