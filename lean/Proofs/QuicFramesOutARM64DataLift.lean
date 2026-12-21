import Proofs.QuicFramesOutARM64AppBound
import Proofs.QuicFramesOutARM64ThroughCrypto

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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap os.profile}


variable {ring : Load os.profile} {t : Arm64.State}

def pingLabel {α : Type} : PingLog α → CryptoLog α
  | .inl x => .inl x
  | .inr x => .inr (.inr (.inr (.inr (.inr x))))

def dataLabel {α : Type} (x : α) : CryptoLog α :=
  .inr (.inr (.inr (.inr (.inr (.inr x)))))

theorem pingOnly (α : Type) (a : Invocation os) (ring : Load os.profile) (q : Quic.FramesOut.State) :
    OnlyCalls (fun k => k = .admission ∨ k = .mark) (pingTrace α a ring q) := by
  unfold pingTrace
  refine OnlyCalls.append (.steps _ _) ?_
  split
  · exact .steps _ _
  refine OnlyCalls.append (.steps _ _) ?_
  split
  · refine OnlyCalls.append ?_ ?_
    · unfold admissionLog
      refine OnlyCalls.append (.append (.steps _ _) (.append (.steps _ _) ?_)) (.steps _ _)
      intro k log mem
      simp at mem
      exact .inl mem.1
    · split
      · intro k log mem
        exact .inr ((pingWriteOnly α a q.app.wire.length).reindex Sum.inr k log mem)
      · exact fun _ _ h => False.elim (List.not_mem_nil h)
  · exact fun _ _ h => False.elim (List.not_mem_nil h)

theorem liftPing (rest : Children Arm64.State)
    (run : Route engine os.profile a.b (gateChildren a ring (markChildren a rest))
      (pingTrace rest.Log a ring q) s t) :
    Route engine os.profile a.b (cryptoChildren a ring rest)
      ((pingTrace rest.Log a ring q).map (relabel pingLabel)) s t := by
  refine run.liftCalls (d := cryptoChildren a ring rest) pingLabel (pingOnly rest.Log a ring q) ?_ ?_
  · rintro k (rfl|rfl) u v <;> exact Iff.rfl
  · rintro k (rfl|rfl) u v (x|x) h <;> exact h

theorem liftApp (ring : Load os.profile) (rest : Children Arm64.State) {es : AppLog}
    (run : Route engine os.profile a.b (appChildren a d rest) (appTrace rest.Log a es) s t) :
    Route engine os.profile a.b (cryptoChildren a ring (appChildren a d rest))
      ((appTrace rest.Log a es).map (relabel dataLabel)) s t := by
  refine run.liftCalls (d := cryptoChildren a ring (appChildren a d rest)) dataLabel (appOnly rest.Log a es) ?_ ?_
  · rintro k rfl u v;exact Iff.rfl
  · rintro k rfl u v x h;exact h

end Quic.FramesOut.ARM64
