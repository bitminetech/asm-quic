import Proofs.QuicFramesOutRISCV64AppBound
import Proofs.QuicFramesOutRISCV64ThroughCrypto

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

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {q : Quic.FramesOut.State} {d : AppMap .linuxRV}


variable {ring : Load .linuxRV} {t : RAMMachine}

def pingLabel {α : Type} : PingLog α → CryptoLog α
  | .inl x => .inl x
  | .inr x => .inr (.inr (.inr (.inr (.inr x))))

def dataLabel {α : Type} (x : α) : CryptoLog α :=
  .inr (.inr (.inr (.inr (.inr (.inr x)))))

theorem pingOnly (α : Type) (a : Invocation) (ring : Load .linuxRV) (q : Quic.FramesOut.State) :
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

theorem liftPing (z : PutImage a) (rest : Children RAMMachine)
    (run : Route engine .linuxRV a.b (gateChildren a ring (markChildren a rest))
      (pingTrace rest.Log a ring q) s t) :
    Route engine .linuxRV a.b (cryptoChildren a z ring rest)
      ((pingTrace rest.Log a ring q).map (relabel pingLabel)) s t := by
  refine run.liftCalls (d := cryptoChildren a z ring rest) pingLabel (pingOnly rest.Log a ring q) ?_ ?_
  · rintro k (rfl|rfl) u v <;> exact Iff.rfl
  · rintro k (rfl|rfl) u v (x|x) h <;> exact h

theorem liftApp (z : PutImage a) (ring : Load .linuxRV) (rest : Children RAMMachine) {es : AppLog}
    (run : Route engine .linuxRV a.b (appChildren a d rest) (appTrace rest.Log a es) s t) :
    Route engine .linuxRV a.b (cryptoChildren a z ring (appChildren a d rest))
      ((appTrace rest.Log a es).map (relabel dataLabel)) s t := by
  refine run.liftCalls (d := cryptoChildren a z ring (appChildren a d rest)) dataLabel (appOnly rest.Log a es) ?_ ?_
  · rintro k rfl u v;exact Iff.rfl
  · rintro k rfl u v x h;exact h

end Quic.FramesOut.RISCV64
