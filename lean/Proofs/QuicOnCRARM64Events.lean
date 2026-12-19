import Proofs.QuicOnCRMath
import Proofs.QuicOnCRARM64Core
namespace Quic.OnCR.ARM64

open Arm64
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



set_option linter.unusedVariables false

def events (b : Buffers) : Point → List Event
  | .start =>
    [⟨b.entry + 8, 4, []⟩,
     ⟨b.entry + 12, 4, []⟩]
  | .context =>
    [⟨b.entry + 16, 4, [(.read, ptr b (b.first), 1)]⟩,
     ⟨b.entry + 20, 4, []⟩,
     ⟨b.entry + 24, 4, []⟩,
     ⟨b.entry + 28, 4, []⟩]
  | .badContext c =>
    [⟨b.entry + 32, 4, []⟩]
  | .size c v =>
    [⟨b.entry + 36, 4, []⟩,
     ⟨b.entry + 40, 4, []⟩,
     ⟨b.entry + 44, 4, []⟩,
     ⟨b.entry + 48, 4, []⟩,
     ⟨b.entry + 52, 4, []⟩]
  | .length i base v =>
    [⟨b.entry + 56, 4, [(.read, ptr b (i), 1)]⟩,
     ⟨b.entry + 60, 4, []⟩,
     ⟨b.entry + 64, 4, []⟩,
     ⟨b.entry + 68, 4, [(.read, ptr b (i+1), 1)]⟩,
     ⟨b.entry + 72, 4, []⟩,
     ⟨b.entry + 76, 4, []⟩,
     ⟨b.entry + 80, 4, []⟩,
     ⟨b.entry + 84, 4, []⟩]
  | .exactLen base z v =>
    [⟨b.entry + 88, 4, []⟩,
     ⟨b.entry + 92, 4, []⟩]
  | .trailing base z =>
    [⟨b.entry + 96, 4, []⟩]
  | .ready base z v =>
    [⟨b.entry + 100, 4, []⟩,
     ⟨b.entry + 104, 4, []⟩]
  | .loop i z base v =>
    [⟨b.entry + 108, 4, []⟩,
     ⟨b.entry + 112, 4, []⟩]
  | .test i z base v =>
    [⟨b.entry + 116, 4, []⟩,
     ⟨b.entry + 120, 4, []⟩,
     ⟨b.entry + 124, 4, []⟩]
  | .field i z base v =>
    [⟨b.entry + 128, 4, [(.read, ptr b (i), 1)]⟩,
     ⟨b.entry + 132, 4, []⟩,
     ⟨b.entry + 136, 4, []⟩,
     ⟨b.entry + 140, 4, [(.read, ptr b (i+1), 1)]⟩,
     ⟨b.entry + 144, 4, []⟩,
     ⟨b.entry + 148, 4, []⟩,
     ⟨b.entry + 152, 4, [(.read, ptr b (i+2), 1)]⟩,
     ⟨b.entry + 156, 4, []⟩,
     ⟨b.entry + 160, 4, []⟩,
     ⟨b.entry + 164, 4, [(.read, ptr b (i+3), 1)]⟩,
     ⟨b.entry + 168, 4, []⟩,
     ⟨b.entry + 172, 4, []⟩,
     ⟨b.entry + 176, 4, []⟩,
     ⟨b.entry + 180, 4, []⟩]
  | .skip i z base v k n =>
    [⟨b.entry + 184, 4, []⟩,
     ⟨b.entry + 188, 4, []⟩]
  | .beginScan i z base v k n =>
    [⟨b.entry + 192, 4, []⟩]
  | .scan i z base v k n p =>
    [⟨b.entry + 196, 4, []⟩,
     ⟨b.entry + 200, 4, []⟩]
  | .prior i z base v k n p =>
    [⟨b.entry + 204, 4, [(.read, ptr b (p), 1)]⟩,
     ⟨b.entry + 208, 4, []⟩,
     ⟨b.entry + 212, 4, []⟩,
     ⟨b.entry + 216, 4, [(.read, ptr b (p+1), 1)]⟩,
     ⟨b.entry + 220, 4, []⟩,
     ⟨b.entry + 224, 4, []⟩,
     ⟨b.entry + 228, 4, []⟩]
  | .past i z base v k n p =>
    [⟨b.entry + 232, 4, []⟩,
     ⟨b.entry + 236, 4, [(.read, ptr b (p+2), 1)]⟩,
     ⟨b.entry + 240, 4, []⟩,
     ⟨b.entry + 244, 4, []⟩,
     ⟨b.entry + 248, 4, [(.read, ptr b (p+3), 1)]⟩,
     ⟨b.entry + 252, 4, []⟩,
     ⟨b.entry + 256, 4, []⟩,
     ⟨b.entry + 260, 4, []⟩,
     ⟨b.entry + 264, 4, []⟩]
  | .place i z base v k n =>
    [⟨b.entry + 268, 4, []⟩,
     ⟨b.entry + 272, 4, []⟩]
  | .typeOf i z base v k n =>
    [⟨b.entry + 276, 4, []⟩,
     ⟨b.entry + 280, 4, []⟩]
  | .limit z base v k n =>
    [⟨b.entry + 284, 4, []⟩,
     ⟨b.entry + 288, 4, []⟩]
  | .mask z base v k n =>
    [⟨b.entry + 292, 4, []⟩,
     ⟨b.entry + 296, 4, []⟩,
     ⟨b.entry + 300, 4, []⟩,
     ⟨b.entry + 304, 4, []⟩,
     ⟨b.entry + 308, 4, []⟩,
     ⟨b.entry + 312, 4, []⟩,
     ⟨b.entry + 316, 4, []⟩]
  | .keep z base v n =>
    [⟨b.entry + 320, 4, []⟩]
  | .sig i z base n =>
    [⟨b.entry + 324, 4, []⟩,
     ⟨b.entry + 328, 4, []⟩,
     ⟨b.entry + 332, 4, []⟩,
     ⟨b.entry + 336, 4, []⟩]
  | .sigLen i z base n =>
    [⟨b.entry + 340, 4, []⟩,
     ⟨b.entry + 344, 4, [(.read, ptr b (i+4), 1)]⟩,
     ⟨b.entry + 348, 4, []⟩,
     ⟨b.entry + 352, 4, []⟩,
     ⟨b.entry + 356, 4, [(.read, ptr b (i+5), 1)]⟩,
     ⟨b.entry + 360, 4, []⟩,
     ⟨b.entry + 364, 4, []⟩,
     ⟨b.entry + 368, 4, []⟩]
  | .sigCheck i z base n h =>
    [⟨b.entry + 372, 4, []⟩,
     ⟨b.entry + 376, 4, []⟩,
     ⟨b.entry + 380, 4, []⟩,
     ⟨b.entry + 384, 4, []⟩]
  | .miss z base n p =>
    [⟨b.entry + 388, 4, []⟩]
  | .scheme z base n p =>
    [⟨b.entry + 392, 4, [(.read, ptr b (p), 1)]⟩,
     ⟨b.entry + 396, 4, []⟩,
     ⟨b.entry + 400, 4, []⟩,
     ⟨b.entry + 404, 4, [(.read, ptr b (p+1), 1)]⟩,
     ⟨b.entry + 408, 4, []⟩,
     ⟨b.entry + 412, 4, []⟩,
     ⟨b.entry + 416, 4, []⟩]
  | .more z base n p =>
    [⟨b.entry + 420, 4, []⟩,
     ⟨b.entry + 424, 4, []⟩,
     ⟨b.entry + 428, 4, []⟩]
  | .last z base n =>
    [⟨b.entry + 432, 4, []⟩]
  | .found z base n =>
    [⟨b.entry + 436, 4, []⟩,
     ⟨b.entry + 440, 4, []⟩]
  | .duplicate z base n =>
    [⟨b.entry + 444, 4, []⟩]
  | .next z base v n =>
    [⟨b.entry + 448, 4, []⟩,
     ⟨b.entry + 452, 4, []⟩]
  | .complete v =>
    [⟨b.entry + 456, 4, []⟩,
     ⟨b.entry + 460, 4, []⟩]
  | .reject =>
    [⟨b.entry + 464, 4, []⟩]
  | .publish v =>
    []

theorem eventBound (b : Buffers) (x : Point) : (events b x).length ≤ 20 := by
  cases x <;> simp [events]

def Follow (a : Invocation os) (x y : Point) :=
  ∀ {s : State}, Here a x s →
    ∃ t, Runs a (events a.b x) s t ∧ Here a y t

open Quic.DerTime.ARM64 (different)

theorem eqCompare (x y : Address) : ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  have h := different x y
  change (!(ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2)) = _ at h
  simpa using congrArg Bool.not h

end Quic.OnCR.ARM64
