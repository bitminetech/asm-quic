import Proofs.QuicOnCRMath
import Proofs.QuicOnCRX86Core
namespace Quic.OnCR.X86_64

open X86
open Quic.Baseline Quic.OnCR.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



set_option linter.unusedVariables false

def events (b : Buffers) : Point → List Event
  | .start =>
    [⟨b.entry + 9, 3, []⟩,
     ⟨b.entry + 12, 6, []⟩]
  | .context =>
    [⟨b.entry + 18, 5, [(.read, ptr b (b.first), 1)]⟩,
     ⟨b.entry + 23, 7, []⟩,
     ⟨b.entry + 30, 4, []⟩,
     ⟨b.entry + 34, 2, []⟩]
  | .badContext c =>
    [⟨b.entry + 36, 7, []⟩]
  | .size c v =>
    [⟨b.entry + 43, 3, []⟩,
     ⟨b.entry + 46, 4, []⟩,
     ⟨b.entry + 50, 3, []⟩,
     ⟨b.entry + 53, 4, []⟩,
     ⟨b.entry + 57, 3, []⟩,
     ⟨b.entry + 60, 6, []⟩]
  | .length i base v =>
    [⟨b.entry + 66, 5, [(.read, ptr b (i), 1)]⟩,
     ⟨b.entry + 71, 4, []⟩,
     ⟨b.entry + 75, 6, [(.read, ptr b (i+1), 1)]⟩,
     ⟨b.entry + 81, 3, []⟩,
     ⟨b.entry + 84, 3, []⟩,
     ⟨b.entry + 87, 3, []⟩,
     ⟨b.entry + 90, 6, []⟩]
  | .exactLen base z v =>
    [⟨b.entry + 96, 3, []⟩,
     ⟨b.entry + 99, 2, []⟩]
  | .trailing base z =>
    [⟨b.entry + 101, 7, []⟩]
  | .ready base z v =>
    [⟨b.entry + 108, 3, []⟩,
     ⟨b.entry + 111, 3, []⟩]
  | .loop i z base v =>
    [⟨b.entry + 114, 3, []⟩,
     ⟨b.entry + 117, 6, []⟩]
  | .test i z base v =>
    [⟨b.entry + 123, 3, []⟩,
     ⟨b.entry + 126, 4, []⟩,
     ⟨b.entry + 130, 3, []⟩,
     ⟨b.entry + 133, 6, []⟩]
  | .field i z base v =>
    [⟨b.entry + 139, 5, [(.read, ptr b (i), 1)]⟩,
     ⟨b.entry + 144, 4, []⟩,
     ⟨b.entry + 148, 6, [(.read, ptr b (i+1), 1)]⟩,
     ⟨b.entry + 154, 3, []⟩,
     ⟨b.entry + 157, 6, [(.read, ptr b (i+2), 1)]⟩,
     ⟨b.entry + 163, 4, []⟩,
     ⟨b.entry + 167, 6, [(.read, ptr b (i+3), 1)]⟩,
     ⟨b.entry + 173, 3, []⟩,
     ⟨b.entry + 176, 3, []⟩,
     ⟨b.entry + 179, 3, []⟩,
     ⟨b.entry + 182, 6, []⟩]
  | .skip i z base v k n =>
    [⟨b.entry + 188, 6, []⟩,
     ⟨b.entry + 194, 6, []⟩]
  | .beginScan i z base v k n =>
    [⟨b.entry + 200, 3, []⟩]
  | .scan i z base v k n p =>
    [⟨b.entry + 203, 3, []⟩,
     ⟨b.entry + 206, 2, []⟩]
  | .prior i z base v k n p =>
    [⟨b.entry + 208, 5, [(.read, ptr b (p), 1)]⟩,
     ⟨b.entry + 213, 4, []⟩,
     ⟨b.entry + 217, 6, [(.read, ptr b (p+1), 1)]⟩,
     ⟨b.entry + 223, 3, []⟩,
     ⟨b.entry + 226, 3, []⟩,
     ⟨b.entry + 229, 6, []⟩]
  | .past i z base v k n p =>
    [⟨b.entry + 235, 6, [(.read, ptr b (p+2), 1)]⟩,
     ⟨b.entry + 241, 4, []⟩,
     ⟨b.entry + 245, 6, [(.read, ptr b (p+3), 1)]⟩,
     ⟨b.entry + 251, 3, []⟩,
     ⟨b.entry + 254, 3, []⟩,
     ⟨b.entry + 257, 4, []⟩,
     ⟨b.entry + 261, 2, []⟩]
  | .place i z base v k n =>
    [⟨b.entry + 263, 4, []⟩,
     ⟨b.entry + 267, 6, []⟩]
  | .typeOf i z base v k n =>
    [⟨b.entry + 273, 4, []⟩,
     ⟨b.entry + 277, 2, []⟩]
  | .limit z base v k n =>
    [⟨b.entry + 279, 4, []⟩,
     ⟨b.entry + 283, 6, []⟩]
  | .mask z base v k n =>
    [⟨b.entry + 289, 10, []⟩,
     ⟨b.entry + 299, 3, []⟩,
     ⟨b.entry + 302, 7, []⟩,
     ⟨b.entry + 309, 2, []⟩]
  | .keep z base v n =>
    [⟨b.entry + 311, 2, []⟩]
  | .sig i z base n =>
    [⟨b.entry + 313, 7, []⟩,
     ⟨b.entry + 320, 3, []⟩,
     ⟨b.entry + 323, 4, []⟩,
     ⟨b.entry + 327, 3, []⟩,
     ⟨b.entry + 330, 2, []⟩]
  | .sigLen i z base n =>
    [⟨b.entry + 332, 6, [(.read, ptr b (i+4), 1)]⟩,
     ⟨b.entry + 338, 4, []⟩,
     ⟨b.entry + 342, 6, [(.read, ptr b (i+5), 1)]⟩,
     ⟨b.entry + 348, 3, []⟩,
     ⟨b.entry + 351, 7, []⟩,
     ⟨b.entry + 358, 2, []⟩]
  | .sigCheck i z base n h =>
    [⟨b.entry + 360, 3, []⟩,
     ⟨b.entry + 363, 4, []⟩,
     ⟨b.entry + 367, 3, []⟩,
     ⟨b.entry + 370, 3, []⟩,
     ⟨b.entry + 373, 2, []⟩]
  | .miss z base n p =>
    [⟨b.entry + 375, 7, []⟩]
  | .scheme z base n p =>
    [⟨b.entry + 382, 5, [(.read, ptr b (p), 1)]⟩,
     ⟨b.entry + 387, 4, []⟩,
     ⟨b.entry + 391, 6, [(.read, ptr b (p+1), 1)]⟩,
     ⟨b.entry + 397, 3, []⟩,
     ⟨b.entry + 400, 7, []⟩,
     ⟨b.entry + 407, 2, []⟩]
  | .more z base n p =>
    [⟨b.entry + 409, 4, []⟩,
     ⟨b.entry + 413, 3, []⟩,
     ⟨b.entry + 416, 2, []⟩]
  | .last z base n =>
    [⟨b.entry + 418, 2, []⟩]
  | .found z base n =>
    [⟨b.entry + 420, 7, []⟩,
     ⟨b.entry + 427, 2, []⟩]
  | .duplicate z base n =>
    [⟨b.entry + 429, 7, []⟩]
  | .next z base v n =>
    [⟨b.entry + 436, 3, []⟩,
     ⟨b.entry + 439, 5, []⟩]
  | .complete v =>
    [⟨b.entry + 444, 4, []⟩,
     ⟨b.entry + 448, 2, []⟩]
  | .reject =>
    [⟨b.entry + 450, 7, []⟩]
  | .publish v =>
    []

theorem eventBound (b : Buffers) (x : Point) : (events b x).length ≤ 20 := by
  cases x <;> simp [events]

def Follow (a : Invocation os) (x y : Point) :=
  ∀ {s : Cpu}, Here a x s →
    ∃ t, Runs a (events a.b x) s t ∧ Here a y t

open Quic.DerTime.X86_64 (different)

theorem eqCompare (x y : Address) (f : Flags) : Cc.e.eval (Flags.sub .q x y f) = decide (x = y) := by
  have h := different x y f
  change (!(Cc.e.eval (Flags.sub .q x y f))) = _ at h
  simpa using congrArg Bool.not h

end Quic.OnCR.X86_64
