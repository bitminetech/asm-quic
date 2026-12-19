import Proofs.QuicOnCRMath
import Proofs.QuicOnCRRISCV64Core
noncomputable section
namespace Quic.OnCR.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnCR.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


set_option linter.unusedVariables false

def events (b : Buffers) : Point → List Event
  | .start =>
    [⟨b.entry + 4, 4, []⟩]
  | .context =>
    [⟨b.entry + 8, 4, []⟩,
     ⟨b.entry + 12, 4, [(.read, ptr b (b.first), 1)]⟩,
     ⟨b.entry + 16, 4, []⟩,
     ⟨b.entry + 20, 4, []⟩]
  | .badContext c =>
    [⟨b.entry + 24, 4, []⟩]
  | .size c v =>
    [⟨b.entry + 28, 4, []⟩,
     ⟨b.entry + 30, 2, []⟩,
     ⟨b.entry + 32, 4, []⟩,
     ⟨b.entry + 36, 4, []⟩]
  | .length i base v =>
    [⟨b.entry + 40, 4, []⟩,
     ⟨b.entry + 44, 4, [(.read, ptr b (i), 1)]⟩,
     ⟨b.entry + 48, 4, []⟩,
     ⟨b.entry + 50, 4, [(.read, ptr b (i+1), 1)]⟩,
     ⟨b.entry + 54, 2, []⟩,
     ⟨b.entry + 56, 4, []⟩,
     ⟨b.entry + 58, 4, []⟩]
  | .exactLen base z v =>
    [⟨b.entry + 62, 4, []⟩]
  | .trailing base z =>
    [⟨b.entry + 66, 2, []⟩]
  | .ready base z v =>
    [⟨b.entry + 68, 4, []⟩,
     ⟨b.entry + 70, 2, []⟩]
  | .loop i z base v =>
    [⟨b.entry + 72, 4, []⟩]
  | .test i z base v =>
    [⟨b.entry + 76, 4, []⟩,
     ⟨b.entry + 80, 4, []⟩]
  | .field i z base v =>
    [⟨b.entry + 84, 4, []⟩,
     ⟨b.entry + 88, 4, [(.read, ptr b (i), 1)]⟩,
     ⟨b.entry + 92, 4, []⟩,
     ⟨b.entry + 94, 4, [(.read, ptr b (i+1), 1)]⟩,
     ⟨b.entry + 98, 2, []⟩,
     ⟨b.entry + 100, 4, []⟩,
     ⟨b.entry + 104, 4, [(.read, ptr b (i+2), 1)]⟩,
     ⟨b.entry + 108, 4, []⟩,
     ⟨b.entry + 110, 4, [(.read, ptr b (i+3), 1)]⟩,
     ⟨b.entry + 114, 2, []⟩,
     ⟨b.entry + 116, 4, []⟩,
     ⟨b.entry + 118, 4, []⟩]
  | .skip i z base v k n =>
    [⟨b.entry + 122, 4, []⟩,
     ⟨b.entry + 126, 4, []⟩]
  | .beginScan i z base v k n =>
    [⟨b.entry + 130, 2, []⟩]
  | .scan i z base v k n p =>
    [⟨b.entry + 132, 4, []⟩]
  | .prior i z base v k n p =>
    [⟨b.entry + 136, 4, []⟩,
     ⟨b.entry + 140, 4, [(.read, ptr b (p), 1)]⟩,
     ⟨b.entry + 144, 4, []⟩,
     ⟨b.entry + 146, 4, [(.read, ptr b (p+1), 1)]⟩,
     ⟨b.entry + 150, 2, []⟩,
     ⟨b.entry + 152, 4, []⟩]
  | .past i z base v k n p =>
    [⟨b.entry + 156, 4, []⟩,
     ⟨b.entry + 160, 4, [(.read, ptr b (p+2), 1)]⟩,
     ⟨b.entry + 164, 4, []⟩,
     ⟨b.entry + 166, 4, [(.read, ptr b (p+3), 1)]⟩,
     ⟨b.entry + 170, 2, []⟩,
     ⟨b.entry + 172, 4, []⟩,
     ⟨b.entry + 174, 2, []⟩,
     ⟨b.entry + 176, 4, []⟩]
  | .place i z base v k n =>
    [⟨b.entry + 178, 2, []⟩,
     ⟨b.entry + 180, 4, []⟩]
  | .typeOf i z base v k n =>
    [⟨b.entry + 184, 4, []⟩,
     ⟨b.entry + 186, 4, []⟩]
  | .limit z base v k n =>
    [⟨b.entry + 190, 4, []⟩,
     ⟨b.entry + 194, 4, []⟩]
  | .mask z base v k n =>
    [⟨b.entry + 198, 4, []⟩,
     ⟨b.entry + 202, 2, []⟩,
     ⟨b.entry + 204, 4, []⟩,
     ⟨b.entry + 208, 4, []⟩,
     ⟨b.entry + 210, 4, []⟩,
     ⟨b.entry + 214, 4, []⟩,
     ⟨b.entry + 218, 4, []⟩,
     ⟨b.entry + 222, 4, []⟩]
  | .keep z base v n =>
    [⟨b.entry + 226, 2, []⟩]
  | .sig i z base n =>
    [⟨b.entry + 228, 4, []⟩,
     ⟨b.entry + 232, 4, []⟩,
     ⟨b.entry + 236, 4, []⟩]
  | .sigLen i z base n =>
    [⟨b.entry + 240, 4, []⟩,
     ⟨b.entry + 244, 4, [(.read, ptr b (i+4), 1)]⟩,
     ⟨b.entry + 248, 4, []⟩,
     ⟨b.entry + 250, 4, [(.read, ptr b (i+5), 1)]⟩,
     ⟨b.entry + 254, 2, []⟩,
     ⟨b.entry + 256, 4, []⟩,
     ⟨b.entry + 260, 4, []⟩]
  | .sigCheck i z base n h =>
    [⟨b.entry + 264, 4, []⟩,
     ⟨b.entry + 268, 4, []⟩,
     ⟨b.entry + 270, 4, []⟩]
  | .miss z base n p =>
    [⟨b.entry + 274, 4, []⟩]
  | .scheme z base n p =>
    [⟨b.entry + 278, 4, []⟩,
     ⟨b.entry + 282, 4, [(.read, ptr b (p), 1)]⟩,
     ⟨b.entry + 286, 2, []⟩,
     ⟨b.entry + 288, 4, [(.read, ptr b (p+1), 1)]⟩,
     ⟨b.entry + 292, 4, []⟩,
     ⟨b.entry + 294, 4, []⟩,
     ⟨b.entry + 298, 4, []⟩]
  | .more z base n p =>
    [⟨b.entry + 302, 2, []⟩,
     ⟨b.entry + 304, 4, []⟩]
  | .last z base n =>
    [⟨b.entry + 308, 4, []⟩]
  | .found z base n =>
    [⟨b.entry + 310, 2, []⟩,
     ⟨b.entry + 312, 4, []⟩]
  | .duplicate z base n =>
    [⟨b.entry + 314, 4, []⟩]
  | .next z base v n =>
    [⟨b.entry + 318, 2, []⟩,
     ⟨b.entry + 320, 4, []⟩]
  | .complete v =>
    [⟨b.entry + 322, 2, []⟩,
     ⟨b.entry + 324, 4, []⟩]
  | .reject =>
    [⟨b.entry + 328, 4, []⟩]
  | .publish v =>
    []

theorem eventBound (b : Buffers) (x : Point) : (events b x).length ≤ 20 := by
  cases x <;> simp [events]

def Follow (a : Invocation) (load : Load .linuxRV) (x y : Point) :=
  ∀ {s : RAMMachine}, Here a load x s →
    ∃ t, Runs a (events a.b x) s t ∧ Here a load y t

theorem Loaded.entry (e : Loaded load a) : (buffers a).entry = load.actualEntry :=
  e.located.entry

theorem Loaded.width (e : Loaded load a) (off : Nat) :
    fetchWidth (address load.actualEntry off) off =
      if decide (off % 4 = 0) || !isRVC (halfword off) then 4 else 2 := by
  have align := e.alignment
  have mod : (address load.actualEntry off).toNat % 4 = off % 4 := by
    simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [fetchWidth,word_aligned_of_toNat,mod]


end Quic.OnCR.RISCV64
