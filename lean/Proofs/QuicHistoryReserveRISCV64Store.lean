import Proofs.QuicHistoryReserveSpan
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Finish
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open HeapAlloc.RISCV64 (patch)
open HeapAlloc (Write)

variable {data : Bytes} {i : Nat}

def ramPut (c : Call) (s : RAMMachine) (i : Nat) (x : Address) :=
  patch s (c.g.physical (Offset c.g.d.b.state i)) 8 x

theorem Ready.store (h : Ready c data s) (fit : Span c.g.d i 8) (x : Address) :
    Ready c ((Write.mk i 8 x.toNat).apply data) (ramPut c s i x) := by
  have ok := fit.access (by decide)
  have view : View c ((Write.mk i 8 x.toNat).apply data) 13 (ramPut c s i x) := by
    unfold View ramPut
    rw [putView c s _ x (fit.bound (by decide)) ⟨.inr rfl,fit.even (by decide),.inl ok⟩]
    exact h.view.store fit.fit
  have keep := patchControl c s (Offset c.g.d.b.state i) x
    ⟨.inr rfl,fit.even (by decide),.inl ok⟩
  exact ⟨view,⟨h.stable.1,fun j hj => (h.stable.2 j hj).trans (keep.2 j (.inl hj))⟩,
    h.frame.extend keep,h.sp⟩


def triple (c : Call) (s : RAMMachine) (i : Nat) (x y z : Address) :=
  ramPut c (ramPut c (ramPut c s i x) (i+8) y) (i+16) z

theorem Ready.tripleStore (h : Ready c data s) (fit : Span c.g.d i 24) (x y z : Address) :
    Ready c (publish data i x.toNat y.toNat z.toNat) (triple c s i x y z) :=
  ((h.store (fit.take (by decide)) x).store (fit.part 8 (by decide) (by decide)) y).store
    (fit.part 16 (by decide) (by decide)) z

theorem Ready.copy (h : Ready c data s) {j : Nat} (fit : Span c.g.d i 24) :
    Ready c (copyStep data j i) (triple c s i (word data j) (word data (j+8)) (word data (j+16))) := by
  have ht := h.tripleStore fit (word data j) (word data (j+8)) (word data (j+16))
  rw [wordNat,wordNat,wordNat] at ht
  exact ht

end Quic.HistoryReserve.RVBody
