import Proofs.QuicHistoryReserveSpan
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Finish

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}


variable {data : Bytes} {i : Nat}

def ramPut (c : Call os) (s : State) (i : Nat) (x : Address) :=
  { s with mem := s.mem.write64 (Offset c.d.b.state i) x }

theorem Ready.store (h : Ready c data s) (fit : Span c.d i 8) (x : Address) :
    Ready c ((Write.mk i 8 x.toNat).apply data) (ramPut c s i x) := by
  have ok := fit.access (by decide)
  have view : View c ((Write.mk i 8 x.toNat).apply data) 12 (ramPut c s i x) := by
    unfold View ramPut
    dsimp only
    rw [putView s.mem _ x (fit.bound (by decide))]
    exact h.view.store fit.fit
  have frame : Frame c (ramPut c s i x) :=
    h.frame.extend (Quic.StreamDropRx.ARM64.MemoryFrame.word
      (allowed := c.d.b.ram.Contains) s.mem (Offset c.d.b.state i) x
      (fun _ hit => HeapAlloc.Registered.offset_in c.d.valid.state ok hit)) (fun _ hit => .inl hit)
  exact ⟨view,frame.permits,frame,h.live,h.sp,h.vectors,h.platform⟩


def triple (c : Call os) (s : State) (i : Nat) (x y z : Address) :=
  ramPut c (ramPut c (ramPut c s i x) (i+8) y) (i+16) z

theorem Ready.tripleStore (h : Ready c data s) (fit : Span c.d i 24) (x y z : Address) :
    Ready c (publish data i x.toNat y.toNat z.toNat) (triple c s i x y z) :=
  ((h.store (fit.take (by decide)) x).store (fit.part 8 (by decide) (by decide)) y).store
    (fit.part 16 (by decide) (by decide)) z

theorem Ready.copy (h : Ready c data s) {j : Nat} (fit : Span c.d i 24) :
    Ready c (copyStep data j i) (triple c s i (word data j) (word data (j+8)) (word data (j+16))) := by
  have ht := h.tripleStore fit (word data j) (word data (j+8)) (word data (j+16))
  rw [wordNat,wordNat,wordNat] at ht
  exact ht


end Quic.HistoryReserve.ARM64
