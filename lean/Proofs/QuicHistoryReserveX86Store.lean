import Proofs.QuicHistoryReserveSpan
import Proofs.QuicStreamDropRxX86Memory
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Finish

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}


variable {data : Bytes} {i : Nat}

def ramPut (c : Call os) (s : Cpu) (i : Nat) (x : Address) :=
  { s with mem := s.mem.writeSize .q (Offset c.d.b.state i) x }

theorem Ready.store (h : Ready c data s) (fit : Span c.d i 8) (x : Address) :
    Ready c ((Write.mk i 8 x.toNat).apply data) (ramPut c s i x) := by
  have ok := fit.access (by decide)
  have view : View c ((Write.mk i 8 x.toNat).apply data) 6 (ramPut c s i x) := by
    unfold View ramPut
    dsimp only
    rw [putView s.mem _ x (fit.bound (by decide))]
    exact h.view.store fit.fit
  have frame : Frame c (ramPut c s i x) := by
    intro a out stack
    have keep := Quic.StreamDropRx.X86_64.MemoryFrame.word
      (allowed := c.d.b.ram.Contains) s.mem (Offset c.d.b.state i) x
      (fun _ hit => HeapAlloc.Registered.offset_in c.d.valid.state ok hit)
    exact (keep a out).trans (h.frame a out stack)
  exact ⟨view,view.images,frame,h.live,h.sp,h.ambient⟩


theorem localPreserved {j : Nat} (fit : Span c.d i 8) (x : Address) (bound : j+8 ≤ 120) :
    localWord c (ramPut c s i x) j = localWord c s j := by
  have sj : 8+j+8 ≤ stackLimit os.profile := by
    have eq : stackLimit os.profile = 136 := by cases os <;> rfl
    omega
  have eq : Offset (fp c.d.b) j = slot c.d.b os.profile (8+j) := by
    unfold slot
    rw [stackFrame]
    simp only [Offset,stack,fp,BitVec.ofNat_add]
    bv_omega
  have top : (slot c.d.b os.profile (8+j)).toNat+8 ≤ 2^64 :=
    Nat.le_trans (slotWithin c.d sj).2 c.d.valid.frame
  unfold localWord ramPut
  dsimp only
  rw [eq,read8View _ _ top,read8View s.mem _ top,putView _ _ _ (fit.bound (by decide))]
  apply congrArg (BitVec.ofNat 64)
  apply readStackStable c.d sj
  have sub : Within ⟨Offset c.d.b.state i,8⟩ c.d.b.ram := fit.access (by decide)
  exact fun _ out => putOther (fun hit => out (sub.covers hit))

def triple (c : Call os) (s : Cpu) (i : Nat) (x y z : Address) :=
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


end Quic.HistoryReserve.X86_64
