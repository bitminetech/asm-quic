import Proofs.QuicTPReadARM64SizeErrorSites

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

def sizeStatusLog (b : Buffers) : List Event :=
  [⟨b.entry+300,4,[]⟩]

theorem sizeStatusScope (e : Loaded l a) : Scoped os.profile a.b (sizeStatusLog a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 300)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sizeStatus (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 300 cur wire q) (status : reg s 0 = 2) :
    ∃ t, Route engine os.profile a.b c ((sizeStatusLog a.b).map Observation.step) s t ∧
      LoopAt a t 320 cur wire q := by
  have r0 := sizeErrorStep0 (s := s) e h.frame h.live h.pc status
  let u1 := sizeError0 s
  have p1 : u1.pc = a.b.entry + 320 := by
    change s.pc + 20 = _
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (sizeStatusLog a.b) s u1 := r0
  exact ⟨_,.block path (sizeStatusScope e),h.frame,h.live,p1,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩

def absentSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+320,4,[]⟩,
   ⟨b.entry+324,4,[]⟩,
   ⟨b.entry+328,4,[]⟩]

theorem absentSizeScope (e : Loaded l a) : Scoped os.profile a.b (absentSizeLog a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 320)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 324)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 328)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem absentSize (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 320 cur wire q) :
    ∃ t, Route engine os.profile a.b c ((absentSizeLog a.b).map Observation.step) s t ∧
      LoopAt a t 1204 cur wire q := by
  let u1 := s
  have p1 := h.pc
  have r1 := sizeErrorStep1 (s := u1) e h.frame h.live p1
  let u2 := sizeError1 u1
  have p2 : u2.pc = a.b.entry + 324 := by
    change u1.pc + 4 = _
    rw [p1];simp only [BitVec.add_assoc];rfl
  have r2 := sizeErrorStep2 (s := u2) e h.frame h.live p2
  let u3 := sizeError2 u2
  have p3 : u3.pc = a.b.entry + 328 := by
    change u2.pc + 4 = _
    rw [p2];simp only [BitVec.add_assoc];rfl
  have r3 := sizeErrorStep3 (s := u3) e h.frame h.live p3 rfl
  let u4 := sizeError3 u3
  have p4 : u4.pc = a.b.entry + 1204 := by
    change u3.pc + 876 = _
    rw [p3];simp only [BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (absentSizeLog a.b) s u4 := by
    have steps := r1.append (r2.append r3)
    exact steps
  exact ⟨_,.block path (absentSizeScope e),h.frame,h.live,p4,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩

end Quic.TPRead.ARM64
