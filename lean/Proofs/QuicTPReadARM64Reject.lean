import Proofs.QuicTPReadARM64RejectSites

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

def rejectLog (b : Buffers) : List Event :=
  [⟨b.entry+184,4,[]⟩,
   ⟨b.entry+204,4,[]⟩,
   ⟨b.entry+208,4,[]⟩,
   ⟨b.entry+212,4,[]⟩]

theorem rejectScope (e : Loaded l a) : Scoped os.profile a.b (rejectLog a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 184)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 204)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 208)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 212)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem rejectTag (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 184 cur wire q) (status : reg s 0 = 2) :
    ∃ t, Route engine os.profile a.b c ((rejectLog a.b).map Observation.step) s t ∧
      LoopAt a t 1204 cur wire q := by
  have r0 := rejectStep0 (s := s) e h.frame h.live h.pc status
  let u1 := reject0 s
  have p1 : u1.pc = a.b.entry + 204 := by
    change s.pc + 20 = _
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  have r1 := rejectStep1 (s := u1) e h.frame h.live p1
  let u2 := reject1 u1
  have p2 : u2.pc = a.b.entry + 208 := by
    change u1.pc + 4 = _
    rw [p1];simp only [BitVec.add_assoc];rfl
  have r2 := rejectStep2 (s := u2) e h.frame h.live p2
  let u3 := reject2 u2
  have p3 : u3.pc = a.b.entry + 212 := by
    change u2.pc + 4 = _
    rw [p2];simp only [BitVec.add_assoc];rfl
  have r3 := rejectStep3 (s := u3) e h.frame h.live p3 rfl
  let u4 := reject3 u3
  have p4 : u4.pc = a.b.entry + 1204 := by
    change u3.pc + 992 = _
    rw [p3];simp only [BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (rejectLog a.b) s u4 := by
    have steps := r0.append (r1.append (r2.append (r3)))
    exact steps
  exact ⟨_,.block path (rejectScope e),h.frame,h.live,p4,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩

end Quic.TPRead.ARM64
