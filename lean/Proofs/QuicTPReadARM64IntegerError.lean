import Proofs.QuicTPReadARM64IntegerErrorSites
import Proofs.QuicTPReadInteger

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

variable {q : Pending} {key : Nat}

def integerStatusLog (b : Buffers) : List Event :=
  [⟨b.entry+516,4,[]⟩]

theorem integerStatusScope (e : Loaded l a) : Scoped os.profile a.b (integerStatusLog a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 516)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem integerStatus (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 516 cur wire q) (status : reg s 0 = 2)
    (args : IntegerArgs a s key last) :
    ∃ t, Route engine os.profile a.b c ((integerStatusLog a.b).map Observation.step) s t ∧
      LoopAt a t 536 cur wire q ∧ IntegerArgs a t key last := by
  have r0 := integerErrorStep0 (s := s) e h.frame h.live h.pc status
  let u1 := integerError0 s
  have p1 : u1.pc = a.b.entry + 536 := by
    change s.pc + 20 = _
    rw [h.pc];simp only [BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (integerStatusLog a.b) s u1 := r0
  exact ⟨_,.block path (integerStatusScope e),⟨h.frame,h.live,p1,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,⟨args.tag,args.finish⟩⟩

def zeroIntegerLog (b : Buffers) : List Event :=
  [⟨b.entry+536,4,[]⟩,
   ⟨b.entry+540,4,[]⟩]

theorem zeroIntegerScope (e : Loaded l a) : Scoped os.profile a.b (zeroIntegerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 536)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 540)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem zeroInteger (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 536 cur wire q) (args : IntegerArgs a s key last) :
    ∃ t, Route engine os.profile a.b c ((zeroIntegerLog a.b).map Observation.step) s t ∧
      LoopAt a t 544 cur wire q ∧ IntegerArgs a t key last ∧
      reg t 0 = 0 ∧ reg t 1 = 0 := by
  let u1 := s
  have p1 := h.pc
  have r1 := integerErrorStep1 (s := u1) e h.frame h.live p1
  let u2 := integerError1 u1
  have p2 : u2.pc = a.b.entry + 540 := by
    change u1.pc + 4 = _
    rw [p1];simp only [BitVec.add_assoc];rfl
  have r2 := integerErrorStep2 (s := u2) e h.frame h.live p2
  let u3 := integerError2 u2
  have p3 : u3.pc = a.b.entry + 544 := by
    change u2.pc + 4 = _
    rw [p2];simp only [BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (zeroIntegerLog a.b) s u3 := by
    exact r1.append r2
  exact ⟨_,.block path (zeroIntegerScope e),
    ⟨h.frame,h.live,p3,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,
    ⟨args.tag,args.finish⟩,rfl,rfl⟩

end Quic.TPRead.ARM64
