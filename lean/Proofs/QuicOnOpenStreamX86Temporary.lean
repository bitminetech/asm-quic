import Proofs.QuicOnOpenStreamX86Gate
import Proofs.QuicOnOpenStreamRequest

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.HeapAlloc (noBlock)

variable {m : Bytes} {d : Nat} {v w : Address}

def localAt (b : Buffers) (d : Nat) := frameBase b + BitVec.ofNat 64 d

theorem temp_position (e : Loaded load a) (hi : d+8 ≤ 88) (aligned : d%8 = 0) :
    Cell os.profile a.b (localAt a.b d) ∧
    (localAt a.b d).toNat = (a.b.fp os.profile).toNat + d := by
  have size : Registered.frame os.profile = 88 := by cases os <;> rfl
  have eq : localAt a.b d = a.b.fp os.profile + BitVec.ofNat 64 d := by
    rw [localAt,frame_eq a.b os]
  exact ⟨e.geometry.cell eq (by omega) aligned,
    (e.geometry.slot (n := 8) eq (by omega) (by decide) aligned).2.1⟩

theorem temp_store (e : Loaded load a) (c : Control a m s) (lo : 8 ≤ d)
    (hi : d + 8 ≤ 72) (aligned : d%8 = 0)
    (eq : bytes t.mem = written (bytes s.mem) (localAt a.b d) w) :
    View a.b (bytes t.mem) m ∧ Spill (saveBase a.b) (saved a) (bytes t.mem) ∧
    wordAt (bytes t.mem) (frameBase a.b) = a.b.event := by
  obtain ⟨cell,pos⟩ := temp_position e (d := d) (by omega) aligned
  rw [eq]
  refine ⟨c.view.stack e.geometry cell.read _,?_,?_⟩
  · intro j hj
    have savedPos := saved_position e j hj
    change j < 2 at hj
    rw [wordPreserved _ _ _ _ (by omega)]
    exact c.spill j hj

  · rw [wordPreserved _ _ _ _ (by rw [frame_eq _ os]; omega)]
    exact c.event

theorem request_staged (e : Loaded load a) (first : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset)
    (eq : bytes t.mem = written (written (bytes s.mem) (localAt a.b 16) (BitVec.ofNat 64 noBlock))
      (localAt a.b 24) (BitVec.ofNat 64 a.x.tag)) :
    Staged os.profile a.b a.x (bytes t.mem) := by
  have one := e.geometry.request.2.1
  have sz : requestAt os.profile = 8 := by cases os <;> rfl
  have two := (temp_position e (d := 16) (by decide) (by decide)).2
  have three := (temp_position e (d := 24) (by decide) (by decide)).2
  refine staged_write (u := localAt a.b 16) (w := localAt a.b 24) first ?_ ?_ eq <;> omega

end Quic.OnOpenStream.X86_64
