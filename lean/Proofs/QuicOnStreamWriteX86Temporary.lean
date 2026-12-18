import Proofs.QuicOnStreamWriteX86Decision

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {d : Nat} {v w : Address}

def localAt (b : Buffers) (d : Nat) := frameBase b + BitVec.ofNat 64 d

theorem temp_position (e : Loaded load a) (hi : d+8 ≤ 72) (aligned : d%8 = 0) :
    Cell os.profile a.b (localAt a.b d) ∧
    (localAt a.b d).toNat = (a.b.fp os.profile).toNat + d := by
  have size : Registered.frame os.profile = 72 := by cases os <;> rfl
  have eq : localAt a.b d = a.b.fp os.profile + BitVec.ofNat 64 d := by
    rw [localAt,frame_eq a.b os]
  exact ⟨e.geometry.cell eq (by omega) aligned,
    (e.geometry.slot (n := 8) eq (by omega) (by decide) aligned).2.1⟩

theorem temp_store (e : Loaded load a) (c : Control a m s) (lo : 8 ≤ d)
    (hi : d + 8 ≤ 40) (aligned : d%8 = 0)
    (eq : bytes t.mem = written (bytes s.mem) (localAt a.b d) w) :
    View a.b (bytes t.mem) m ∧ Spill (saveBase a.b) (saved a) (bytes t.mem) ∧
    wordAt (bytes t.mem) (frameBase a.b) = a.b.event := by
  obtain ⟨cell,pos⟩ := temp_position e (d := d) (by omega) aligned
  rw [eq]
  refine ⟨c.view.stack e.geometry cell.read _,?_,?_⟩
  · intro j hj
    have savedPos := saved_position e j hj
    change j < 4 at hj
    rw [wordPreserved _ _ _ _ (by omega)]
    exact c.spill j hj

  · rw [wordPreserved _ _ _ _ (by rw [frame_eq _ os]; omega)]
    exact c.event

theorem request_addr (b : Buffers) (os : OS) :
    b.request os.profile = frameBase b + 16 := by
  rw [Geometry.request_eq,← frame_eq b os]
  cases os <;> rfl

theorem output_addr (b : Buffers) (os : OS) :
    b.output os.profile = frameBase b + 24 := by
  rw [Geometry.output_eq,← frame_eq b os]
  cases os <;> rfl

theorem request_cell (e : Loaded load a) :
    Cell os.profile a.b (a.b.request os.profile) :=
  ⟨Geometry.inStack e.geometry.request.1,e.geometry.request.1,
    subvalid e.geometry.scratch e.geometry.request.1,e.geometry.request.2.2⟩

theorem output_cell (e : Loaded load a) :
    Cell os.profile a.b (a.b.output os.profile) :=
  ⟨Geometry.inStack e.geometry.output.1,e.geometry.output.1,
    subvalid e.geometry.scratch e.geometry.output.1,e.geometry.output.2.2⟩

theorem request_store (e : Loaded load a) (c : Control a m s)
    (prior : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset)
    (eq : bytes t.mem = written (bytes s.mem) (a.b.request os.profile) w) :
    View a.b (bytes t.mem) m ∧ Spill (saveBase a.b) (saved a) (bytes t.mem) ∧
    wordAt (bytes t.mem) (frameBase a.b) = a.b.event ∧
    wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧ wordAt (bytes t.mem) (a.b.request os.profile) = w := by
  have addr : a.b.request os.profile = localAt a.b 16 := request_addr a.b os
  have store := eq
  rw [addr] at store
  obtain ⟨view,spill,event⟩ := temp_store e c (t := t) (d := 16) (w := w)
    (by decide) (by decide) (by decide) store
  refine ⟨view,spill,event,?_,by rw [eq,wordWritten]⟩
  have one := e.geometry.locator.2.1
  have two := e.geometry.request.2.1
  have p : locatorAt os.profile = 8 := by cases os <;> rfl
  have q : Geometry.requestAt os.profile = 16 := by cases os <;> rfl
  rw [eq,wordPreserved _ _ _ _ (by omega)]
  exact prior

end Quic.OnStreamWrite.X86_64
