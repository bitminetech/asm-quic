import Proofs.QuicOnStreamWriteARM64Chain

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Restorable (a : Invocation os) (m : Bytes) (s : State) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    s.regs.read 25 = a.initial.regs.read 25 ∧
    s.regs.read 26 = a.initial.regs.read 26 ∧
    s.regs.read 27 = a.initial.regs.read 27 ∧
    s.regs.read 28 = a.initial.regs.read 28 ∧
    s.regs.read 31 = a.initial.regs.read 31
  sp : s.sp = frameBase (buffers a)

variable {m : Bytes}

theorem Control.restorable (c : Control a m s) : Restorable a m s :=
  ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩

theorem error_addr (b : Buffers) (os : OS) :
    b.error os.profile = frameBase b + 72 := by
  rw [Geometry.error_eq,← frame_eq b os]
  cases os <;> rfl

theorem error_cell (e : Loaded load a) : Cell os.profile a.b (a.b.error os.profile) :=
  ⟨Geometry.inStack e.geometry.error.1,e.geometry.error.1,
    subvalid e.geometry.scratch e.geometry.error.1,e.geometry.error.2.2⟩

theorem error_store (e : Loaded load a) (c : Control a m s)
    (slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset)
    (eq : bytes t.mem = written (bytes s.mem) (a.b.error os.profile) 0) :
    View a.b (bytes t.mem) m ∧ Spill (saveBase a.b) (saved a) (bytes t.mem) ∧
    wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧ wordAt (bytes t.mem) (a.b.error os.profile) = 0 := by
  have pos := e.geometry.error.2.1
  have idx := e.geometry.locator.2.1
  have er : Geometry.errorAt os.profile = 72 := by cases os <;> rfl
  have ix : locatorAt os.profile = 64 := by cases os <;> rfl
  rw [eq]
  refine ⟨c.view.stack e.geometry (error_cell e).read _,?_,?_,wordWritten _ _ _⟩
  · intro j hj
    have addr := saved_position e j hj
    change j < 8 at hj
    rw [wordPreserved _ _ _ _ (by omega)]
    exact c.spill j hj
  · rw [wordPreserved _ _ _ _ (by omega)]
    exact slot

structure ResetReady (a : Invocation os) (s : State) : Prop where
  frame : Framed a s
  view : View a.b (bytes s.mem) (original a)
  spill : Spill (saveBase a.b) (saved a) (bytes s.mem)
  slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset
  zero : wordAt (bytes s.mem) (a.b.error os.profile) = 0
  pc : s.pc = a.b.reset
  link : reg s 30 = a.b.entry + 264
  state : reg s 0 = a.b.state
  offset : reg s 1 = a.b.locator os.profile
  error : reg s 2 = a.b.error os.profile
  live : s.status = .Running
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧
    s.regs.read 25 = a.initial.regs.read 25 ∧
    s.regs.read 26 = a.initial.regs.read 26 ∧
    s.regs.read 27 = a.initial.regs.read 27 ∧
    s.regs.read 28 = a.initial.regs.read 28 ∧
    s.regs.read 31 = a.initial.regs.read 31
  sp : s.sp = frameBase (buffers a)

end Quic.OnStreamWrite.ARM64
