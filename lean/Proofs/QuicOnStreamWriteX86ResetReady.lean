import Proofs.QuicOnStreamWriteX86Chain

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Restorable (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  reserved : s.regs.r14 = a.initial.regs.r14 ∧
    s.regs.r15 = a.initial.regs.r15
  sp : s.regs.rsp = frameBase (buffers a)

variable {m : Bytes}

theorem Control.restorable (c : Control a m s) : Restorable a m s :=
  ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp⟩

theorem error_addr (b : Buffers) (os : OS) :
    b.error os.profile = frameBase b := by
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
  have er : Geometry.errorAt os.profile = 0 := by cases os <;> rfl
  have ix : locatorAt os.profile = 8 := by cases os <;> rfl
  rw [eq]
  refine ⟨c.view.stack e.geometry (error_cell e).read _,?_,?_,wordWritten _ _ _⟩
  · intro j hj
    have addr := saved_position e j hj
    change j < 4 at hj
    rw [wordPreserved _ _ _ _ (by omega)]
    exact c.spill j hj
  · rw [wordPreserved _ _ _ _ (by omega)]
    exact slot

theorem push_link (e : Loaded load a) (f : Framed a s) (sp : s.regs.rsp = frameBase a.b)
    (view : View a.b (bytes s.mem) m) (spill : Spill (saveBase a.b) (saved a) (bytes s.mem))
    (slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset)
    (zero : wordAt (bytes s.mem) (a.b.error os.profile) = 0)
    (link : Address) (store : t.mem = s.mem.writeSize .q (s.regs.rsp-8) link) :
    Framed a t ∧ View a.b (bytes t.mem) m ∧ Spill (saveBase a.b) (saved a) (bytes t.mem) ∧
    wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧
    wordAt (bytes t.mem) (a.b.error os.profile) = 0 ∧
    t.mem.readSize .q (frameBase a.b-8) = link := by
  rw [sp] at store
  obtain ⟨cell,below⟩ := nested_cell e
  unfold buffers at cell below
  obtain ⟨frame,mem⟩ := store_at e f (.inr cell.write) store
  have top := below
  rw [frame_eq _ os] at top
  rw [read_word _ _ cell.fit,mem]
  refine ⟨frame,view.stack e.geometry cell.read _,?_,?_,?_,wordWritten _ _ _⟩
  · intro j hj
    have addr := saved_position e j hj
    rw [wordPreserved _ _ _ _ (by rw [frame_eq _ os];omega)]
    exact spill j hj
  · have := e.geometry.locator.2.1
    rw [wordPreserved _ _ _ _ (by rw [frame_eq _ os];omega)]
    exact slot
  · have := e.geometry.error.2.1
    rw [wordPreserved _ _ _ _ (by rw [frame_eq _ os];omega)]
    exact zero

structure ResetReady (a : Invocation os) (s : Cpu) : Prop where
  frame : Framed a s
  view : View a.b (bytes s.mem) (original a)
  spill : Spill (saveBase a.b) (saved a) (bytes s.mem)
  slot : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset
  zero : wordAt (bytes s.mem) (a.b.error os.profile) = 0
  pc : s.rip = a.b.reset
  link : s.mem.readSize .q (frameBase a.b - 8) = a.b.entry + 277
  state : s.regs.rdi = a.b.state
  offset : s.regs.rsi = a.b.locator os.profile
  error : s.regs.rdx = a.b.error os.profile
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  reserved : s.regs.r14 = a.initial.regs.r14 ∧
    s.regs.r15 = a.initial.regs.r15
  sp : s.regs.rsp = frameBase (buffers a) - 8

end Quic.OnStreamWrite.X86_64
