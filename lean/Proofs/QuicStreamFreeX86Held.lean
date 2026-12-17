import Proofs.QuicStreamFreeX86Push
import Proofs.QuicStreamFreeX86ConnAtRun
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {ret value : Address} {d : Nat}

structure Held (a : Invocation os) (m : Bytes) (s : Cpu) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes s.mem) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes s.mem)
  live : s.ms = none
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  state : s.regs.r15 = (buffers a).state
  stream : s.regs.rbp = ptr (buffers a) a.input.layout.stream

structure Resumed (a : Invocation os) (m : Bytes) (s : Cpu) (ret value : Address) : Prop extends Held a m s where
  pc : s.rip = ret
  sp : s.regs.rsp = frameBase (buffers a)
  result : s.mem.readSize .q (outputCell (buffers a)) = value

theorem Control.held (c : Control a m s) : Held a m s :=
  ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.state,c.stream⟩

theorem Held.read (e : Loaded load a) (h : Held a m s) (fit : d + 8 ≤ (buffers a).extent) :
    s.mem.readSize .q (ptr (buffers a) d) = BitVec.ofNat 64 (readLE m d 8) :=
  (read_word _ _ (e.geometry.stateWord fit)).trans
    (h.view.read e.geometry fit)

theorem Held.resume (e : Loaded load a) (h : Held a m s)
    (stack : s.regs.rsp = (buffers a).sp - 128)
    (post : Looked a s t ret value) : Resumed a m t ret value := by
  obtain ⟨f,mem⟩ := post.frame e h.frame
  have out := outputCell_fit e
  have view := h.view.stack e.geometry out.read value
  have spill := outputCell_store e h.spill value
  rw [← mem] at view spill
  have kept := post.kept
  simp only [Quic.ConnAt.X86_64.nonvolatile,Prod.mk.injEq] at kept
  refine ⟨⟨f,view,spill,post.live,post.same.trans h.ambient,kept.2.2.2.2.2.trans h.state,
    kept.2.1.trans h.stream⟩,post.pc,?_,?_⟩
  · rw [post.sp,stack,lookup_rsp]
  · rw [read_word _ _ out.fit,mem,wordWritten]

theorem Held.push_link (e : Loaded load a) (h : Held a m s) (stack : s.regs.rsp = frameBase (buffers a))
    (dest : Address) :
    let t := {s with regs := {s.regs with rsp := s.regs.rsp - 8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := dest}
    Held a m t ∧ t.regs.rsp = (buffers a).sp - 128 ∧
    t.mem.readSize .q t.regs.rsp = s.rip + 5 ∧
    wordAt (bytes t.mem) (inputCell (buffers a)) = wordAt (bytes s.mem) (inputCell (buffers a)) := by
  let t := {s with regs := {s.regs with rsp := s.regs.rsp - 8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5), rip := dest}
  have addr : s.regs.rsp-8 = (buffers a).sp-128 := by rw [stack]; unfold frameBase; bv_omega
  have cell := nested_slot e
  obtain ⟨f,mem⟩ := store_at e h.frame (t := t) (w := s.rip+5) (.inr cell.write) (by rw [← addr])
  refine ⟨⟨f,?_,?_,h.live,h.ambient,h.state,h.stream⟩,addr,?_,?_⟩
  · change View _ (bytes t.mem) m
    rw [mem]
    exact h.view.stack e.geometry cell.read _
  · change Spill _ _ (bytes t.mem)
    rw [mem]
    have eq : (buffers a).sp-128 = (buffers a).stackBase os.profile + BitVec.ofNat 64 0 := by
      unfold Buffers.stackBase
      rw [(sizes os (buffers a)).stack,BitVec.add_zero]
      rfl
    rw [eq]
    exact free_cell e (by decide) (by decide) h.spill _
  · change t.mem.readSize .q (s.regs.rsp-8) = _
    rw [addr,read_word _ _ cell.fit,mem,wordWritten]
  · change wordAt (bytes t.mem) _ = _
    rw [mem]
    apply wordPreserved
    left
    have lo := e.geometry.stackNonWrapping
    rw [(sizes os (buffers a)).stack] at lo
    unfold inputCell frameBase
    bv_omega

end Quic.StreamFree.X86_64
