import Proofs.QuicStreamAckedX86LinkMem
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

structure Launched (a : Invocation os) (k : Site) (s : Cpu) : Prop where
  pc : s.rip = childEntry (buffers a) k
  running : s.ms = none
  sp : s.regs.rsp = frame (buffers a) - 8
  link : s.mem.readSize .q s.regs.rsp = linkPC (buffers a) k
  fixed : Fixed a s
  saved : Saved (buffers a) a.initial (key a) s.mem
  writes : MemoryFrame (mutable os.profile (buffers a)) a.initial.mem s.mem

structure Inserting (a : Invocation os) (b : Bool) (s : Cpu) (r : Interval) : Prop
    extends Launched a (addSite b) s where
  ptr : s.regs.rbp = streamPtr a
  start : s.regs.r12 = r.start
  stop : s.regs.r13 = r.stop
  list : s.regs.rbx = streamPtr a + 200
  listArg : s.regs.rdi = streamPtr a + 200
  reqArg : s.regs.rsi = (buffers a).arg os.profile
  packet : Packed (buffers a) s.mem (input a).incoming 6

theorem launch_site (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (k : Site) (pc : Located a s (callOffset k)) :
    let t := launch (buffers a) k s
    Steps (buffers a).entry [callEvent (buffers a) k] s t ∧ Launched a k t ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have w := pushed_frame e.geometry s.mem (linkPC p k)
  refine ⟨launch_run e targets h k pc,⟨rfl,h.running,rfl,pushed_link e.geometry _ _,
    h.fixed,h.saved.push _,h.writes.trans (w.weaken fun _ => Or.inr)⟩,?_⟩
  exact keep_state w e.geometry.stateValid fun _ st sp => e.geometry.stateApart _ st (stack_in sp)

theorem launch_insert (e : Loaded l a) (targets : Targets (buffers a))
    (b : Bool) {r : Interval} (h : AddArgs a s (callOffset (addSite b)) r) :
    let t := launch (buffers a) (addSite b) s
    Steps (buffers a).entry [callEvent (buffers a) (addSite b)] s t ∧ Inserting a b t r ∧
      View (buffers a) (arena a t) (arena a s) := by
  obtain ⟨run,entered,view⟩ := launch_site e targets h.toControl _ h.pc
  refine ⟨run,⟨entered,h.ptr,h.start,h.stop,h.list,h.listArg,?_,h.packet.push _⟩,view⟩
  rw [arg_eq]
  exact h.reqArg

end Quic.StreamAcked.X86_64
