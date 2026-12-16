import Proofs.QuicRecordGoneSpaceValue
import Expected.QuicRecordGoneX86SpaceRaw
import Proofs.QuicRecordGoneX86Start
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


def pn (a : Invocation os) := pnIndex (bytes a.initial.mem) (buffers a)

theorem index_bits (a : Invocation os) :
    ((packed a >>> (16 : Nat)) &&& 255) = pn a := index_mask _ _

theorem index_bound (a : Invocation os) : (pn a).toNat < 3 := index_lt a.input

theorem Control.localStore (e : Loaded l a) (h : Control a s) {m : Bytes}
    (prior : View (buffers a) (arena a s) m) (i : Nat) (fit : i+8 ≤ 32) (v : Address)
    (mem : t.mem = putLocal (buffers a) s.mem i v)
    (live : t.ms = none) (sp : t.regs.rsp = frame (buffers a)) (fixed : Fixed a t) :
    Control a t ∧ View (buffers a) (arena a t) m ∧
    getLocal (buffers a) t.mem i = v := by
  have stack := local_frame e.geometry s.mem i fit v
  have saves := h.saved.put e.geometry i fit v
  have read := local_written e.geometry s.mem i fit v
  rw [← mem] at stack saves read
  refine ⟨⟨live,sp,fixed,saves,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,?_,read⟩
  exact View.trans (keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)) prior

structure SpaceStart (a : Invocation os) (s : Cpu) : Prop extends Launched a .space s where
  base : s.regs.r15 = (buffers a).state
  recPtr : s.regs.rbp = (recordPtr a)
  connPtr : s.regs.rbx = (connection a)
  ack : s.regs.r12 = (acked a)
  detail : s.regs.r13 = packed a
  arg : s.regs.rdi = (buffers a).arg os.profile
  out : s.regs.rsi = (buffers a).output os.profile
  indexWord : getLocal (buffers a) s.mem 0 = pn a
  view : View (buffers a) (arena a s) (afterFlight (arena a a.initial) (req a))

end Quic.RecordGone.X86_64