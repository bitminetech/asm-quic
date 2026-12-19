import Proofs.QuicFrameStreamArguments
import Proofs.QuicFrameStreamX86Front

namespace Quic.FrameStream.X86_64

open X86
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


def countWords (q : Request) (h : Header) :=
  partialWords q h ++ [BitVec.ofNat 64 h.count]

structure Counted (a : Invocation os) (h : Header) (s : Cpu) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (countWords a.input.q h)
  answer : decoded a.input = some h
  state : s.regs.rbx = a.b.state
  packet : s.regs.rbp = a.b.packet
  output : s.regs.r12 = a.b.output
  kind : s.regs.r13 = BitVec.ofNat 64 a.input.q.kind
  cursor : s.regs.r10 = BitVec.ofNat 64 h.cursor
  length : s.regs.rax = BitVec.ofNat 64 h.count

def countLog (p : Buffers) : List Event :=
  [⟨p.entry + 174, 5, [(.write, frameBase p + 56, 8)]⟩]

theorem writeCount (e : Loaded load a) {h : Header} (d : Chosen a h s) (p : At a s 174) :
    ∃ t, Runs a (countLog (buffers a)) s t ∧ Counted a h t ∧ At a t 179 := by
  have c := d.base
  have cell := e.geometry.args_fit 24 (by decide) (by decide)
  let dest := (buffers a).args os.profile + BitVec.ofNat 64 24
  let val := BitVec.ofNat 64 h.count
  have pos : frameBase (buffers a) + 56 = dest := by
    unfold dest
    rw [args_eq,BitVec.add_assoc]
    rfl
  have whereAt : s.regs.rsp + 56 = dest := by rw [c.sp,pos]
  let u := op4889442438 s
  have run := site51 e p
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u) (v := dest) (w := val)
    (.inr cell.write) (by rw [← whereAt]; unfold val; rw [← d.length]; rfl)
  have pu : At a u 179 := by
    refine ⟨?_,c.live,frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have view : View a.b (bytes u.mem) (original a) := by
    rw [mem]; exact c.view.stack e.geometry cell.read _
  have words : Records os.profile a.b (bytes u.mem) (countWords a.input.q h) := by
    rw [mem]; exact d.words.push e.geometry val (by simp [partialWords]) rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes u.mem) := by
    rw [mem]; exact spill_keep e c.spill (d := 24) (by decide) val
  refine ⟨u,?_,⟨⟨frame,view,spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,words,d.answer,
    d.state,d.packet,d.output,d.kind,d.cursor,d.length⟩,pu⟩
  simpa [observe,countLog,c.sp,p.pc,Regs.get,Ea.addr,Ea.offset,Size.bytes] using run

end Quic.FrameStream.X86_64
