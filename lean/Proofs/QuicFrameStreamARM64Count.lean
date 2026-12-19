import Proofs.QuicFrameStreamArguments
import Proofs.QuicFrameStreamARM64Front

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


def countWords (q : Request) (h : Header) :=
  partialWords q h ++ [BitVec.ofNat 64 h.count]

structure Counted (a : Invocation os) (h : Header) (s : State) : Prop where
  base : Epilogue a (original a) s
  words : Records os.profile a.b (bytes s.mem) (countWords a.input.q h)
  answer : decoded a.input = some h
  state : reg s 19 = a.b.state
  packet : reg s 20 = a.b.packet
  output : reg s 21 = a.b.output
  kind : reg s 22 = BitVec.ofNat 64 a.input.q.kind
  cursor : reg s 9 = BitVec.ofNat 64 h.cursor
  length : reg s 11 = BitVec.ofNat 64 h.count

def countLog (p : Buffers) : List Event :=
  [⟨p.entry + 184, 4, [(.write, frameBase p + 88, 8)]⟩]

theorem writeCount (e : Loaded load a) {h : Header} (d : Chosen a h s) (p : At a s 184) :
    ∃ t, Runs a (countLog (buffers a)) s t ∧ Counted a h t ∧ At a t 188 := by
  have c := d.base
  have cell := e.geometry.args_fit 24 (by decide) (by decide)
  let dest := (buffers a).args os.profile + BitVec.ofNat 64 24
  let val := BitVec.ofNat 64 h.count
  have pos : frameBase (buffers a) + 88 = dest := by
    unfold dest
    rw [args_eq,BitVec.add_assoc]
    rfl
  have whereAt : s.sp + 88 = dest := by rw [c.sp,pos]
  let u := opf9002feb s
  have run := site46 e p (aligned_sp e c.sp) (by rw [whereAt]; exact c.frame.write e _ _ (.inr (.inr cell.write)))
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u) (v := dest) (w := val)
    (.inr cell.write) (by rw [← whereAt]; unfold val; rw [← d.length]; rfl)
  have pu : At a u 188 := by
    refine ⟨?_,c.live,frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have view : View a.b (bytes u.mem) (original a) := by
    rw [mem]; exact c.view.stack e.geometry cell.read _
  have words : Records os.profile a.b (bytes u.mem) (countWords a.input.q h) := by
    rw [mem]; exact d.words.push e.geometry val (by simp [partialWords]) rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes u.mem) := by
    rw [mem]; exact spill_keep e c.spill (d := 24) (by decide) val
  refine ⟨u,?_,⟨⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,words,d.answer,
    d.state,d.packet,d.output,d.kind,d.cursor,d.length⟩,pu⟩
  simpa [observe,countLog,c.sp] using run

end Quic.FrameStream.ARM64
