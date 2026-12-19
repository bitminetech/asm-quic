import Proofs.QuicFrameNewCidARM64Field

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def saveLog (os : OS) (p : Buffers) (n : Nat) : List Event :=
  [⟨p.entry + 128, 4, [(.write, p.staged os.profile + BitVec.ofNat 64 (8*n), 8)]⟩,
   ⟨p.entry + 132, 4, []⟩]

theorem saveField (e : Loaded load a) {xs : List Address} {k v : Address} {i : Nat}
    (q : Produced a xs k i v s) (pc : At a s 128) (room : xs.length < 6) :
    ∃ t, Runs a (saveLog os (buffers a) xs.length) s t ∧
      Produced a (xs ++ [v]) k i v t ∧ At a t 136 := by
  have z := q.reading
  have h := z.fixed
  have c := h.base
  have cell := e.geometry.args_fit (8*xs.length) (by omega) (by omega)
  let dest := (buffers a).staged os.profile + BitVec.ofNat 64 (8*xs.length)
  have inc : dest + 8 = (buffers a).staged os.profile + BitVec.ofNat 64 (8*(xs ++ [v]).length) := by
    unfold dest
    simp only [List.length_append,List.length_singleton,Nat.mul_add,Nat.mul_one,
      BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have pos : reg s 2 + 0 = dest := by rw [h.ptr]; exact BitVec.add_zero _
  let u := opf9000046 s
  have r35 := site32 e pc (by rw [pos];exact c.frame.write e _ _ (.inr cell.write))
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u) (w := v) (v := dest)
    (.inr cell.write) (by rw [← pos,← q.result];rfl)
  have pu : At a u 132 := by
    refine ⟨?_,c.live,frame⟩
    change s.pc + 4 = _
    rw [pc.pc,BitVec.add_assoc]
    rfl
  let t := op91002042 u
  have run := r35.append (site33 e pu)
  have pt : At a t 136 := by
    refine ⟨?_,c.live,frame⟩
    change u.pc + 4 = _
    rw [pu.pc,BitVec.add_assoc]
    rfl
  have view : View a.b (bytes u.mem) (original a) := by
    rw [mem]; exact c.view.stack e.geometry cell.read _
  have words : Records os.profile a.b (bytes u.mem) (xs ++ [v]) := by
    rw [mem]; exact h.words.push e.geometry v room rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes u.mem) := by
    rw [mem]; exact spill_keep e c.spill (d := 8*xs.length) (by omega) _
  refine ⟨t,?_,⟨⟨⟨⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,words,h.state,h.packet,h.output,h.stop,h.src,?_,h.mask⟩,z.cursor⟩,q.result⟩,pt⟩
  · rw [show opf9000046 s = u from rfl] at run
    simpa only [observe,saveLog,List.cons_append,List.nil_append,h.ptr] using run
  · change reg s 2 + 8 = _
    rw [h.ptr]
    exact inc

end Quic.FrameNewCid.ARM64
