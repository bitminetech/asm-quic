import Proofs.QuicFrameNewCidX86Field

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def saveLog (os : OS) (p : Buffers) (n : Nat) : List Event :=
  [⟨p.entry + 125, 3, [(.write, p.staged os.profile + BitVec.ofNat 64 (8*n), 8)]⟩,
   ⟨p.entry + 128, 4, []⟩]

theorem saveField (e : Loaded load a) {xs : List Address} {k v : Address} {i : Nat}
    (q : Produced a xs k i v s) (pc : At a s 125) (room : xs.length < 6) :
    ∃ t, Runs a (saveLog os (buffers a) xs.length) s t ∧
      Produced a (xs ++ [v]) k i v t ∧ At a t 132 := by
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
  have pos : s.regs.rdx + 0 = dest := by rw [h.ptr]; exact BitVec.add_zero _
  let u := op4c890a s
  have r40 := site36 e pc
  obtain ⟨frame,mem⟩ := store_at e c.frame (t := u) (w := v) (v := dest)
    (.inr cell.write) (by rw [← pos,← q.result];rfl)
  have pu : At a u 128 := by
    refine ⟨?_,c.live,frame⟩
    change s.rip + 3 = _
    rw [pc.pc,BitVec.add_assoc]
    rfl
  let t := op4883c208 u
  have run := r40.append (site37 e pu)
  have pt : At a t 132 := by
    refine ⟨?_,c.live,frame⟩
    change u.rip + 4 = _
    rw [pu.pc,BitVec.add_assoc]
    rfl
  have view : View a.b (bytes u.mem) (original a) := by
    rw [mem]; exact c.view.stack e.geometry cell.read _
  have words : Records os.profile a.b (bytes u.mem) (xs ++ [v]) := by
    rw [mem]; exact h.words.push e.geometry v room rfl
  have spill : Spill (saveBase a.b) (saved a) (bytes u.mem) := by
    rw [mem]; exact spill_keep e c.spill (d := 8*xs.length) (by omega) _
  refine ⟨t,?_,⟨⟨⟨⟨frame,view,spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,words,h.state,h.packet,h.output,h.stop,h.src,?_,h.mask⟩,z.cursor⟩,q.result⟩,pt⟩
  · rw [show op4c890a s = u from rfl] at run
    simpa [observe,saveLog,List.cons_append,List.nil_append,h.ptr,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc.pc,pu.pc] using run
  · change s.regs.rdx + 8 = _
    rw [h.ptr]
    exact inc

end Quic.FrameNewCid.X86_64
