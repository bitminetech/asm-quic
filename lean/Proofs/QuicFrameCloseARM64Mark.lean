import Proofs.QuicFrameCloseARM64Exit
import Proofs.QuicFrameCloseMark
namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


def markLog (p : Buffers) : List Event :=
  [⟨p.entry + 68, 4, []⟩,
   ⟨p.entry + 72, 4, [(.write,p.state + 88,8)]⟩]

theorem mark (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 68) :
    ∃ t, Runs a (markLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 76 ∧
      ∀ v, inside (a.b.stack os.profile) v 8 → wordAt (bytes t.mem) v = wordAt (bytes s.mem) v := by
  have hit := reasonCell e.geometry
  have write := Framed.write e c.frame _ 8 (.inl hit)
  rw [← c.state] at write
  have p17 := c.atPC (off := 68) pc
  let u18 := opd2800049 s
  have r17 := site17 e p17
  have p18 : At a u18 72 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p17.pc,BitVec.add_assoc]
    rfl
  have r18 := site18 e p18 write
  let t := opf9002e69 u18
  have eq : t.mem = s.mem.write64 (a.b.state+88) 2 := by
    rw [← c.state]
    rfl
  obtain ⟨f,store⟩ := store_at e c.frame (.inl hit) eq
  have pc' : t.pc = (buffers a).entry + BitVec.ofNat 64 76 := by
    change s.pc + 4 + 4 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have run : Runs a (markLog (buffers a)) s t := by
    have path := (r17.append r18)
    have dest : reg u18 19 = a.b.state := c.state
    simp only [observe,List.cons_append,List.nil_append,dest] at path
    exact path
  have memory : (bytes t.mem) = marked a.b (bytes s.mem) := store
  refine ⟨t,run,⟨f,?_,?_,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.now,c.request⟩,pc',?_⟩
  · rw [memory]; exact markView c.view
  · rw [memory]
    exact c.spill.keep (fun i hi => markStack e.geometry (save_cell e i hi).read)
  · rw [memory]
    exact fun _ h => markStack e.geometry h

end Quic.FrameClose.ARM64
