import Proofs.QuicFrameCloseX86Exit
import Proofs.QuicFrameCloseMark
namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


def markLog (p : Buffers) : List Event :=
  [⟨p.entry + 49, 8, [(.write,p.state + 88,8)]⟩]

theorem mark (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 49) :
    ∃ t, Runs a (markLog (buffers a)) s t ∧ Control a (marked a.b (original a)) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 57 ∧
      ∀ v, inside (a.b.stack os.profile) v 8 → wordAt (bytes t.mem) v = wordAt (bytes s.mem) v := by
  have hit := reasonCell e.geometry
  have p16 := c.atPC (off := 49) pc
  have r16 := site16 e p16
  let t := op48c7435802000000 s
  have eq : t.mem = s.mem.writeSize .q (a.b.state+88) 2 := by
    rw [← c.state]
    rfl
  obtain ⟨f,store⟩ := store_at e c.frame (.inl hit) eq
  have pc' : t.rip = (buffers a).entry + BitVec.ofNat 64 57 := by
    change s.rip + 8 = _
    rw [pc]
    simp only [BitVec.add_assoc]
    rfl
  have run : Runs a (markLog (buffers a)) s t := by
    have path := r16
    simp only [observe,pc,Ea.addr,Ea.offset,Regs.get,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false,c.state] at path
    exact path
  have memory : (bytes t.mem) = marked a.b (bytes s.mem) := store
  refine ⟨t,run,⟨f,?_,?_,c.live,c.ambient,c.reserved,c.sp,c.state,c.now,c.request⟩,pc',?_⟩
  · rw [memory]; exact markView c.view
  · rw [memory]
    exact c.spill.keep (fun i hi => markStack e.geometry (save_cell e i hi).read)
  · rw [memory]
    exact fun _ h => markStack e.geometry h

end Quic.FrameClose.X86_64
