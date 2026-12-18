import Proofs.QuicFrameCloseX86Return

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


variable {m : Bytes}

def afterDrainLog (p : Buffers) : List Event :=
  [⟨p.entry + 84, 2, []⟩]

theorem afterDrain (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 84)
    (ok : s.regs.rax = 0) :
    ∃ t, Runs a (afterDrainLog (buffers a) ++ exitLog (buffers a)) s t ∧
      Done 0 a m t ∧ (bytes t.mem) = (bytes s.mem) := by
  have p := c.atPC (off := 84) pc
  let u := opeb05 s
  have pc' : u.rip = (buffers a).entry + BitVec.ofNat 64 91 := by
    unfold u opeb05
    simp only [pc,BitVec.add_assoc]
    rfl
  have held : Control a m u := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.now,c.request⟩
  have ret : u.regs.rax = 0 := ok
  have first : Runs a (afterDrainLog (buffers a)) s u := by
    have step := site24 e p (by rw [show s.rip+2+5 = a.b.entry+91 from pc'];exact exit_pc e)
    simp only [observe,pc] at step
    exact step
  obtain ⟨t,run,done,same⟩ := restore_exit e held pc' ret
  exact ⟨t,first.append run,done,same⟩

def tooLongLog (p : Buffers) : List Event :=
  [⟨p.entry + 86, 5, []⟩]

theorem tooLong (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 86) :
    ∃ t, Runs a (tooLongLog (buffers a) ++ exitLog (buffers a)) s t ∧
      Done 2 a m t ∧ (bytes t.mem) = (bytes s.mem) := by
  have p := c.atPC (off := 86) pc
  let u := opb802000000 s
  have pc' : u.rip = (buffers a).entry + BitVec.ofNat 64 91 := by
    unfold u opb802000000
    simp only [pc,BitVec.add_assoc]
    rfl
  have held : Control a m u := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.reserved,c.sp,c.state,c.now,c.request⟩
  have ret : u.regs.rax = 2 := rfl
  have first : Runs a (tooLongLog (buffers a)) s u := by
    have step := site25 e p
    simp only [observe,pc] at step
    exact step
  obtain ⟨t,run,done,same⟩ := restore_exit e held pc' ret
  exact ⟨t,first.append run,done,same⟩


end Quic.FrameClose.X86_64
