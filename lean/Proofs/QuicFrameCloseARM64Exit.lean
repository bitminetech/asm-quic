import Proofs.QuicFrameCloseARM64Return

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


variable {m : Bytes}

def afterDrainLog (p : Buffers) : List Event :=
  [⟨p.entry + 108, 4, []⟩]

theorem afterDrain (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 108)
    (ok : reg s 0 = 0) :
    ∃ t, Runs a (afterDrainLog (buffers a) ++ exitLog (buffers a)) s t ∧
      Done 0 a m t ∧ (bytes t.mem) = (bytes s.mem) := by
  have p := c.atPC (off := 108) pc
  let u := op14000002 s
  have pc' : u.pc = (buffers a).entry + BitVec.ofNat 64 116 := by
    unfold u op14000002
    simp only [pc,BitVec.add_assoc]
    rfl
  have held : Control a m u := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.now,c.request⟩
  have ret : reg u 0 = 0 := ok
  have first : Runs a (afterDrainLog (buffers a)) s u := by
    have step := site27 e p
    exact step
  obtain ⟨t,run,done,same⟩ := restore_exit e held pc' ret
  exact ⟨t,first.append run,done,same⟩

def tooLongLog (p : Buffers) : List Event :=
  [⟨p.entry + 112, 4, []⟩]

theorem tooLong (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 112) :
    ∃ t, Runs a (tooLongLog (buffers a) ++ exitLog (buffers a)) s t ∧
      Done 2 a m t ∧ (bytes t.mem) = (bytes s.mem) := by
  have p := c.atPC (off := 112) pc
  let u := opd2800040 s
  have pc' : u.pc = (buffers a).entry + BitVec.ofNat 64 116 := by
    unfold u opd2800040
    simp only [pc,BitVec.add_assoc]
    rfl
  have held : Control a m u := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.now,c.request⟩
  have ret : reg u 0 = 2 := rfl
  have first : Runs a (tooLongLog (buffers a)) s u := by
    have step := site28 e p
    exact step
  obtain ⟨t,run,done,same⟩ := restore_exit e held pc' ret
  exact ⟨t,first.append run,done,same⟩


end Quic.FrameClose.ARM64
