import Proofs.QuicPeerStreamARM64Resumed

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {i : Nat}

def statusLog (p : Buffers) : List Event :=
  [⟨p.entry + 184, 4, []⟩]

theorem created (e : Loaded load a) (c : Resumed a i s)
    (status : reg s 0 = 0) :
    ∃ t, Runs a (statusLog (buffers a)) s t ∧ Control a (bytes s.mem) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 188 ∧ reg t 20 = BitVec.ofNat 64 (initiator a.input) ∧
      reg t 21 = BitVec.ofNat 64 (ordinal a.input) ∧ reg t 22 = BitVec.ofNat 64 i ∧
      reg t 0 = 0 := by
  have run := site46 e (c.atPC (off := 184) c.pc)
  let u := {s with pc := (buffers a).entry + BitVec.ofNat 64 188}
  have eq : opb5000140 s = u := by
    unfold opb5000140 u
    rw [status,c.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  rw [eq] at run
  exact ⟨u,run,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,c.bit,c.limit,c.current,status⟩

theorem full (e : Loaded load a) (c : Resumed a i s)
    (status : reg s 0 = 1) :
    ∃ t, Runs a (statusLog (buffers a)) s t ∧ Control a (bytes s.mem) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 224 ∧ reg t 20 = BitVec.ofNat 64 (initiator a.input) ∧
      reg t 21 = BitVec.ofNat 64 (ordinal a.input) ∧ reg t 22 = BitVec.ofNat 64 i ∧
      reg t 0 = 1 := by
  have run := site46 e (c.atPC (off := 184) c.pc)
  let u := {s with pc := (buffers a).entry + BitVec.ofNat 64 224}
  have eq : opb5000140 s = u := by
    unfold opb5000140 u
    rw [status,c.pc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  rw [eq] at run
  exact ⟨u,run,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,c.bit,c.limit,c.current,status⟩

def exhaustedLog (p : Buffers) : List Event :=
  [⟨p.entry + 224, 4, []⟩,
   ⟨p.entry + 228, 4, []⟩]

theorem exhausted (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 224) :
    ∃ t, Runs a (exhaustedLog (buffers a)) s t ∧ Publish a m t 1 0 := by
  have p56 := c.atPC (off := 224) pc
  let u57 := opd2800020 s
  have r56 := site56 e p56
  have p57 : At a u57 228 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  have r57 := site57 e p57
  have run := r56.append r57
  let v := opd280000a u57
  refine ⟨v,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp⟩,c.output,?_,rfl,rfl⟩
  · exact run
  · change u57.pc + 4 = _
    rw [p57.pc,BitVec.add_assoc]; rfl

end Quic.PeerStream.ARM64
