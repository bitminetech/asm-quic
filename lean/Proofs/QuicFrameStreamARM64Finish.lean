import Proofs.QuicFrameStreamARM64Return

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

def failLog (p : Buffers) : List Event :=
  [⟨p.entry + 236, 4, []⟩]


def abortLog (p : Buffers) := failLog p ++ exitLog p

def finishLog (p : Buffers) := publishLog p ++ exitLog p

theorem abortRun (e : Loaded load a) (bad : Short a s) :
    ∃ t, Runs a (abortLog a.b) s t ∧ Done 2 a (original a) t := by
  obtain ⟨_,c,p⟩ := bad
  let u := opd2800040 s
  have ep : Epilogue a (original a) u := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩
  have pc : u.pc = (buffers a).entry + 240 := by
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]; rfl
  have result : reg u 0 = 2 := rfl
  obtain ⟨t,path,d,_⟩ := restore_exit e ep pc result
  have head : Runs a (failLog a.b) s u := by
    have r := site59 e p

    exact r
  exact ⟨t,head.append path,d⟩

theorem finish (e : Loaded load a) {h : Header} {o : Owned a.input} (d : Resumed a h s)
    (ok : decoded a.input = some h) (answer : Answer o (bytes s.mem)) :
    ∃ t, Runs a (finishLog a.b) s t ∧ Done 0 a (bytes t.mem) t ∧ Published o (bytes t.mem) := by
  obtain ⟨u,run,c,p,result,words⟩ := publishResult e d ok answer
  obtain ⟨t,path,done,eq⟩ := restore_exit e c p.pc result
  rw [← eq] at words
  exact ⟨t,run.append path,by rw [eq]; exact done,words⟩

end Quic.FrameStream.ARM64
