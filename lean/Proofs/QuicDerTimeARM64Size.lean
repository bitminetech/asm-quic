import Proofs.QuicDerTimeARM64Width

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n i : Nat}

structure Sized (a : Invocation os) (s : State) (n i : Nat) : Prop where
  it : Iteration a s n i 160
  copied : Copied os.profile a.b (piece a.input n i) (piece a.input n i).length (bytes s.mem)
  extent : wordAt (bytes s.mem) (a.b.stage os.profile) = BitVec.ofNat 64 (piece a.input n i).length

def sizeLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 156,4,[(.write,b.stage os.profile,8)]⟩]

theorem writeSize (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (it : Iteration a s n i 156)
    (h : Copied os.profile a.b (piece a.input n i) (piece a.input n i).length (bytes s.mem)) :
    ∃ t, Runs a (sizeLog a.b os) s t ∧ Sized a t n i := by
  have g := e.geometry
  have slot := g.countCell
  let v := BitVec.ofNat 64 (count n i)
  have p := it.atPC
  have dst : s.sp + 96 = a.b.stage os.profile := by rw [it.stack,stageBase]
  have log := site39 e p (aligned_sp e it.stack)
    (p.frame.write e _ _ (.inr (by rw [dst];exact slot.write)))
  let u := opf90033f4 s
  have mem : u.mem = s.mem.write64 (a.b.stage os.profile) v := by
    unfold u opf90033f4
    simp only [dst,it.cursor.width,v]
  obtain ⟨f,eq⟩ := store_at e p.frame (.inr slot.write) mem
  have change : Work os.profile a.b (bytes s.mem) (bytes u.mem) := by
    rw [eq]
    exact Work.count _ _ _
  refine ⟨u,?_,⟨?_,bank_update e it.bank change.localChange,
    it.parsed.work g (by omega) change,⟨?_,p.live,f⟩,it.stack⟩,?_,?_⟩
  · simp only [observe,dst] at log
    exact log
  · have c := it.cursor
    exact ⟨c.pos,c.width,c.ptr,c.stop,c.tag,c.out,c.vector,c.thread,c.fpsr,c.reserved⟩
  · change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  · rw [eq]; exact h.count _
  · rw [eq,wordWritten,sh.length hi]

end Quic.DerTime.ARM64
