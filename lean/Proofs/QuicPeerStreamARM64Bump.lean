import Proofs.QuicPeerStreamARM64Capacity
import Proofs.QuicPeerStreamCount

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

def bumpLog (p : Buffers) {orig : Bytes} (r : Resources p orig) : List Event :=
  [⟨p.entry + 188, 4, []⟩,
   ⟨p.entry + 192, 4, [(.write,connPtr r + 2160,8)]⟩]

theorem bump (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 188)
    (bit : reg s 20 = BitVec.ofNat 64 (initiator a.input)) (limit : reg s 21 = BitVec.ofNat 64 (ordinal a.input))
    (cur : reg s 22 = BitVec.ofNat 64 i) (zero : reg s 0 = 0) :
    ∃ t, Runs a (bumpLog (buffers a) a.input) s t ∧ Control a (bytes t.mem) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 196 ∧
      reg t 20 = BitVec.ofNat 64 (initiator a.input) ∧ reg t 21 = BitVec.ofNat 64 (ordinal a.input) ∧
      reg t 22 = BitVec.ofNat 64 (i+1) ∧ reg t 0 = 0 ∧
      bytes t.mem = Quic.StreamFree.Registered.written (bytes s.mem)
        (connPtr a.input + 2160) (BitVec.ofNat 64 (i+1)) := by
  obtain ⟨ok,align⟩ := countCell e.geometry a.input
  have p47 := c.atPC (off := 188) pc
  let u48 := op910006d6 s
  have r47 := site47 e p47
  have p48 : At a u48 192 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  have ptr : reg u48 19 = connPtr a.input := c.conn
  have next : reg u48 22 = BitVec.ofNat 64 (i+1) := by
    change reg s 22+1 = _
    rw [cur,BitVec.ofNat_add]; rfl
  have r48 := site48 e p48 (by rw [ptr]; exact c.frame.write e _ _ (.inr (.inl ok)))
  let v := opf9043a76 u48
  have st : v.mem = u48.mem.write64 (connPtr a.input + 2160) (BitVec.ofNat 64 (i+1)) := by
    unfold v opf9043a76
    rw [ptr,next]
  obtain ⟨frame,store⟩ := store_at e (s := s) c.frame (.inl ok) st
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes v.mem) := by
    rw [store]
    exact c.spill.keep fun j hj => state_preserves e.geometry ok (save_cell e j hj).read _ _
  have owner : wordAt (bytes v.mem) (a.b.localBase os.profile) = BitVec.ofNat 64 a.input.layout.base.conn := by
    rw [store,state_preserves e.geometry ok (Geometry.inStack e.geometry.locals.1)]
    exact c.owner
  refine ⟨v,?_,⟨frame,fun _ _ => rfl,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,owner⟩,
    ?_,bit,limit,next,zero,store⟩
  · have run := r47.append r48
    simp only [observe,List.cons_append,List.nil_append,ptr] at run
    exact run
  · change u48.pc + 4 = _
    rw [p48.pc,BitVec.add_assoc]; rfl

end Quic.PeerStream.ARM64
