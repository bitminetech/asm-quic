import Proofs.QuicPeerStreamX86Capacity
import Proofs.QuicPeerStreamCount

namespace Quic.PeerStream.X86_64

open X86
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i : Nat}

def bumpLog (p : Buffers) {orig : Bytes} (r : Resources p orig) : List Event :=
  [⟨p.entry + 175, 3, []⟩,
   ⟨p.entry + 178, 7, [(.write,connPtr r + 2160,8)]⟩]

theorem bump (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 175)
    (bit : s.regs.rbp = BitVec.ofNat 64 (initiator a.input)) (limit : s.regs.r12 = BitVec.ofNat 64 (ordinal a.input))
    (cur : s.regs.r14 = BitVec.ofNat 64 i) (zero : s.regs.rax = 0) :
    ∃ t, Runs a (bumpLog (buffers a) a.input) s t ∧ Control a (bytes t.mem) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 185 ∧
      t.regs.rbp = BitVec.ofNat 64 (initiator a.input) ∧ t.regs.r12 = BitVec.ofNat 64 (ordinal a.input) ∧
      t.regs.r14 = BitVec.ofNat 64 (i+1) ∧ t.regs.rax = 0 ∧
      bytes t.mem = Quic.StreamFree.Registered.written (bytes s.mem)
        (connPtr a.input + 2160) (BitVec.ofNat 64 (i+1)) := by
  obtain ⟨ok,align⟩ := countCell e.geometry a.input
  have p48 := c.atPC (off := 175) pc
  let u49 := op49ffc6 s
  have r48 := site48 e p48
  have p49 : At a u49 178 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  have ptr : u49.regs.rbx = connPtr a.input := c.conn
  have next : u49.regs.r14 = BitVec.ofNat 64 (i+1) := by
    change s.regs.r14+1 = _
    rw [cur,BitVec.ofNat_add]; rfl
  have r49 := site49 e p49
  let v := op4c89b370080000 u49
  have st : v.mem = u49.mem.writeSize .q (connPtr a.input + 2160) (BitVec.ofNat 64 (i+1)) := by
    unfold v op4c89b370080000
    rw [ptr,next]
  obtain ⟨frame,store⟩ := store_at e (s := s) c.frame (.inl ok) st
  have spill : Spill (saveBase (buffers a)) (saved a) (bytes v.mem) := by
    rw [store]
    exact c.spill.keep fun j hj => state_preserves e.geometry ok (save_cell e j hj).read _ _
  have owner : wordAt (bytes v.mem) (a.b.localBase os.profile) = BitVec.ofNat 64 a.input.layout.base.conn := by
    rw [store,state_preserves e.geometry ok (Geometry.inStack e.geometry.locals.1)]
    exact c.owner
  refine ⟨v,?_,⟨frame,fun _ _ => rfl,spill,c.live,c.ambient,c.sp,c.state,c.output,c.conn,owner⟩,
    ?_,bit,limit,next,zero,store⟩
  · have run := r48.append r49
    simp only [observe,List.cons_append,List.nil_append,ptr,p48.pc,p49.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,show ∀ v : Address, v + 0 = v from fun _ => BitVec.add_zero _] at run
    exact run
  · change u49.rip + 7 = _
    rw [p49.pc,BitVec.add_assoc]; rfl

end Quic.PeerStream.X86_64
