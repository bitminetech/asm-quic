import Proofs.QuicPeerStreamX86Created
import Proofs.QuicPeerStreamAfterCreate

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

variable {es : List Event}

theorem child_frame (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.X86_64.machine os).model a.calls.create (child e k res) es t) :
    AfterCall os.profile a.b (bytes s.mem) (bytes t.mem) := by
  intro v h
  apply w.preserve v
  change StreamNew.Registered.untouched _ (Quic.StreamNew.X86_64.buffers (child e k res)) v
  rw [child_buffers]
  exact h

theorem child_spill (e : Loaded load a) (k : Creating a m i s)
    (h : AfterCall os.profile a.b (bytes s.mem) (bytes t.mem)) :
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
  intro j hj
  have cell := save_cell e j hj
  change j < 6 at hj
  have pos := (e.geometry.slot (n := 8) (save_position a j)
    (by rw [show Registered.frame os.profile = 88 by cases os <;> rfl]; omega)
    (by decide) (by omega)).2.1
  exact (h.word e.geometry cell (by unfold buffers at *;omega)).trans (k.spill j hj)

structure Resumed (a : Invocation os) (i : Nat) (s : Cpu) extends Control a (bytes s.mem) s where
  pc : s.rip = (buffers a).entry + BitVec.ofNat 64 170
  bit : s.regs.rbp = BitVec.ofNat 64 (initiator a.input)
  limit : s.regs.r12 = BitVec.ofNat 64 (ordinal a.input)
  current : s.regs.r14 = BitVec.ofNat 64 i

theorem child_control (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.X86_64.machine os).model a.calls.create (child e k res) es t) : Resumed a i t := by
  have h := child_frame e k res w
  have spill := child_spill e k (t := t) h
  have d := Quic.StreamNew.X86_64.precise_return (create_loaded grant e k res) w
  have abi := d.abi
  have pc := d.pc
  rw [child_buffers] at pc
  have out : t.rip = (buffers a).entry + BitVec.ofNat 64 170 := by
    change t.rip = a.b.createRet os.profile at pc
    rw [create_offset a] at pc
    exact pc
  have owner := (h.owner e.geometry).trans k.owner
  have frame : Framed a t := by
    apply k.frame.extend
    have f := d.frame
    unfold Quic.StreamNew.X86_64.Framed at f
    rw [child_buffers] at f

    intro v away
    apply f v
    intro bad
    exact away (bad.elim (fun ram => .inr (.inl ram)) (fun hit => .inr (.inr (submem e.geometry.createWrite hit))))

  have stack : s.regs.rsp + 8 = frameBase (buffers a) := by
    rw [k.sp,← child_stack a]; bv_omega
  have keep := abi.2.2.2.1
  exact ⟨⟨frame,fun _ _ => rfl,spill,abi.2.2.1,abi.2.2.2.2.trans k.ambient,abi.2.1.trans stack,
    (keep .r15 (by simp [HeapFree.X86_64.preserved])).trans k.state,
    (keep .r13 (by simp [HeapFree.X86_64.preserved])).trans k.output,
    (keep .rbx (by simp [HeapFree.X86_64.preserved])).trans k.conn,owner⟩,out,
    (keep .rbp (by simp [HeapFree.X86_64.preserved])).trans k.bit,
    (keep .r12 (by simp [HeapFree.X86_64.preserved])).trans k.limit,
    (keep .r14 (by simp [HeapFree.X86_64.preserved])).trans k.current⟩

theorem child_outcome (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.X86_64.machine os).model a.calls.create (child e k res) es t) :
    t.regs.rax = StreamNew.status a.input.layout res.model ∧
    Agree a.b.extent (view (bytes t.mem) a.b.state)
      (StreamNew.result a.input.layout res.model (encode a.input.layout (initiator a.input) i)) := by
  have d := Quic.StreamNew.X86_64.precise_return (create_loaded grant e k res) w
  have v := d.view
  have ret := d.status
  unfold Quic.StreamNew.X86_64.original Quic.StreamNew.X86_64.request at v
  unfold Quic.StreamNew.X86_64.original at ret
  rw [child_buffers,child_layout] at v ret
  have eq : Agree a.b.extent (view (bytes t.mem) a.b.state)
      (StreamNew.result a.input.layout (view (bytes s.mem) a.b.state)
        (view (bytes s.mem) (a.b.localBase os.profile))) := v
  have code : t.regs.rax = StreamNew.status a.input.layout (view (bytes s.mem) a.b.state) := ret
  have same := (k.view.agree e.geometry).trans res.same
  have bounds := res.directory.bounds
  refine ⟨?_,eq.trans (same.result bounds ?_)⟩
  · unfold StreamNew.status at code ⊢
    rw [same.choice bounds] at code
    exact code
  · exact (k.prepared.decode e.geometry res.ok).trans
      (decoded bounds (initiatorBound a.input) res.ok).symm

end Quic.PeerStream.X86_64
