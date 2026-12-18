import Proofs.QuicPeerStreamARM64Created
import Proofs.QuicPeerStreamAfterCreate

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

variable {es : List Event}

theorem child_frame (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.ARM64.machine os).model a.calls.create (child e k res) es t) :
    AfterCall os.profile a.b (bytes s.mem) (bytes t.mem) := by
  intro v h
  apply w.preserve v
  change StreamNew.Registered.untouched _ (Quic.StreamNew.ARM64.buffers (child e k res)) v
  rw [child_buffers]
  exact h

theorem child_spill (e : Loaded load a) (k : Creating a m i s)
    (h : AfterCall os.profile a.b (bytes s.mem) (bytes t.mem)) :
    Spill (saveBase (buffers a)) (saved a) (bytes t.mem) := by
  intro j hj
  have cell := save_cell e j hj
  change j < 12 at hj
  have pos := (e.geometry.slot (n := 8) (save_position a j)
    (by rw [show Registered.frame os.profile = 128 by cases os <;> rfl]; omega)
    (by decide) (by omega)).2.1
  exact (h.word e.geometry cell (by unfold buffers at *;omega)).trans (k.spill j hj)

structure Resumed (a : Invocation os) (i : Nat) (s : State) extends Control a (bytes s.mem) s where
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 184
  bit : reg s 20 = BitVec.ofNat 64 (initiator a.input)
  limit : reg s 21 = BitVec.ofNat 64 (ordinal a.input)
  current : reg s 22 = BitVec.ofNat 64 i

theorem child_control (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.ARM64.machine os).model a.calls.create (child e k res) es t) : Resumed a i t := by
  have h := child_frame e k res w
  have spill := child_spill e k (t := t) h
  have d := Quic.StreamNew.ARM64.precise_return (create_loaded grant e k res) w
  have abi := d.abi
  have pc := d.pc
  rw [child_buffers] at pc
  have out : t.pc = (buffers a).entry + BitVec.ofNat 64 184 := by
    change t.pc = a.b.createRet os.profile at pc
    rw [create_offset a] at pc
    exact pc
  have owner := (h.owner e.geometry).trans k.owner
  have frame : Framed a t := by
    apply k.frame.extend
    have f := d.frame
    unfold Quic.StreamNew.ARM64.Framed at f
    rw [child_buffers] at f
    refine ⟨?_,f.perm,f.readable⟩
    intro v away
    apply f.outside v
    intro bad
    exact away (bad.elim (fun ram => .inr (.inl ram)) (fun hit => .inr (.inr (submem e.geometry.createWrite hit))))
  have sp : t.sp = frameBase (buffers a) := by rw [child_stack a]; exact abi.2.1.trans k.sp
  have keep := abi.2.2.2.2.2.2.1
  exact ⟨⟨frame,fun _ _ => rfl,spill,abi.2.2.1,abi.2.2.2.1.trans k.vector,
    abi.2.2.2.2.1.trans k.thread,abi.2.2.2.2.2.1.trans k.fpsr,
    ⟨(keep 18 (by decide)).trans k.reserved.1,rfl⟩,
    sp,(keep 24 (by decide)).trans k.state,(keep 23 (by decide)).trans k.output,
    (keep 19 (by decide)).trans k.conn,owner⟩,out,
    (keep 20 (by decide)).trans k.bit,(keep 21 (by decide)).trans k.limit,
    (keep 22 (by decide)).trans k.current⟩

theorem child_outcome (grant : CreateLease a) (e : Loaded load a) (k : Creating a m i s) (res : Supply a m i)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.ARM64.machine os).model a.calls.create (child e k res) es t) :
    reg t 0 = StreamNew.status a.input.layout res.model ∧
    Agree a.b.extent (view (bytes t.mem) a.b.state)
      (StreamNew.result a.input.layout res.model (encode a.input.layout (initiator a.input) i)) := by
  have d := Quic.StreamNew.ARM64.precise_return (create_loaded grant e k res) w
  have v := d.view
  have ret := d.status
  unfold Quic.StreamNew.ARM64.original Quic.StreamNew.ARM64.request at v
  unfold Quic.StreamNew.ARM64.original at ret
  rw [child_buffers,child_layout] at v ret
  have eq : Agree a.b.extent (view (bytes t.mem) a.b.state)
      (StreamNew.result a.input.layout (view (bytes s.mem) a.b.state)
        (view (bytes s.mem) (a.b.localBase os.profile))) := v
  have code : reg t 0 = StreamNew.status a.input.layout (view (bytes s.mem) a.b.state) := ret
  have same := (k.view.agree e.geometry).trans res.same
  have bounds := res.directory.bounds
  refine ⟨?_,eq.trans (same.result bounds ?_)⟩
  · unfold StreamNew.status at code ⊢
    rw [same.choice bounds] at code
    exact code
  · exact (k.prepared.decode e.geometry res.ok).trans
      (decoded bounds (initiatorBound a.input) res.ok).symm

end Quic.PeerStream.ARM64
