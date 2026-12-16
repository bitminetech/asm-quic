import Proofs.QuicHandshakeCompleteX86Complete
import Proofs.QuicDiscardSpaceX86Visible

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

set_option maxHeartbeats 420000
variable {b : Invocation os} {l' : Load os.profile} {z : Deployment l a} {z' : Deployment l' b}

theorem Submitted.childView (e : Loaded l a) (h : Submitted a s) (d : Children l) :
    ChildView (buffers a) (bytes a.initial.mem) (actual a d s) (bytes s.mem) := by
  rw [h.toDiscardArgs.layout e d]
  exact ⟨h.view,h.exactRequest e⟩

theorem Seen.equal {i j} (le : Ready l a z) (re : Ready l' b z')
    (same : Agrees a.input b.input) (srv : Server a)
    (left : Seen a z.calls i) (right : Seen b z'.calls j) : i = j := by
  obtain ⟨s,h,x,y,hx,ready,shown⟩ := left
  obtain ⟨t,g,u,v,hu,other,visible⟩ := right
  have buf : buffers a = buffers b := same.buffers
  have layout : actual a z.calls s = actual b z'.calls t := by
    rw [h.toDiscardArgs.layout le.loaded,g.toDiscardArgs.layout re.loaded]
    unfold discardBuffers
    rw [destination (bound_calls le.loaded _),continuation_eq (bound_calls le.loaded _),
      destination (bound_calls re.loaded _),continuation_eq (bound_calls re.loaded _),buf]
  have eq := child_agrees same srv x u layout hx hu
    (h.childView le.loaded z.calls) (g.childView re.loaded z'.calls)
  exact DiscardSpace.Machine.X86_64.Shown.unique ready other eq shown visible

theorem lead_unique (same : Agrees a.input b.input) : leadTrace a = leadTrace b := by
  have buf : buffers a = buffers b := same.buffers
  have key : index a = index b := same.conn
  have cw : conn a = conn b := by
    apply BitVec.eq_of_toNat_eq
    exact (conn_nat _ _).trans (key.trans (conn_nat _ _).symm)
  have ptr : connection a = connection b := by
    change (buffers a).state + conn a = (buffers b).state + conn b
    rw [buf,cw]
  have tls : tlsPtr a = tlsPtr b := by
    unfold tlsPtr
    rw [buf]
    apply congrArg
    apply BitVec.eq_of_toNat_eq
    rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
    exact same.tls
  have role : Server a ↔ Server b := same.role
  by_cases srv : Server a
  · simp only [leadTrace,pointTrace,testTrace,activateTrace,selectTrace,
      if_pos srv,if_pos (role.mp srv),buf,ptr,tls]
  · simp only [leadTrace,pointTrace,testTrace,activateTrace,selectTrace,
      if_neg srv,if_neg (mt role.mpr srv),buf,ptr,tls]

theorem Shown.unique {i j : History} (le : Ready l a z) (re : Ready l' b z')
    (same : Agrees a.input b.input) (left : Shown a z i) (right : Shown b z' j) : i = j := by
  have lead := lead_unique same
  have buf : buffers a = buffers b := same.buffers
  have role : Server a ↔ Server b := same.role
  cases left with
  | client cl =>
    cases right with
    | client => rw [lead,buf]
    | server srv _ => exact False.elim (cl (role.mpr srv))
  | server srv lseen =>
    cases right with
    | client cl => exact False.elim (cl (role.mp srv))
    | server _ rseen =>
      have child := Seen.equal le re same srv lseen rseen

      rw [lead,buf,child]

end Quic.HandshakeComplete.Machine.X86_64
