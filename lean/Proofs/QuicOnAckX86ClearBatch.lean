import Proofs.QuicOnAckX86RecordFlag
import Proofs.QuicOnAckX86Flight

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def clearBatchLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+767,8,[(.read,v+16,8),(.write,v+16,8)]⟩]

theorem clearBatchScope (e : Loaded l a) (data : RowData a.b u v row) :
    Scoped os.profile a.b (clearBatchLog a.b v) := by
  have hit := data.hit e.geometry (d := 16) (by decide)
  exact Scoped.cons (e.geometry.observed (d := 767) (by rw [size os];decide) (by decide)
    (pairAccess (x := (.read,v+16,8)) (y := (.write,v+16,8)) (.inl hit) (.inl hit))) .empty

theorem clearBatch (e : Loaded l a) (h : Indexed a q k m u z n s 767)
    (pointer : s.regs.rax = v) (source : s.regs.rcx = row.info)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (clearBatchLog a.b v) s t ∧
      Indexed a q k m (Quic.StreamFree.Registered.written u (v+16) (row.info &&& 0xfffffffff7ffffff)) z n t 775 ∧
      t.regs.rax = v ∧ t.regs.rcx = row.info := by
  have g := e.geometry
  have act := h.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  let u0 := s
  have p0 : u0.rip = a.b.entry+767 := act.pc
  have val : s.mem.readSize .q (s.regs.rax+16) = row.info := by
    erw [pointer,read_word _ _ (subvalid g.state hit)]
    exact (h.sweep.bank.stateWord g hit).trans data.info
  have r0 := at_inst767 (s := u0) e act.frame act.live p0
  let u1 := inst767 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,8,[(.read,u0.regs.rax+16,8),(.write,u0.regs.rax+16,8)]⟩] u0 u1 at r0
  rw [p0,pointer] at r0
  have p1 : u1.rip = a.b.entry+775 := by
    change u0.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := u1) (x := v+16) (w := row.info &&& 0xfffffffff7ffffff) (.inl hit) (by
    change s.mem.writeSize .q (s.regs.rax+16) ((s.mem.readSize .q (s.regs.rax+16)) &&& 0xfffffffff7ffffff) = _
    rw [val,pointer])
  have bank := (h.bank e).update g hit mem
  exact ⟨u1,r0,⟨⟨⟨frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,bank.drop⟩,bank.value _ _ List.mem_cons_self⟩,pointer,source⟩

end Quic.OnAck.X86_64
