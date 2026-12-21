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

def setBatchLog (b : Buffers) (v : Address) : List Event :=
  [⟨b.entry+505,8,[(.read,v+16,8),(.write,v+16,8)]⟩]

theorem setBatchScope (e : Loaded l a) (data : RowData a.b u v row) :
    Scoped os.profile a.b (setBatchLog a.b v) := by
  have hit := data.hit e.geometry (d := 16) (by decide)
  exact Scoped.cons (e.geometry.observed (d := 505) (by rw [size os];decide) (by decide)
    (pairAccess (x := (.read,v+16,8)) (y := (.write,v+16,8)) (.inl hit) (.inl hit))) .empty

theorem setBatch (e : Loaded l a) (h : Candidate a q k m u z v n row s 505)
    (data : RowData a.b u v row) :
    ∃ t, Path engine os.profile a.b (setBatchLog a.b v) s t ∧
      Indexed a q k m (Quic.StreamFree.Registered.written u (v+16) (row.info ||| 134217728)) z n t 513 ∧
      t.regs.rax = v := by
  have g := e.geometry
  have act := h.cursor.sweep.active
  have hit := data.hit g (d := 16) (by decide)
  let u0 := s
  have p0 : u0.rip = a.b.entry+505 := act.pc
  have val : s.mem.readSize .q (s.regs.rax+16) = row.info := by
    erw [h.ptr,read_word _ _ (subvalid g.state hit)]
    exact (h.cursor.sweep.bank.stateWord g hit).trans data.info
  have r0 := at_inst505 (s := u0) e act.frame act.live p0
  let u1 := inst505 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,8,[(.read,u0.regs.rax+16,8),(.write,u0.regs.rax+16,8)]⟩] u0 u1 at r0
  rw [p0,h.ptr] at r0
  have p1 : u1.rip = a.b.entry+513 := by
    change u0.rip+8 = _
    rw [p0,BitVec.add_assoc];rfl
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := u1) (x := v+16) (w := row.info ||| 134217728) (.inl hit) (by
    change s.mem.writeSize .q (s.regs.rax+16) ((s.mem.readSize .q (s.regs.rax+16)) ||| 134217728) = _
    rw [val,h.ptr])
  have bank := (h.cursor.bank e).update g hit mem
  exact ⟨u1,r0,⟨⟨⟨frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,bank.drop⟩,bank.value _ _ List.mem_cons_self⟩,h.ptr⟩

end Quic.OnAck.X86_64
