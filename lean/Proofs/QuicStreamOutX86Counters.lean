import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86Reload

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {n : Nat}

def chargeStreamLog (b : Buffers) : List Event :=
  [⟨b.entry+1308,4,[(.read,b.stream+104,8),(.write,b.stream+104,8)]⟩]

theorem chargeStreamScope (e : Loaded l a) : Scoped os.profile a.b (chargeStreamLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.stream+104) 8 := .inl (g.streamRead (i := 104) (by decide))
  have wr := sentWrite os.profile a.b
  refine Scoped.cons (g.observed (d := 1308)
    (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr
  exact .empty

theorem chargeStream (e : Loaded l a) (src : Billing a s 1308 q job n)
    (fit : q.sent+n < 2^64) :
    ∃ t, Path engine os.profile a.b (chargeStreamLog a.b) s t ∧
      Billing a t 1312 (addStream q n) job n := by
  have g := e.geometry
  have wr := sentWrite os.profile a.b
  have h := src.active
  obtain ⟨m,bank,data⟩ := src.snapshot
  have live := (src.view.words e).sent
  have sum := wordAdd live (wordNat (by omega : n < 2^64)) fit
  let t := inst1308 s
  have p0 : s.rip = a.b.entry+1308 := h.pc
  have path := at_inst1308 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at path
  change Path engine os.profile a.b [⟨s.rip,4,[(.read,s.regs.rbp+104,8),(.write,s.regs.rbp+104,8)]⟩] s t at path
  rw [p0,h.stream] at path
  have pc : t.rip = a.b.entry+1312 := by
    change s.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.writeSize .q (a.b.stream+104)
      (s.mem.readSize .q (a.b.stream+104) + BitVec.ofNat 64 n) := by
    change s.mem.writeSize .q (s.regs.rbp+104) (s.mem.readSize .q (s.regs.rbp+104) + s.regs.rax) = _
    rw [h.stream,src.actual]
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    ⟨_,bank.writeState g (g.streamRead (i := 104) (by decide)) mem,data.addStream g sum⟩,
    src.actual⟩

def chargeConnectionLog (b : Buffers) : List Event :=
  [⟨b.entry+1312,7,[(.read,b.connection+2120,8),(.write,b.connection+2120,8)]⟩]

theorem chargeConnectionScope (e : Loaded l a) : Scoped os.profile a.b (chargeConnectionLog a.b) := by
  have g := e.geometry
  have rd : reads os.profile a.b (a.b.connection+2120) 8 := .inl (g.connectionRead (i := 2120) (by decide))
  have wr := chargeWrite os.profile a.b
  refine Scoped.cons (g.observed (d := 1312)
    (by rw [size os];decide) (by decide) ?_) ?_
  · intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact rd
    · exact wr
  exact .empty

theorem chargeConnection (e : Loaded l a) (src : Billing a s 1312 q job n)
    (fit : q.connSent+n < 2^64) :
    ∃ t, Path engine os.profile a.b (chargeConnectionLog a.b) s t ∧
      Billing a t 1319 (addConnection q n) job n := by
  have g := e.geometry
  have wr := chargeWrite os.profile a.b
  have h := src.active
  obtain ⟨m,bank,data⟩ := src.snapshot
  have live := (src.view.words e).charged
  have sum := wordAdd live (wordNat (by omega : n < 2^64)) fit
  let t := inst1312 s
  have p0 : s.rip = a.b.entry+1312 := h.pc
  have path := at_inst1312 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at path
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbx+2120,8),(.write,s.regs.rbx+2120,8)]⟩] s t at path
  rw [p0,h.connection] at path
  have pc : t.rip = a.b.entry+1319 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have store : t.mem = s.mem.writeSize .q (a.b.connection+2120)
      (s.mem.readSize .q (a.b.connection+2120) + BitVec.ofNat 64 n) := by
    change s.mem.writeSize .q (s.regs.rbx+2120) (s.mem.readSize .q (s.regs.rbx+2120) + s.regs.rax) = _
    rw [h.connection,src.actual]
  obtain ⟨frame,mem⟩ := store_at e h.frame wr store
  exact ⟨t,path,⟨frame,pc,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,
    ⟨_,bank.writeState g (g.connectionRead (i := 2120) (by decide)) mem,data.addConnection g sum⟩,
    src.actual⟩

end Quic.StreamOut.X86_64
