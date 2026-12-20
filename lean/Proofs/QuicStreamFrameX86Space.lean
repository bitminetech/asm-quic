import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86Measure

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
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

def roomLog (b : Buffers) : List Event :=
  [⟨b.entry+187,4,[(.read,b.request+48,8)]⟩,
   ⟨b.entry+191,3,[]⟩,
   ⟨b.entry+194,6,[]⟩]

theorem roomScope (e : Loaded l a) : Scoped os.profile a.b (roomLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 187)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+48,8)) (show reads os.profile a.b (a.b.request+48) 8 from
        .inr (.inr (.inl (inside_offset g.args (d := 48) (by change 48+8 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 191)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 194)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure Space {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Cpu) : Prop where
  active : Active a t (if a.b.q.room < overhead a.b.q fit then 494 else 200)
  header : t.regs.rax = (headerWord a.b.q fit)
  available : overhead a.b.q fit ≤ a.b.q.room →
    t.regs.rcx = (spareWord a.b.q fit)

theorem checkRoom (e : Loaded l a) {fit : representable a.b.q} (h : Active a s 187)
    (headSize : s.regs.rax = (headerWord a.b.q fit)) :
    ∃ t, Path engine os.profile a.b (roomLog a.b) s t ∧
      Space a fit t ∧ bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have vals := h.bank.requestWords g e.fields (fun _ valid => Quic.TPWrite.X86_64.read_word _ _ valid)
  have hit : inside a.b.args (a.b.request+48) 8 := g.requestRead (d := 48) (by decide)
  have room : s.mem.readSize .q (s.regs.r13+48) = roomWord a.b.q := by
    rw [h.request,Quic.TPWrite.X86_64.read_word _ _ (subvalid g.args hit)]
    exact vals.room
  let u := inst187 s
  let v := inst191 u
  have r0 := at_inst187 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+191 := by
    change s.rip+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst191 (s := u) e h.frame h.live p1
  have p2 : v.rip = a.b.entry+194 := by
    change u.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := at_inst194 (s := v) e h.frame h.live p2
  have path : Path engine os.profile a.b (roomLog a.b) s (inst194 v) := by
    have p0 : s.rip = a.b.entry+187 := h.pc
    simpa [roomLog,observe,Ea.addr,Ea.offset,Regs.get,p0,p1,p2,h.request] using
      r0.append (r1.append r2)
  have available (ok : overhead a.b.q fit ≤ a.b.q.room) : v.regs.rcx = spareWord a.b.q fit := by
    change s.mem.readSize .q (s.regs.r13+48) - s.regs.rax = _
    rw [room,headSize,subtraction ok]
  have flag : Cc.b.eval v.flags = decide (a.b.q.room < overhead a.b.q fit) := by
    have lhs : u.regs.rcx = roomWord a.b.q := room
    have rhs : u.regs.rax = headerWord a.b.q fit := headSize
    change Cc.b.eval (Flags.sub .q u.regs.rcx u.regs.rax u.flags) = _
    rw [below,lhs,rhs,roomNat,headerNat]
  rw [inst194,flag] at path
  by_cases short : a.b.q.room < overhead a.b.q fit
  · have pc : v.rip+6+294 = a.b.entry+494 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+494) = true :=
      (e.executable _ (g.site (d := 494) (by rw [size os];decide))).2
    simp only [short,decide_true,if_true,pc,Cpu.setRipChecked,canon] at path
    refine ⟨_,path,⟨?_,headSize,available⟩,rfl⟩
    rw [if_pos short]
    exact ⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.direction,h.ambient⟩
  · have pc : v.rip+6 = a.b.entry+200 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    simp only [short,decide_false,Bool.false_eq_true,if_false,pc] at path
    refine ⟨_,path,⟨?_,headSize,available⟩,rfl⟩
    rw [if_neg short]
    exact ⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.direction,h.ambient⟩

end Quic.StreamFrame.X86_64
