import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86StatusSites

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

def statusLog (b : Buffers) : List Event :=
  [⟨b.entry+333,3,[]⟩,
   ⟨b.entry+336,6,[]⟩]

theorem statusScope (e : Loaded l a) : Scoped os.profile a.b (statusLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 333)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


variable {fit : representable a.b.q} {es : ReaderLog}

structure CheckedReader {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Cpu) (code : Address) : Prop where
  exitAt : ExitAt a t (if code = 0 then 342 else 501)
  memory : ∃ prior, Setup os.profile a.b fit (bytes a.initial.mem) prior (saved a.initial) (stagedReader a.b.q fit) ∧
    LengthPair os.profile a.b fit prior ∧
    ReaderEffect a.b fit (bytes a.initial.mem) prior (bytes t.mem) code
  arena : t.regs.r15 = a.b.arena
  stream : t.regs.rbp = a.b.stream
  request : t.regs.r13 = a.b.request
  packet : t.regs.rbx = a.b.packet
  output : t.regs.r12 = a.b.output
  report : t.regs.r14 = a.b.report
  direction : t.flags.df = false

theorem checkReader (e : Loaded l a) (res : ReturnedReader a fit s es) :
    ∃ t, Path engine os.profile a.b (statusLog a.b) s t ∧ CheckedReader a fit t (s.regs.rax) := by
  have h := res.exitAt
  let u := inst333 s
  have r0 := at_inst333 e h.frame h.live h.pc
  have pc : u.rip = a.b.entry+336 := by
    change s.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst336 (s := u) e h.frame h.live pc
  have path : Path engine os.profile a.b (statusLog a.b) s (inst336 u) := by
    have start : s.rip = a.b.entry+333 := h.pc
    simpa [statusLog,observe,start,pc] using r0.append r1
  have mask (v : Address) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have flag : Cc.ne.eval u.flags = true ↔ s.regs.rax ≠ 0 := by
    change Cc.ne.eval (Flags.logic .q s.regs.rax s.undefBit.1 s.flags) = true ↔ _
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  rw [inst336] at path
  by_cases zero : s.regs.rax = 0
  · have next : u.rip+6 = a.b.entry+342 := by rw [pc,BitVec.add_assoc];rfl
    rw [if_neg (fun hit => (flag.mp hit) zero),next] at path
    refine ⟨_,path,?_,res.memory,res.arena,res.stream,res.request,res.packet,res.output,res.report,res.direction⟩
    rw [if_pos zero]
    exact ⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩
  · have next : u.rip+6+159 = a.b.entry+501 := by rw [pc];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+501) = true :=
      (e.executable _ (e.geometry.site (d := 501) (by rw [size os];decide))).2
    rw [if_pos (flag.mpr zero),next,Cpu.setRipChecked,if_pos canon] at path
    refine ⟨_,path,?_,res.memory,res.arena,res.stream,res.request,res.packet,res.output,res.report,res.direction⟩
    rw [if_neg zero]
    exact ⟨h.frame,h.live,rfl,h.sp,h.ambient,h.bank⟩

end Quic.StreamFrame.X86_64
