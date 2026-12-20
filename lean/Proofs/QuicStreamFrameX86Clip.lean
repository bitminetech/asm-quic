import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86Count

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

def testSpareLog (b : Buffers) : List Event :=
  [⟨b.entry+213,3,[]⟩,
   ⟨b.entry+216,6,[]⟩]

theorem testSpareScope (e : Loaded l a) : Scoped os.profile a.b (testSpareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 213)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 216)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def clipLog (b : Buffers) : List Event :=
  [⟨b.entry+222,3,[]⟩,
   ⟨b.entry+225,2,[]⟩]

theorem clipScope (e : Loaded l a) : Scoped os.profile a.b (clipLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 222)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 225)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {fit : representable a.b.q}

theorem testSpare (e : Loaded l a) (prior : Offer a fit s 213 a.b.q.count a.b.q.fin)
    (rem : s.regs.rcx = (spareWord a.b.q fit)) :
    ∃ t, Path engine os.profile a.b (testSpareLog a.b) s t ∧
      Offer a fit t (if spare a.b.q fit = 0 then 494 else 222) a.b.q.count a.b.q.fin ∧
      t.regs.rcx = (spareWord a.b.q fit) ∧ bytes t.mem = bytes s.mem := by
  have h := prior.active
  have zero : spareWord a.b.q fit = 0 ↔ spare a.b.q fit = 0 := by
    rw [← BitVec.toNat_inj,spareNat];rfl
  let u := inst213 s
  have r0 := at_inst213 e h.frame h.live h.pc
  have p0 : s.rip = a.b.entry+213 := h.pc
  have p1 : u.rip = a.b.entry+216 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst216 (s := u) e h.frame h.live p1
  have path : Path engine os.profile a.b (testSpareLog a.b) s (inst216 u) := by
    simpa [testSpareLog,observe,p0,p1] using r0.append r1
  have flag : Cc.e.eval u.flags = true ↔ spare a.b.q fit = 0 := by
    change Value.isZero .q s.regs.rcx = true ↔ _
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [Value.isZero,Value.trunc,Size.mask,mask,rem]
    exact zero
  rw [inst216] at path
  simp only [flag] at path
  by_cases none : spare a.b.q fit = 0
  · have pc : u.rip+6+272 = a.b.entry+494 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+494) = true :=
      (e.executable _ (e.geometry.site (d := 494) (by rw [size os];decide))).2
    simp only [none,if_true,pc,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,⟨⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.direction,h.ambient⟩,prior.header,prior.count,prior.flag⟩,rem,rfl⟩
  · have pc : u.rip+6 = a.b.entry+222 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    simp only [none,if_false,pc] at path ⊢
    exact ⟨_,path,⟨⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.direction,h.ambient⟩,prior.header,prior.count,prior.flag⟩,rem,rfl⟩

theorem clip (e : Loaded l a) (prior : Offer a fit s 222 a.b.q.count a.b.q.fin)
    (rem : s.regs.rcx = (spareWord a.b.q fit)) :
    ∃ t, Path engine os.profile a.b (clipLog a.b) s t ∧
      Offer a fit t 227 (spare a.b.q fit) false ∧ bytes t.mem = bytes s.mem := by
  have h := prior.active
  let u := inst222 s
  let t := inst225 u
  have r0 := at_inst222 e h.frame h.live h.pc
  have p1 : u.rip = a.b.entry+225 := by
    change s.rip+3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst225 (s := u) e h.frame h.live p1
  have p2 : t.rip = a.b.entry+227 := by
    change u.rip+2 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (clipLog a.b) s t := by
    have p0 : s.rip = a.b.entry+222 := h.pc
    simpa [clipLog,observe,p0,p1] using r0.append r1
  exact ⟨t,path,⟨⟨h.frame,p2,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
    h.live,h.direction,h.ambient⟩,prior.header,rem,rfl⟩,rfl⟩

end Quic.StreamFrame.X86_64
