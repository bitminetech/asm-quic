import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64Count

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

def testSpareLog (b : Buffers) : List Event :=
  [⟨b.entry+220,4,[]⟩]

theorem testSpareScope (e : Loaded l a) : Scoped os.profile a.b (testSpareLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 220)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def clipLog (b : Buffers) : List Event :=
  [⟨b.entry+224,4,[]⟩,
   ⟨b.entry+228,4,[]⟩]

theorem clipScope (e : Loaded l a) : Scoped os.profile a.b (clipLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 224)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 228)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {fit : representable a.b.q}

theorem testSpare (e : Loaded l a) (prior : Offer a fit s 220 a.b.q.count a.b.q.fin)
    (rem : reg s 11 = (spareWord a.b.q fit)) :
    ∃ t, Path engine os.profile a.b (testSpareLog a.b) s t ∧
      Offer a fit t (if spare a.b.q fit = 0 then 480 else 224) a.b.q.count a.b.q.fin ∧
      reg t 11 = (spareWord a.b.q fit) ∧ bytes t.mem = bytes s.mem := by
  have h := prior.active
  have zero : spareWord a.b.q fit = 0 ↔ spare a.b.q fit = 0 := by
    rw [← BitVec.toNat_inj,spareNat];rfl
  have path := at_inst220 e h.frame h.live h.pc
  rw [inst220,rem] at path
  simp only [zero] at path
  by_cases none : spare a.b.q fit = 0
  · have pc : s.pc+260 = a.b.entry+480 := by
      rw [h.pc];simp only [BitVec.add_assoc];rfl
    simp only [none,if_true,pc] at path ⊢
    exact ⟨_,path,⟨⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.vectors,h.platform⟩,prior.header,prior.room,prior.start,prior.count,prior.flag⟩,rem,rfl⟩
  · have pc : s.pc+4 = a.b.entry+224 := by
      rw [h.pc];simp only [BitVec.add_assoc];rfl
    simp only [none,if_false,pc] at path ⊢
    exact ⟨_,path,⟨⟨h.frame,rfl,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
      h.live,h.vectors,h.platform⟩,prior.header,prior.room,prior.start,prior.count,prior.flag⟩,rem,rfl⟩

theorem clip (e : Loaded l a) (prior : Offer a fit s 224 a.b.q.count a.b.q.fin)
    (rem : reg s 11 = (spareWord a.b.q fit)) :
    ∃ t, Path engine os.profile a.b (clipLog a.b) s t ∧
      Offer a fit t 232 (spare a.b.q fit) false ∧ bytes t.mem = bytes s.mem := by
  have h := prior.active
  let u := inst224 s
  let t := inst228 u
  have r0 := at_inst224 e h.frame h.live h.pc
  have p1 : u.pc = a.b.entry+228 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst228 (s := u) e h.frame h.live p1
  have p2 : t.pc = a.b.entry+232 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (clipLog a.b) s t := by
    exact r0.append r1
  exact ⟨t,path,⟨⟨h.frame,p2,h.bank,h.sp,h.arena,h.stream,h.request,h.packet,h.output,h.report,
    h.live,h.vectors,h.platform⟩,prior.header,prior.room,prior.start,rem,rfl⟩,rfl⟩

end Quic.StreamFrame.ARM64
