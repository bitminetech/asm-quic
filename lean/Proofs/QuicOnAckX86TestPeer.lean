import Proofs.QuicOnAckX86PeerPointer
import Proofs.QuicOnAckX86Compare

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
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
variable {m : Bytes}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {slots : List (Nat × Address)} {t : Cpu}

variable {q : Request} {u : Bytes} {k : SpaceID} {z : Evidence}

def testPeerLog (b : Buffers) : List Event :=
  [⟨b.entry+894,5,[(.read,SpaceID.evidence.ptr b+16,8)]⟩,
   ⟨b.entry+899,2,[]⟩]

theorem testPeerScope (e : Loaded l a) : Scoped os.profile a.b (testPeerLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 894)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,SpaceID.evidence.ptr a.b+16,8)) (.inl (g.priorHit .evidence)))) ?_
  refine Scoped.cons (g.observed (d := 899)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem testPeer (e : Loaded l a) (h : Late a q u s 894)
    (ptr : s.regs.rax = (SpaceID.evidence.ptr a.b)) :
    ∃ t, Path engine os.profile a.b (testPeerLog a.b) s t ∧
      Late a q u t (if prior a.b u .evidence = -1 then 912 else 901) := by
  have g := e.geometry
  have act := h.active
  have hit := g.priorHit .evidence
  have fit := subvalid g.state hit
  let u0 := s
  have p0 : u0.rip = a.b.entry+894 := act.pc
  have val : s.mem.readSize .q (s.regs.rax+16) = prior a.b u .evidence := by
    rw [ptr]
    exact (read_word _ _ fit).trans (h.bank.prior g .evidence)
  have r0 := at_inst894 (s := u0) e act.frame act.live p0
  let u1 := inst894 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,5,[(.read,s.regs.rax+16,8)]⟩] u0 u1 at r0
  rw [p0,ptr] at r0
  have p1 : u1.rip = a.b.entry+899 := by
    change u0.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : Cc.e.eval u1.flags = decide (prior a.b u .evidence = -1) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rax+16)) (-1) s.flags) = _
    rw [sameValue,val]
  have r1 := at_inst899 (s := u1) e act.frame act.live p1
  simp only [inst899,check,decide_eq_true_eq] at r1
  by_cases take : prior a.b u .evidence = -1
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+912) = true :=
      (e.executable _ (e.geometry.site (d := 912) (by rw [size os];decide))).2
    have tgt : u1.rip+2+(11) = a.b.entry+912 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+912}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+2 = a.b.entry+901 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+901}
    change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append (r1),⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩

end Quic.OnAck.X86_64
