import Proofs.QuicConnTellARM64FindSlot

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}

def nextSlotLog (p : Profile) (b : Buffers) (i : Nat) : List Event :=
  [⟨b.entry+328,4,[(.read,scratchAt p b 24,8)]⟩,
   ⟨b.entry+332,4,[]⟩,
   ⟨b.entry+336,4,[(.read,streamPtr b i+24,8)]⟩]

theorem nextSlotScope (e : Loaded l a) {i : Nat} {m : Bytes} {xs : List Stream}
    (data : SlotData a.b m i xs) : Scoped os.profile a.b (nextSlotLog os.profile a.b i) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,scratchAt os.profile a.b 24,8)) (.inr (.inr (.inr (.inr (g.frameRead (outputFit _) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,streamPtr a.b i+24,8)) (.inl data.read))) ?_
  exact .empty

variable {i : Nat} {xs : List Stream} {m : Bytes} {slots : List (Nat × Address)}

theorem nextSlot (e : Loaded l a) (act : Active a s 328)
    (bank : Installed os.profile a.b m (bytes s.mem) ((sharedOffset os.profile+24,streamWord a.b i)::slots))
    (data : SlotData a.b (bytes s.mem) i xs) :
    ∃ t, Path engine os.profile a.b (nextSlotLog os.profile a.b i) s t ∧
      Active a t 340 ∧ reg t 20 = (successor xs) ∧ bytes t.mem = bytes s.mem := by
  have g := e.geometry
  let u0 := s
  have idx := bank.value _ _ List.mem_cons_self
  have addr : s.sp+120 = cell os.profile a.b (sharedOffset os.profile+24) := by
    rw [act.sp];cases os <;> rfl
  have p0 : u0.pc = a.b.entry+328 := act.pc
  have al : s.spAligned = true := by
    apply Quic.StreamAdvance.ARM64.spAligned_of_mod
    rw [act.sp];exact g.fp_aligned
  have can := act.frame.read e _ _ (.inr (.inr (.inr (.inr (g.frameRead (outputFit _) (by decide))))))
  rw [← addr] at can
  have r0 := at_inst328 (s := u0) e act.frame act.live p0 al can
  let u1 := inst328 u0
  change Path engine os.profile a.b [⟨a.b.entry+328,4,[(.read,s.sp+120,8)]⟩] u0 u1 at r0
  rw [addr] at r0
  have p1 : u1.pc = a.b.entry+332 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst332 (s := u1) e act.frame act.live p1
  let u2 := inst332 u1
  change Path engine os.profile a.b [⟨a.b.entry+332,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+336 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have loc : reg u2 0 = streamPtr a.b i := by
    change reg s 27 + s.mem.read64 (s.sp+120) = _
    rw [act.arena,addr,read_word _ _ (g.frameFit (outputFit _)),idx]
    rfl
  have rd := act.frame.read e _ _ (.inl data.read)
  rw [← loc] at rd
  have r2 := at_inst336 (s := u2) e act.frame act.live p2 rd
  let u3 := inst336 u2
  change Path engine os.profile a.b [⟨a.b.entry+336,4,[(.read,reg u2 0+24,8)]⟩] u2 u3 at r2
  rw [loc] at r2
  have p3 : u3.pc = a.b.entry+340 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  refine ⟨u3,r0.append (r1.append r2),⟨act.frame,p3,act.sp,act.arena,act.actions,act.reserve,
    act.connection,act.live,act.vectors,act.platform⟩,?_,rfl⟩
  change s.mem.read64 (reg u2 0+24) = _
  rw [loc,read_word _ _ (subvalid g.state data.read),data.link]

end Quic.ConnTell.ARM64
