import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86Move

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

def moveTailLog (b : Buffers) : List Event :=
  [⟨b.entry+965,7,[(.read,b.stream+144,8)]⟩,
   ⟨b.entry+972,2,[]⟩]

theorem moveTailScope (e : Loaded l a) : Scoped os.profile a.b (moveTailLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 965)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream+144,8)) (show reads os.profile a.b (a.b.stream+144) 8 from
        .inl (g.streamRead (i := 144) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 972)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem moveTail (e : Loaded l a) (src : DataAt a s 965 (moveHead q n))
    (value : s.regs.rax.toNat = ((q.losses.slot 0).first+n)) :
    ∃ t, Path engine os.profile a.b (moveTailLog a.b) s t ∧
      DataAt a t (if n < (lossJob q).count then 907 else 974) (moveHead q n) := by
  have h := src.1
  have p0 : s.rip = a.b.entry+965 := h.pc
  have last : (s.mem.readSize .q (s.regs.rbp+144)).toNat = (q.losses.slot 0).stop := by
    rw [h.stream]
    exact (LossImage.head (q := moveHead q n) (src.words e).losses).2
  let u := inst965 s
  have r0 := at_inst965 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,7,[(.read,s.regs.rbp+144,8)]⟩] s u at r0
  rw [p0,h.stream] at r0
  have p1 : u.rip = a.b.entry+972 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst972 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,2,[]⟩] u (inst972 u) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (moveTailLog a.b) s (inst972 u) := r0.append r1
  have test : Cc.b.eval u.flags = decide (n < (lossJob q).count) := by
    change Cc.b.eval (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp+144)) s.flags) = _
    rw [below,value,last]
    exact decide_eq_decide.mpr (moveShort q n)
  rw [inst972,test] at path
  by_cases short : n < (lossJob q).count
  · have target : u.rip+2+(-67) = a.b.entry+907 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+907) = true :=
      (e.executable _ (e.geometry.site (d := 907) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos short,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,src.step ⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩ rfl⟩
  · have target : u.rip+2 = a.b.entry+974 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg short,target] at path ⊢
    exact ⟨_,path,src.step ⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩ rfl⟩

end Quic.StreamOut.X86_64
