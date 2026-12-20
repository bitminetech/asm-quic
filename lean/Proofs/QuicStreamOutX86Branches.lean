import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86Advance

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

variable {v : Address} {i : Nat}
theorem selectorLoad (e : Loaded l a) (sp : s.regs.rsp = a.b.fp os.profile)
    (stored : wordAt (bytes s.mem) (cell os.profile a.b 80) = tag) (code : tag.setWidth 32 = sel.word.setWidth 32) :
    s.mem.readSize .d (s.regs.rsp+80) = sel.word := by
  have loc : s.regs.rsp+80 = cell os.profile a.b 80 := by rw [sp];rfl
  rw [loc]
  let z := cell os.profile a.b 80
  have fit : z.toNat+8 ≤ 2^64 := subvalid e.geometry.scratch
    (e.geometry.frameWord (off := 80) (by cases os <;> decide) (by decide))
  have read : s.mem.readSize .q z = tag :=
    (Quic.TPWrite.X86_64.read_word _ _ fit).trans stored
  have short := dwordLow s.mem z
  rw [read,code] at short
  have trunc (w : Val) : (w.setWidth 32).setWidth 64 = Value.trunc .d w := by
    apply BitVec.eq_of_toNat_eq
    simp only [Value.trunc,Size.mask,BitVec.toNat_setWidth,BitVec.toNat_and]
    rw [Nat.mod_eq_of_lt (show w.toNat % 2^32 < 2^64 by omega)]
    exact (Nat.and_two_pow_sub_one_eq_mod w.toNat 32).symm
  change s.mem.readSize .d z = _
  rw [← Quic.HeapFree.X86_64.read_dword _ _ (by omega),← trunc,← short]
  cases sel <;> decide

def chooseLostLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1286,5,[(.read,cell p b 80,4)]⟩,
   ⟨b.entry+1291,6,[]⟩]

theorem chooseLostScope (e : Loaded l a) : Scoped os.profile a.b (chooseLostLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1286)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 80,4)) (show reads os.profile a.b (cell os.profile a.b 80) 4 from .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 80) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1291)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem chooseLost (e : Loaded l a) (h : Active a s 1286 i)
    (stored : wordAt (bytes s.mem) (cell os.profile a.b 80) = tag) (code : tag.setWidth 32 = sel.word.setWidth 32) (count : s.regs.rax = v) :
    ∃ t, Path engine os.profile a.b (chooseLostLog os.profile a.b) s t ∧
      Active a t (if sel = .lost then 942 else 1297) i ∧
      bytes t.mem = bytes s.mem ∧ tag.setWidth 32 = sel.word.setWidth 32 ∧ t.regs.rax = v := by
  have p0 : s.rip = a.b.entry+1286 := h.pc
  have loc : s.regs.rsp+80 = cell os.profile a.b 80 := by rw [h.sp];rfl
  let u := inst1286 s
  have r0 := at_inst1286 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+80,4)]⟩] s u at r0
  rw [p0,loc] at r0
  have p1 : u.rip = a.b.entry+1291 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1291 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,6,[]⟩] u (inst1291 u) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (chooseLostLog os.profile a.b) s (inst1291 u) :=
    r0.append r1
  have branch : Cc.e.eval u.flags = decide (sel = .lost) := by
    change Cc.e.eval (Flags.sub .d (s.mem.readSize .d (s.regs.rsp+80)) 0 s.flags) = _
    rw [selectorLoad e h.sp stored code]
    cases sel <;> rfl
  rw [inst1291,branch] at path
  by_cases yes : sel = .lost
  · have target : u.rip+6+(-355) = a.b.entry+942 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+942) = true :=
      (e.executable _ (e.geometry.site (d := 942) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,yes,if_true,target,Cpu.setRipChecked,canon] at path
    rw [if_pos yes]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,rfl,code,count⟩
  · have target : u.rip+6 = a.b.entry+1297 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg yes,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,rfl,code,count⟩

def chooseFinishLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1297,5,[(.read,cell p b 80,4)]⟩,
   ⟨b.entry+1302,6,[]⟩]

theorem chooseFinishScope (e : Loaded l a) : Scoped os.profile a.b (chooseFinishLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1297)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 80,4)) (show reads os.profile a.b (cell os.profile a.b 80) 4 from .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 80) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 1302)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem chooseFinish (e : Loaded l a) (h : Active a s 1297 i)
    (stored : wordAt (bytes s.mem) (cell os.profile a.b 80) = tag) (code : tag.setWidth 32 = sel.word.setWidth 32) (count : s.regs.rax = v) :
    ∃ t, Path engine os.profile a.b (chooseFinishLog os.profile a.b) s t ∧
      Active a t (if sel = .finish then 1049 else 1308) i ∧
      bytes t.mem = bytes s.mem ∧ tag.setWidth 32 = sel.word.setWidth 32 ∧ t.regs.rax = v := by
  have p0 : s.rip = a.b.entry+1297 := h.pc
  have loc : s.regs.rsp+80 = cell os.profile a.b 80 := by rw [h.sp];rfl
  let u := inst1297 s
  have r0 := at_inst1297 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+80,4)]⟩] s u at r0
  rw [p0,loc] at r0
  have p1 : u.rip = a.b.entry+1302 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1302 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,6,[]⟩] u (inst1302 u) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (chooseFinishLog os.profile a.b) s (inst1302 u) :=
    r0.append r1
  have branch : Cc.e.eval u.flags = decide (sel = .finish) := by
    change Cc.e.eval (Flags.sub .d (s.mem.readSize .d (s.regs.rsp+80)) 1 s.flags) = _
    rw [selectorLoad e h.sp stored code]
    cases sel <;> rfl
  rw [inst1302,branch] at path
  by_cases yes : sel = .finish
  · have target : u.rip+6+(-259) = a.b.entry+1049 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1049) = true :=
      (e.executable _ (e.geometry.site (d := 1049) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,yes,if_true,target,Cpu.setRipChecked,canon] at path
    rw [if_pos yes]
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,rfl,code,count⟩
  · have target : u.rip+6 = a.b.entry+1308 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg yes,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,rfl,code,count⟩

end Quic.StreamOut.X86_64
