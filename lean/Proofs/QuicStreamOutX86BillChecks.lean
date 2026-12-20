import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86Counters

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

def shortWriteLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1319,5,[(.read,localPtr p b 16,8)]⟩,⟨b.entry+1324,2,[]⟩]

theorem shortWriteScope (e : Loaded l a) : Scoped os.profile a.b (shortWriteLog os.profile a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 1319) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,localPtr os.profile a.b 16,8))
      (e.geometry.reportRead (d := 16) (by decide)))) ?_
  exact Scoped.cons (e.geometry.observed (d := 1324)
    (by rw [size os];decide) (by decide) noAccess) .empty

theorem shortWrite (e : Loaded l a) (src : Billing a s 1319 q job n)
    (actual : n < 2^64) (request : job.count < 2^64) :
    ∃ t, Path engine os.profile a.b (shortWriteLog os.profile a.b) s t ∧
      Billing a t (if n < job.count then 1339 else 1326) q job n := by
  have h := src.active
  have p0 : s.rip = a.b.entry+1319 := h.pc
  have loc : s.regs.rsp+16 = localPtr os.profile a.b 16 := by rw [h.sp];cases os <;> rfl
  have read : s.mem.readSize .q (s.regs.rsp+16) = BitVec.ofNat 64 job.count := by
    rw [loc,Quic.TPWrite.X86_64.read_word _ _ (e.geometry.reportValid (d := 16) (by decide))]
    obtain ⟨m,bank,_⟩ := src.snapshot
    exact bank.value _ _ List.mem_cons_self
  let u := inst1319 s
  have r0 := at_inst1319 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,5,[(.read,s.regs.rsp+16,8)]⟩] s u at r0
  rw [p0,loc] at r0
  have p1 : u.rip = a.b.entry+1324 := by
    change s.rip+5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1324 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,2,[]⟩] u (inst1324 u) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (shortWriteLog os.profile a.b) s (inst1324 u) := r0.append r1
  have branch : Cc.b.eval u.flags = decide (n < job.count) := by
    change Cc.b.eval (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+16)) s.flags) = _
    rw [below,src.actual,read,wordNat actual,wordNat request]
  rw [inst1324,branch] at path
  by_cases yes : n < job.count
  · have target : u.rip+2+13 = a.b.entry+1339 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1339) = true :=
      (e.executable _ (e.geometry.site (d := 1339) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos yes,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.snapshot,src.actual⟩
  · have target : u.rip+2 = a.b.entry+1326 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg yes,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.snapshot,src.actual⟩

def withoutFinLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1326,6,[(.read,localPtr p b 8,8)]⟩,⟨b.entry+1332,2,[]⟩]

theorem withoutFinScope (e : Loaded l a) : Scoped os.profile a.b (withoutFinLog os.profile a.b) := by
  refine Scoped.cons (e.geometry.observed (d := 1326) (by rw [size os];decide) (by decide)
    (singleAccess (x := (.read,localPtr os.profile a.b 8,8))
      (e.geometry.reportRead (d := 8) (by decide)))) ?_
  exact Scoped.cons (e.geometry.observed (d := 1332)
    (by rw [size os];decide) (by decide) noAccess) .empty

theorem withoutFin (e : Loaded l a) (src : Billing a s 1326 q job n) :
    ∃ t, Path engine os.profile a.b (withoutFinLog os.profile a.b) s t ∧
      Billing a t (if job.fin = false then 1339 else 1334) q job n := by
  have h := src.active
  have p0 : s.rip = a.b.entry+1326 := h.pc
  have loc : s.regs.rsp+8 = localPtr os.profile a.b 8 := by rw [h.sp];cases os <;> rfl
  have read : s.mem.readSize .q (s.regs.rsp+8) = finWord job.fin := by
    rw [loc,Quic.TPWrite.X86_64.read_word _ _ (e.geometry.reportValid (d := 8) (by decide))]
    obtain ⟨m,bank,_⟩ := src.snapshot
    exact bank.drop.value _ _ List.mem_cons_self
  let u := inst1326 s
  have r0 := at_inst1326 e h.frame h.live p0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,6,[(.read,s.regs.rsp+8,8)]⟩] s u at r0
  rw [p0,loc] at r0
  have p1 : u.rip = a.b.entry+1332 := by
    change s.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1332 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,2,[]⟩] u (inst1332 u) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (withoutFinLog os.profile a.b) s (inst1332 u) := r0.append r1
  have branch : Cc.e.eval u.flags = decide (job.fin = false) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+8)) 0 s.flags) = _
    rw [cmpEq,read]
    cases job.fin <;> decide
  rw [inst1332,branch] at path
  by_cases yes : job.fin = false
  · have target : u.rip+2+5 = a.b.entry+1339 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1339) = true :=
      (e.executable _ (e.geometry.site (d := 1339) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos yes,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.snapshot,src.actual⟩
  · have target : u.rip+2 = a.b.entry+1334 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg yes,target] at path ⊢
    exact ⟨_,path,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,src.snapshot,src.actual⟩

end Quic.StreamOut.X86_64
