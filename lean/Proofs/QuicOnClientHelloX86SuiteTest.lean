import Proofs.QuicOnClientHelloX86SuiteLoopSites

namespace Quic.OnClientHello.X86_64
open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

def loopTestLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+378,5,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+383,6,[]⟩]

theorem loopTestScope (e : Loaded l a) : Scoped os.profile a.b (loopTestLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.restoreRead (off := 378) (d := 16) (by rw [size os];decide) (by decide)
    (by cases os <;> decide) (by decide)) ?_
  refine Scoped.cons (g.observed (d := 383)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {cur last mask : Address} {xs ys : Wire}

theorem testSuite (e : Loaded l a) (c : Children Cpu)
    (h : SuiteAt a s cur last xs ys mask 378) :
    ∃ t, Route engine os.profile a.b c ((loopTestLog os.profile a.b).map Observation.step) s t ∧
      SuiteAt a t cur last xs ys mask (if xs = [] then 522 else 389) := by
  have f := h.exit
  have p0 := f.pc
  have addr : s.regs.rsp+16 = cell os.profile a.b 16 := by rw [f.sp];rfl
  have savedEnd : s.mem.readSize .q (s.regs.rsp+16) = last := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 16) (by cases os <;> decide))]
    exact h.savedEnd
  have r0 := at_inst378 (s := s) e f.frame f.live p0
  let u := inst378 s
  have p1 : u.rip = a.b.entry + 383 := by
    change s.rip + 5 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst383 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (loopTestLog os.profile a.b) s (inst383 u) := by
    simpa [observe,loopTestLog,Ea.addr,Ea.offset,Regs.get,p0,p1,← addr] using r0.append r1
  have flag : Cc.ae.eval u.flags = decide (xs = []) := by
    change Cc.ae.eval (Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+16)) s.flags) = _
    rw [unsignedCarry,h.cursor,savedEnd]
    simp only [h.window.done]
  have run := Route.block (c := c) path (loopTestScope e)
  rw [inst383,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u.rip + 6 + 133 = a.b.entry + 522 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+522) = true :=
      (e.executable _ (e.geometry.site (d := 522) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.window,
      h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.cursor,h.bound,h.savedEnd⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u.rip + 6 = a.b.entry + 389 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.window,
      h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.direction,h.cursor,h.bound,h.savedEnd⟩

end Quic.OnClientHello.X86_64
