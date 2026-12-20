import Proofs.QuicOnClientHelloX86GateSites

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
variable {q : Offers} {mark cur : Address} {xs : Wire}

def gateLog (b : Buffers) : List Event :=
  [⟨b.entry+823,3,[]⟩,
   ⟨b.entry+826,6,[]⟩]

theorem gateScope (e : Loaded l a) : Scoped os.profile a.b (gateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 823)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 826)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem gate (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 823 cur xs q mark) :
    ∃ t, Route engine os.profile a.b c ((gateLog a.b).map Observation.step) s t ∧
      LoopAt a t (if xs = [] then 2311 else 832) cur xs q mark := by
  have f := h.scan.exit
  have g := h.scan
  have p0 : s.rip = a.b.entry + 823 := f.pc
  have r0 := at_inst823 e f.frame f.live p0
  let u := inst823 s
  have p1 : u.rip = a.b.entry + 826 := by
    change s.rip + 3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst826 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (gateLog a.b) s (inst826 u) := by
    simpa [observe,gateLog,p0,p1] using r0.append r1
  have flag : Cc.ae.eval u.flags = decide (xs = []) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r12 s.regs.r13 s.flags) = _
    rw [unsignedCarry,h.cursor,g.limit]
    exact decide_eq_decide.mpr h.input.done
  have run := Route.block (c := c) path (gateScope e)
  rw [inst826,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u.rip + 6 + 1479 = a.b.entry + 2311 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+2311) = true := (e.executable _ (e.geometry.site (d := 2311) (by rw [size os];decide))).2
    rw [target,Cpu.setRipChecked,if_pos canon] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.cursor⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u.rip + 6 = a.b.entry + 832 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.direction,g.params⟩,h.input,h.cursor⟩

end Quic.OnClientHello.X86_64
