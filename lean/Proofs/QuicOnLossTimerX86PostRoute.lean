import Proofs.QuicOnLossTimerX86Flag
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def appProbeLog (p : Buffers) : List Event :=
  [⟨p.entry + 424, 4, []⟩,
   ⟨p.entry + 428, 2, []⟩]

theorem appProbeScope (e : Loaded load a) :
    Scoped os.profile a.b (appProbeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 424) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 428) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appProbe {m : Bytes} (e : Loaded load a) (h : Pending a q 424 m s) :
    ∃ t, Runs a (appProbeLog a.b) s t ∧
      Pending a q (if q = .application then 480 else 430) m t := by
  have c := h.current
  simp only [← id_application q]
  have p := c.here
  let u108 := op4983fd02 s
  have r107 := site107 e p
  have p108 : At a u108 428 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r107
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.e.eval u108.flags = decide (q.id = 2) := by
    change Cc.e.eval (Flags.sub .q s.regs.r13 2 s.flags) = _
    rw [eqWord,h.index]
  have r := site108 e p108
  let dest := a.b.entry + BitVec.ofNat 64 (if q.id = 2 then 480 else 430)
  let z := {u108 with rip := dest}
  have jump : op7432 u108 = z := by
    unfold op7432 z dest
    rw [cond,p108.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 428#64 + 2 + 50 = a.b.entry + BitVec.ofNat 64 480 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 480 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p108.pc] at r
  exact ⟨z,run.append r,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,h.index,h.saved⟩

def postLog (p : Buffers) (q : Space) :=
  (focusLog p ++ setFlagLog p q) ++ appProbeLog p

theorem post (e : Loaded load a) (c : Ready a s 416)
    (ptr : s.regs.rax = spaceBase a.b.connection q)
    (idx : s.regs.r13 = q.id) :
    ∃ t, Runs a (postLog a.b q) s t ∧ Scoped os.profile a.b (postLog a.b q) ∧
      Pending a q (if q = .application then 480 else 430) (posted a.b (original a) q) t := by
  obtain ⟨u,look,atSpace,slot⟩ := focus (q := q) e c ptr idx
  obtain ⟨v,store,flag⟩ := setFlag e atSpace slot
  obtain ⟨t,run,pending⟩ := appProbe e flag
  exact ⟨t,(look.append store).append run,
    ((focusScope e).append (setFlagScope e q)).append (appProbeScope e),pending⟩

end Quic.OnLossTimer.X86_64
