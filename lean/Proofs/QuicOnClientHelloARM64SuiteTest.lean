import Proofs.QuicOnClientHelloARM64SuiteLoopSites

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}
open Arm64

open Quic.TPRead (Wire)

open Quic.OnEE (word_read)

def loopTestLog (b : Buffers) : List Event :=
  [⟨b.entry+312,4,[]⟩,
   ⟨b.entry+316,4,[]⟩]

theorem loopTestScope (e : Loaded l a) : Scoped os.profile a.b (loopTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

variable {cur last mask : Address} {xs ys : Wire}

theorem testSuite (e : Loaded l a) (c : Children Arm64.State)
    (h : SuiteAt a s cur last xs ys mask 312) :
    ∃ t, Route engine os.profile a.b c ((loopTestLog a.b).map Observation.step) s t ∧
      SuiteAt a t cur last xs ys mask (if xs = [] then 420 else 320) := by
  have f := h.exit
  have p0 := f.pc
  have r0 := at_inst312 (s := s) e f.frame f.live p0
  let u := inst312 s
  have p1 : u.pc = a.b.entry + 316 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst316 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (loopTestLog a.b) s (inst316 u) := by
    exact r0.append r1
  have flag : ConditionHolds .CS u.pstate = decide (xs = []) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 0) (~~~reg s 25) true).2 = _
    rw [unsignedCarry,h.cursor,h.savedEnd]
    simp only [h.window.done]
  have run := Route.block (c := c) path (loopTestScope e)
  rw [inst316,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u.pc + 104 = a.b.entry + 420 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.window,
      h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.cursor,h.bound,h.savedEnd⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u.pc + 4 = a.b.entry + 320 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,h.outside,h.window,
      h.conn,h.limit,h.work,h.tls,h.base,h.key,h.group,h.flags,h.cursor,h.bound,h.savedEnd⟩

end Quic.OnClientHello.ARM64
