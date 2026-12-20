import Proofs.QuicOnClientHelloARM64GateSites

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

open Quic.TPRead (Wire)
open Arm64
variable {q : Offers} {mark cur : Address} {xs : Wire}

def gateLog (b : Buffers) : List Event :=
  [⟨b.entry+660,4,[]⟩,
   ⟨b.entry+664,4,[]⟩]

theorem gateScope (e : Loaded l a) : Scoped os.profile a.b (gateLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 660)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 664)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem gate (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 660 cur xs q mark) :
    ∃ t, Route engine os.profile a.b c ((gateLog a.b).map Observation.step) s t ∧
      LoopAt a t (if xs = [] then 1868 else 668) cur xs q mark := by
  have f := h.scan.exit
  have g := h.scan
  have p0 : s.pc = a.b.entry + 660 := f.pc
  have r0 := at_inst660 e f.frame f.live p0
  let u := inst660 s
  have p1 : u.pc = a.b.entry + 664 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst664 (s := u) e f.frame f.live p1
  have path : Path engine os.profile a.b (gateLog a.b) s (inst664 u) := by
    exact r0.append r1
  have flag : ConditionHolds .CS u.pstate = decide (xs = []) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 21) (~~~reg s 22) true).2 = _
    rw [unsignedCarry,h.cursor,g.limit]
    exact decide_eq_decide.mpr h.input.done
  have run := Route.block (c := c) path (gateScope e)
  rw [inst664,flag] at run
  by_cases done : xs = []
  · simp only [decide_eq_true_eq,if_pos done] at run ⊢
    have target : u.pc + 1204 = a.b.entry + 1868 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.cursor⟩
  · simp only [decide_eq_true_eq,if_neg done] at run ⊢
    have target : u.pc + 4 = a.b.entry + 668 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨⟨f.frame,f.live,rfl,f.sp,f.ambient,f.bank⟩,g.outside,g.deferred,
      g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,h.input,h.cursor⟩

end Quic.OnClientHello.ARM64
