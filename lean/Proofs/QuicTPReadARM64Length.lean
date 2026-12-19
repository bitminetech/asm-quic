import Proofs.QuicTPReadARM64LengthSites

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

def lengthLog (b : Buffers) : List Event :=
  [⟨b.entry+328,4,[]⟩,
   ⟨b.entry+332,4,[]⟩,
   ⟨b.entry+336,4,[]⟩,
   ⟨b.entry+340,4,[]⟩,
   ⟨b.entry+344,4,[]⟩]

theorem lengthScope (e : Loaded l a) : Scoped os.profile a.b (lengthLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 340)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 344)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem cmpHI (x y : Address) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  have c := cmpLS x y
  change (!ConditionHolds .HI _) = _ at c
  cases h : ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 <;> rw [h] at c <;>
    simp at c ⊢ <;> omega

variable {q : Pending} {first len id : Address}

theorem lengthCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 328 cur wire q) (nz : first ≠ 0)
    (src : reg s 0 = first) (sizeWord : reg s 1 = len)
    (tag : reg s 24 = id) :
    ∃ t, Route engine os.profile a.b c ((lengthLog a.b).map Observation.step) s t ∧
      LoopAt a t (if (a.b.stop-first).toNat < len.toNat then 1204 else 348) cur wire q ∧
      reg t 0 = first ∧ reg t 25 = len ∧ reg t 24 = id := by
  have p0 := h.pc
  have r0 := lengthOpStep0 (s := s) e h.frame h.live p0 (by rw [src];exact nz)
  let u1 := lengthOp0 s
  have p1 : u1.pc = a.b.entry + 332 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := lengthOpStep1 (s := u1) e h.frame h.live p1
  let u2 := lengthOp1 u1
  have p2 : u2.pc = a.b.entry + 336 := by
    change u1.pc + 4 = _
    rw [p1,BitVec.add_assoc];rfl
  have r2 := lengthOpStep2 (s := u2) e h.frame h.live p2
  let u3 := lengthOp2 u2
  have p3 : u3.pc = a.b.entry + 340 := by
    change u2.pc + 4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := lengthOpStep3 (s := u3) e h.frame h.live p3
  let u4 := lengthOp3 u3
  have p4 : u4.pc = a.b.entry + 344 := by
    change u3.pc + 4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := lengthOpStep4 (s := u4) e h.frame h.live p4
  have path : Path engine os.profile a.b (lengthLog a.b) s (lengthOp4 u4) := by
    have steps := r0.append (r1.append (r2.append (r3.append (r4))))
    exact steps
  have cond : ConditionHolds .HI u4.pstate = decide ((a.b.stop-first).toNat < len.toNat) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 1) (~~~(reg s 22 - reg s 0)) true).2 = _
    rw [cmpHI,h.stop,src,sizeWord]
  have run := Route.block (c := c) path (lengthScope e)
  unfold lengthOp4 at run
  rw [cond] at run
  by_cases bad : (a.b.stop-first).toNat < len.toNat
  · simp only [decide_eq_true_eq,if_pos bad] at run ⊢
    have target : u4.pc + 860 = a.b.entry + 1204 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,src,sizeWord,tag⟩
  · simp only [decide_eq_true_eq,if_neg bad] at run ⊢
    have target : u4.pc + 4 = a.b.entry + 348 := by
      rw [p4];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,src,sizeWord,tag⟩

end Quic.TPRead.ARM64
