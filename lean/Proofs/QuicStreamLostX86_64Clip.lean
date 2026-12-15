import Proofs.QuicStreamLostCut
import Proofs.QuicRangesAddX86Coalesce
import Proofs.QuicStreamLostX86_64Retry
namespace Quic.StreamLoss.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

open Quic.RangesAdd.X86_64 (cmp_regs cmov_reg carry_sub)

theorem compareAt (r q : GPR) {j i : Nat} (h : At c c.d.marked j s)
    (hi : i < encodings.length) (pc : off ⟨i,hi⟩ = j)
    (dec : inst ⟨i,hi⟩ = ⟨.bin .cmp .q (.reg r) (.reg q),3⟩) :
    let t := {s with flags := Flags.sub .q (s.regs.get r) (s.regs.get q) s.flags, rip := Offset c.d.b.entry (j+3)}
    Route c s [cpu c.d.key j 3 none none] t ∧ At c c.d.marked (j+3) t := by
  subst j
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · change (s.rip,3,none,none) = (_ : Access);rw [h.2];rfl
  · simp [Safe]
  · rw [cmp_regs _ h.1.live,h.2,show Offset c.d.b.entry (off ⟨i,hi⟩) + 3#64 =
      Offset c.d.b.entry (off ⟨i,hi⟩+3) from offPlus _ _ 3]

theorem selectAt (h : At c c.d.marked 67 s)
    (x : s.regs.r12 = c.d.q.first) (y : s.regs.rcx = c.d.s.acknowledged)
    (flag : s.flags.cf = decide (c.d.q.first.toNat < c.d.s.acknowledged.toNat)) :
    let t := {s with regs := {s.regs with r12 := c.d.start},rip := Offset c.d.b.entry 71}
    Route c s [cpu c.d.key 67 4 none none] t ∧ At c c.d.marked 71 t := by
  refine ⟨tick (i := 20) (op := ⟨.cmov .b .q .r12 (.reg .rcx),4⟩)
    (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · change (s.rip,4,none,none) = (_ : Access);rw [h.2];rfl
  · simp [Safe]
  · rw [cmov_reg _ h.1.live,h.2,c.d.chosen]
    have pc : Offset c.d.b.entry 67 + BitVec.ofNat 64 4 = Offset c.d.b.entry 71 := offPlus _ 67 4
    rw [pc]
    simp only [Cc.eval,flag,decide_eq_true_eq,BitVec.lt_def,Regs.get,Regs.set,y]
    split
    · rfl
    · rw [← x,← y]

structure Clipped (c : Call os) (s : Cpu) : Prop where
  state : s.regs.rbp = c.d.b.state
  first : s.regs.r12 = c.d.start
  stop : s.regs.r13 = c.d.q.stop
  zero : s.regs.rax = 0

theorem clipBlock (h : At c c.d.marked 60 s) (g : Inputs c s) (live : c.d.key.reset = false) :
    ∃ t, At c c.d.marked (if c.d.key.needed = false then 112 else 76) t ∧
      Clipped c t ∧ Route c s (clipEvents c.d.key) t := by
  obtain ⟨p,hp⟩ := loadAt .rcx .rbp 112 4 h 18 (by decide) rfl rfl
    (by change s.regs.rbp + 112 = _;rw [g.state];rfl) h.1.view.frontier rfl
  obtain ⟨q,hq⟩ := compareAt .r12 .rcx (i := 19) hp (by decide) rfl rfl
  obtain ⟨r,hr⟩ := selectAt hq g.first rfl (by
    change (Flags.sub .q s.regs.r12 c.d.s.acknowledged s.flags).cf = _
    rw [carry_sub,g.first])
  obtain ⟨w,hw⟩ := compareAt .r12 .r13 (i := 21) hr (by decide) rfl rfl
  obtain ⟨v,hv⟩ := shortJump (yes := 112) .ae 36 (c.d.key.needed = false) hw 22
    (by decide) rfl rfl (by unfold Offset;bv_omega) (by decide)
    (by
      change (!(Flags.sub .q c.d.start s.regs.r13 _).cf) = true ↔ _
      rw [carry_sub,g.stop,← c.d.skipTest live];simp)
  exact ⟨_,hv,(by exact ⟨g.state,rfl,g.stop,g.zero⟩),p.cons (q.cons (r.cons (w.cons v)))⟩

end Quic.StreamLoss.X86_64
