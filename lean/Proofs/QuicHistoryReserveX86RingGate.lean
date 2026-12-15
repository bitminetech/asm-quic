import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86RingBits

namespace Quic.HistoryReserve.X86_64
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

open Quic.CrxTouches.X86_64 (jumpTaken jumpSkipped)

theorem flagBits {data : Bytes} {i : Nat} (h : At c data 151 s) (regs : Registers c s (.ring i))
    (P : Prop) [Decidable P] (eq : bothBits s.regs.rax = 3 ↔ P) :
    ∃ t, At c data (if P then 163 else 169) t ∧ Registers c t (.ring i) ∧
      Route c s [cpu c.d.key 151 4 none none,cpu c.d.key 155 3 none none,
        cpu c.d.key 158 3 none none,cpu c.d.key 161 2 none none] t := by
  let a := ringShift s
  let b := ringMask a
  let q := {b with flags := Flags.sub .d (b.regs.rax &&& 4294967295#64) 3 b.flags, rip := b.rip+3}
  let t := {q with rip := Offset c.d.b.entry (if P then 163 else 169)}
  have p₁ : Route c s [cpu c.d.key 151 4 none none] a := by
    refine tick (i := 38) (op := ⟨.shift .shr .q (.reg .rax) (.imm8 24),4⟩)
      (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ (shiftFlags s h.1.live)
    · change (s.rip,4,none,none) = (_ : Access)
      rw [h.2];rfl
    · simp [Safe]
  have pa : a.rip = Offset c.d.b.entry 155 := by
    change s.rip+4 = _;rw [h.2];exact offPlus _ 151 4
  have p₂ : Route c a [cpu c.d.key 155 3 none none] b := by
    refine tick (i := 39) (op := ⟨.bin .and .d (.reg .rax) (.imm 3),3⟩)
      (by decide) pa h.1.live h.1.code.caller rfl ?_ ?_ (maskFlags a h.1.live)
    · change (a.rip,3,none,none) = (_ : Access)
      rw [pa];rfl
    · simp [Safe]
  have pb : b.rip = Offset c.d.b.entry 158 := by
    change a.rip+3 = _;rw [pa];exact offPlus _ 155 3
  have p₃ : Route c b [cpu c.d.key 158 3 none none] q := by
    refine tick (i := 40) (op := ⟨.bin .cmp .d (.reg .rax) (.imm 3),3⟩)
      (by decide) pb h.1.live h.1.code.caller rfl ?_ ?_ (cmpBits b h.1.live)
    · change (b.rip,3,none,none) = (_ : Access)
      rw [pb];rfl
    · simp [Safe]
  have pq : q.rip = Offset c.d.b.entry 161 := by
    change b.rip+3 = _;rw [pb];exact offPlus _ 158 3
  have p₄ : Route c q [cpu c.d.key 161 2 none none] t := by
    refine tick (i := 41) (op := ⟨.jcc .ne 6,2⟩)
      (by decide) pq h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (q.rip,2,none,none) = (_ : Access)
      rw [pq];rfl
    · simp [Safe]
    · have flag : Cc.eval .ne q.flags = true ↔ ¬ P :=
        (cmpBitsFlag s.regs.rax b.flags).trans (not_congr eq)
      unfold t
      by_cases ok : P
      · rw [if_pos ok]
        exact jumpSkipped q h.1.live .ne 6 _ (Bool.eq_false_iff.mpr (fun f => flag.mp f ok))
          (by rw [pq];exact offPlus _ 161 2)
      · rw [if_neg ok]
        exact jumpTaken q h.1.live .ne 6 _ (flag.mpr ok)
          (by rw [pq];unfold Offset;bv_omega) (canonicalAt c 169 (by decide))
  exact ⟨t,⟨⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩,regs,
    p₁.cons (p₂.cons (p₃.cons p₄))⟩

def ringEvents (k : Public) (i : Nat) :=
  [cpu k 142 3 none none,
       cpu k 145 2 none none,
       cpu k 147 4 (some ((Offset (Offset k.b.state (k.g.slot i)) 16),8)) none,
       cpu k 151 4 none none,
       cpu k 155 3 none none,
       cpu k 158 3 none none,
       cpu k 161 2 none none]

attribute [local irreducible] word readLE

private theorem readBits {i a : Nat} {data : Bytes} (span : Span c.d a 128)
    (h : At c data 147 s) (regs : Registers c s (.ring i)) (ptr : s.regs.r10 = Offset c.d.b.state a) :
    ∃ t, At c data 151 t ∧ Registers c t (.ring i) ∧
      t.regs.rax = word data (a + 16) ∧
      Route c s [cpu c.d.key 147 4 (some (Offset (Offset c.d.b.state a) 16,8)) none] t := by
  obtain ⟨p,hp⟩ := loadAt .r10 .rax 16 4 h 37 (by decide) rfl rfl
    (by change s.regs.r10+16 = _;rw [ptr];exact offPlus _ _ 16)
    (span.part 16 (by decide) (by decide)) rfl
  rw [← offPlus c.d.b.state a 16] at p
  exact ⟨_,hp,regs,rfl,p⟩

theorem ringGate {i : Nat} (hi : i < c.d.a.ring.length)
    (h : Invariant c (.ring i) c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if qualified c.d.a.ring[i] = true then 163 else 169) t ∧
      Registers c t (.ring i) ∧ Route c s (ringEvents c.d.key i) t := by
  obtain ⟨b,hb,regs,first⟩ := testRing (Nat.le_of_lt hi) h
  rw [if_neg (Nat.ne_of_lt hi)] at hb
  obtain ⟨q,hq,rq,val,p⟩ := readBits (slotSpan c.d hi) hb regs regs.2.2.2.2.2.2.2.1
  obtain ⟨t,ht,rt,last⟩ := flagBits hq rq (qualified c.d.a.ring[i] = true)
    (by rw [val];exact slotTest c.d hi)
  exact ⟨t,ht,rt,Route.append first (p.cons last)⟩

end Quic.HistoryReserve.X86_64
