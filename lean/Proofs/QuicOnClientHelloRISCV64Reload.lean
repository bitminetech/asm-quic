import Proofs.QuicOnClientHelloRISCV64ReloadSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def reloadLog (k : Field) (b : Buffers) : List Event :=
  [⟨address b.entry (callOffset k + 4),fetchWidth (address b.entry (callOffset k + 4)) (callOffset k + 4),[]⟩,
   ⟨address b.entry (cursorOffset k + 0),fetchWidth (address b.entry (cursorOffset k + 0)) (cursorOffset k + 0),[(.read,slot .linuxRV b 24,8)]⟩,
   ⟨address b.entry (cursorOffset k + 2),fetchWidth (address b.entry (cursorOffset k + 2)) (cursorOffset k + 2),[]⟩,
   ⟨address b.entry (cursorOffset k + 4),fetchWidth (address b.entry (cursorOffset k + 4)) (cursorOffset k + 4),[(.read,slot .linuxRV b 16,8)]⟩]

theorem reloadScope (k : Field) (e : Loaded l a) :
    Scoped .linuxRV a.b (reloadLog k a.b) := by
  have g := e.geometry
  have max : cursorOffset k ≤ 1084 := by cases k <;> decide
  have limit : callOffset k ≤ 1076 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := (callOffset k + 4))
    (by change (callOffset k + 4) + _ ≤ 1482;have := (fw (callOffset k + 4)).2;omega) (fw (callOffset k + 4)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (cursorOffset k + 0))
    (by change (cursorOffset k + 0) + _ ≤ 1482;have := (fw (cursorOffset k + 0)).2;omega) (fw (cursorOffset k + 0)).1 (singleAccess
      (x := (.read,slot .linuxRV a.b 24,8))
      (show reads .linuxRV a.b (slot .linuxRV a.b 24) 8 from
        .inr (.inr (.inl (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 24) (n := 8) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := (cursorOffset k + 2))
    (by change (cursorOffset k + 2) + _ ≤ 1482;have := (fw (cursorOffset k + 2)).2;omega) (fw (cursorOffset k + 2)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := (cursorOffset k + 4))
    (by change (cursorOffset k + 4) + _ ≤ 1482;have := (fw (cursorOffset k + 4)).2;omega) (fw (cursorOffset k + 4)).1 (singleAccess
      (x := (.read,slot .linuxRV a.b 16,8))
      (show reads .linuxRV a.b (slot .linuxRV a.b 16) 8 from
        .inr (.inr (.inl (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _)
          (g.slotInside (i := 16) (n := 8) (by decide) (by decide)))))))) ?_
  exact .empty

structure Reloaded (l : Load .linuxRV) (a : Invocation) (k : Field) (origin t : RAMMachine)
    (cur : Address) (n : Nat) : Prop where
  pc : At (a := a) l t (cursorOffset k + 6)
  sp : HasWord t 2 (a.b.fp .linuxRV)
  next : HasWord t 10 (cur+2)
  result : HasWord t 11 (BitVec.ofNat 64 n)
  kept : ∀ {j v}, xreg j ≠ .x1 → xreg j ≠ .x10 → xreg j ≠ .x11 → xreg j ≠ .x12 →
    xreg j ≠ .x13 → xreg j ≠ .x14 → HasWord origin j v → HasWord t j v
  reply : Reply .linuxRV a.b (bytes a origin) (bytes a t) cur n

theorem skipError (k : Field) (e : Loaded l a)
    (pc : At (a := a) l s (callOffset k+4)) (status : HasWord s 10 0) :
    Runs a [observe (address l.actualEntry (callOffset k+4)) (callOffset k+4) s]
      s (skipStep l.actualEntry (callOffset k+4) s) ∧
    At (a := a) l (skipStep l.actualEntry (callOffset k+4) s) (cursorOffset k) := by
  cases k
  · change At (a := a) l s 80 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check80 s (e.controls _ pc.frame).2.2) .ne 1332 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  · change At (a := a) l s 204 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check204 s (e.controls _ pc.frame).2.2) .ne 1208 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  · change At (a := a) l s 274 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check274 s (e.controls _ pc.frame).2.2) .ne 1138 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  · change At (a := a) l s 438 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check438 s (e.controls _ pc.frame).2.2) .ne 974 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  · change At (a := a) l s 510 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check510 s (e.controls _ pc.frame).2.2) .ne 902 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  · change At (a := a) l s 568 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check568 s (e.controls _ pc.frame).2.2) .ne 844 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  · change At (a := a) l s 736 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check736 s (e.controls _ pc.frame).2.2) .ne 676 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  · change At (a := a) l s 806 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check806 s (e.controls _ pc.frame).2.2) .ne 606 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  · change At (a := a) l s 874 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check874 s (e.controls _ pc.frame).2.2) .ne 538 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  · change At (a := a) l s 952 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check952 s (e.controls _ pc.frame).2.2) .ne 460 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  · change At (a := a) l s 1020 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check1020 s (e.controls _ pc.frame).2.2) .ne 392 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  · change At (a := a) l s 1080 at pc
    exact one_branch e pc (lhs := 10) (rhs := 0) (target := 1412)
      (by decide +kernel) (check1080 s (e.controls _ pc.frame).2.2) .ne 332 0 0
      (.inr (validReg _ (by decide))) (.inl rfl) status rfl rfl
      (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)

theorem Back.reload {k : Field} {origin : RAMMachine} {cur : Address} {n : Nat}
    (h : Back l a k origin s cur n) (e : Loaded l a) (c : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b c ((reloadLog k a.b).map Observation.step) s t ∧
      Reloaded l a k origin t cur n := by
  have g := e.geometry
  obtain ⟨r0,pos1⟩ := skipError k e h.pc h.status
  let u1 := skipStep l.actualEntry (callOffset k+4) s
  change At (a := a) l u1 (cursorOffset k+0) at pos1
  have sp1 : HasWord u1 2 (a.b.fp .linuxRV) := h.sp.skip
  have m1 : mappedBytes (mapping a u1) (cell .linuxRV a.b 136) 8 = cur := by
    rw [mappedWord (g.frameFit (d := 136) (by decide))
      (show bytes a u1 = bytes a s from bytes_mem_congr rfl)]
    exact h.reply.cursor
  obtain ⟨r1,pos2⟩ := one_load8 e pos1 (src := 2) (dst := 10) (by cases k <;> decide +kernel)
    (reload0 k u1 (e.controls _ pos1.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp1 136 rfl
    (cell .linuxRV a.b 136) rfl
    ⟨by decide,(wordSlot g (d := 136) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inl (g.frameRead (d := 136) (by decide) (by decide))))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [m1] at r1 pos2
  let u2 := regStep l.actualEntry (cursorOffset k+0) u1 10 cur
  have wd1 : instructionWidth (cursorOffset k+0) = 2 := by cases k <;> rfl
  rw [wd1] at pos2
  change At (a := a) l u2 (cursorOffset k+2) at pos2
  have sp2 : HasWord u2 2 (a.b.fp .linuxRV) := sp1.regKeep (by decide)
  have cursor : HasWord u2 10 cur := word_set (validReg _ (by decide)) _
  obtain ⟨r2,pos3⟩ := one_addi e pos2 (src := 10) (dst := 10)
    (by cases k <;> decide +kernel) (reload2 k u2 (e.controls _ pos2.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ cursor 2 rfl
  let u3 := regStep l.actualEntry (cursorOffset k+2) u2 10 (cur+2)
  have wd2 : instructionWidth (cursorOffset k+2) = 2 := by cases k <;> rfl
  rw [wd2] at pos3
  change At (a := a) l u3 (cursorOffset k+4) at pos3
  have sp3 : HasWord u3 2 (a.b.fp .linuxRV) := sp2.regKeep (by decide)
  have m3 : mappedBytes (mapping a u3) (cell .linuxRV a.b 128) 8 = (BitVec.ofNat 64 n) := by
    rw [mappedWord (g.frameFit (d := 128) (by decide))
      (show bytes a u3 = bytes a s from bytes_mem_congr rfl)]
    exact h.reply.output
  obtain ⟨r3,pos4⟩ := one_load8 e pos3 (src := 2) (dst := 11) (by cases k <;> decide +kernel)
    (reload4 k u3 (e.controls _ pos3.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp3 128 rfl
    (cell .linuxRV a.b 128) rfl
    ⟨by decide,(wordSlot g (d := 128) (by decide) (by decide)).1.2.1,
      .inr (.inr (.inl (g.frameRead (d := 128) (by decide) (by decide))))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [m3] at r3 pos4
  let u4 := regStep l.actualEntry (cursorOffset k+4) u3 11 (BitVec.ofNat 64 n)
  have wd3 : instructionWidth (cursorOffset k+4) = 2 := by cases k <;> rfl
  rw [wd3] at pos4
  change At (a := a) l u4 (cursorOffset k+6) at pos4
  have sp4 : HasWord u4 2 (a.b.fp .linuxRV) := sp3.regKeep (by decide)
  have path := r0.path.append (r1.path.append (r2.path.append r3.path))
  have log :
      [observe (address l.actualEntry (callOffset k+4)) (callOffset k+4) s,
       observe (address l.actualEntry (cursorOffset k+0)) (cursorOffset k+0) u1,
       observe (address l.actualEntry (cursorOffset k+2)) (cursorOffset k+2) u2,
       observe (address l.actualEntry (cursorOffset k+4)) (cursorOffset k+4) u3] =
      reloadLog k a.b := by
    rw [← e.located.entry]
    have stack : reg u1 .x2 = a.b.fp .linuxRV := by unfold reg;rw [show u1.regs.get? .x2 = _ from sp1];rfl
    have stack' : reg u3 .x2 = a.b.fp .linuxRV := by unfold reg;rw [show u3.regs.get? .x2 = _ from sp3];rfl
    unfold reloadLog
    rw [show slot .linuxRV a.b 24 = reg u1 .x2 + 136 by rw [stack];rfl,
      show slot .linuxRV a.b 16 = reg u3 .x2 + 128 by rw [stack'];rfl]
    cases k <;> rfl
  change Path engine .linuxRV a.b [_,_,_,_] s u4 at path
  rw [log] at path
  have next : HasWord u3 10 (cur+2) := word_set (validReg _ (by decide)) _
  refine ⟨_,.block path (reloadScope k e),pos4,sp4,next.regKeep (by decide),
    word_set (validReg _ (by decide)) _,?_,?_⟩
  · intro j v ne1 ne10 ne11 ne12 ne13 ne14 before
    apply HasWord.regKeep _ ne11
    apply HasWord.regKeep _ ne10
    exact (h.kept ne1 ne10 ne11 ne12 ne13 ne14 before).skip.regKeep ne10
  · rw [show bytes a u4 = bytes a s from bytes_mem_congr rfl]
    exact h.reply

end Quic.OnClientHello.RISCV64
