import Proofs.QuicStreamReadARM64Setup
import Proofs.QuicStreamReadARM64Select

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

/-- Register and branch blocks outside the copy loop preserve the entire RAM
    image as well as the state protected by the platform ABI. -/
structure ReadOnly (s t : CPU) : Prop where
  core : CoreFrame s t
  memory : t.mem = s.mem

theorem ReadOnly.refl (s : CPU) : ReadOnly s s := ⟨CoreFrame.refl s, rfl⟩

theorem ReadOnly.trans {s t u : CPU} (a : ReadOnly s t) (b : ReadOnly t u) :
    ReadOnly s u := ⟨a.core.trans b.core, b.memory.trans a.memory⟩

theorem ReadOnly.advanceTo (base : Address) (i : Nat) (s : CPU) :
    ReadOnly s (advanceTo base i s) := ⟨framePC _ _, rfl⟩

theorem ReadOnly.put (base : Address) (i : Nat) (s : CPU) (r : BitVec 5) (v : Word)
    (scratch : r.toNat ≤ 10) : ReadOnly s (put base i s r v) :=
  ⟨framePut _ _ _ _ _ scratch, rfl⟩

theorem ReadOnly.flags (base : Address) (i : Nat) (s : CPU) (f : PState) :
    ReadOnly s (flags base i s f) := ⟨frameFlags _ _ _ _, rfl⟩

theorem ReadOnly.statusResult (base : Address) (i : Nat) (s : CPU) (r : BitVec 5)
    (a b : Word) (scratch : r.toNat ≤ 10) : ReadOnly s (statusResult base i s r a b) :=
  ⟨frameStatus _ _ _ _ _ _ scratch, rfl⟩

theorem ReadOnly.ready {base resume : Address} {s t : CPU} (h : ReadOnly s t)
    (ready : Ready base resume s) : Ready base resume t := by
  have live : t.status = s.status := congrArg (·.status) h.core.2
  exact ⟨h.memory ▸ ready.loaded, live.trans ready.live, ready.apart⟩

theorem CoreFrame.link {s t : CPU} (h : CoreFrame s t) : reg t 30 = reg s 30 := by
  change t.regs.read 30 = s.regs.read 30
  exact h.1 _ (by decide)

theorem capacityReadOnly (base : Address) (s : CPU) : ReadOnly s (afterCapacity base s) := by
  change ReadOnly s (afterCapacity base s)
  unfold afterCapacity
  split
  · apply ReadOnly.trans _ (ReadOnly.advanceTo _ _ _)
    exact ((ReadOnly.put _ _ _ _ _ (by decide)).trans
      (ReadOnly.put _ _ _ _ _ (by decide))).trans (ReadOnly.statusResult _ _ _ _ _ _ (by decide))
  · split
    · apply ReadOnly.trans _ (ReadOnly.advanceTo _ _ _)
      apply ReadOnly.trans _ (ReadOnly.flags _ _ _ _)
      apply ReadOnly.trans _ (ReadOnly.put _ _ _ _ _ (by decide : (6#5).toNat ≤ 10))
      apply ReadOnly.trans _ (ReadOnly.advanceTo _ _ _)
      exact ((ReadOnly.put _ _ _ _ _ (by decide)).trans
        (ReadOnly.put _ _ _ _ _ (by decide))).trans (ReadOnly.statusResult _ _ _ _ _ _ (by decide))
    · apply ReadOnly.trans _ (ReadOnly.advanceTo _ _ _)
      apply ReadOnly.trans _ (ReadOnly.advanceTo _ _ _)
      apply ReadOnly.trans _ (ReadOnly.flags _ _ _ _)
      apply ReadOnly.trans _ (ReadOnly.put _ _ _ _ _ (by decide : (6#5).toNat ≤ 10))
      apply ReadOnly.trans _ (ReadOnly.advanceTo _ _ _)
      exact ((ReadOnly.put _ _ _ _ _ (by decide)).trans
        (ReadOnly.put _ _ _ _ _ (by decide))).trans (ReadOnly.statusResult _ _ _ _ _ _ (by decide))

theorem setupReadOnly (base : Address) (s : CPU) : ReadOnly s (afterSetup base s) := by
  have a : ReadOnly s (setupDest base s) :=
    ((((ReadOnly.put _ _ _ _ _ (by decide)).trans (ReadOnly.put _ _ _ _ _ (by decide))).trans
      (ReadOnly.put _ _ _ _ _ (by decide))).trans (ReadOnly.put _ _ _ _ _ (by decide))).trans
      (ReadOnly.put _ _ _ _ _ (by decide))
  have b : ReadOnly s (setupAvailable base s) :=
    (a.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.statusResult _ _ _ _ _ _ (by decide))
  have c : ReadOnly s (setupRequested base s) :=
    (b.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.flags _ _ _ _)
  have d : ReadOnly s (setupSkip base s) :=
    ((c.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.put _ _ _ _ _ (by decide))).trans
      (ReadOnly.statusResult _ _ _ _ _ _ (by decide))
  have e : ReadOnly s (setupBudget base s) :=
    ((d.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.put _ _ _ _ _ (by decide))).trans
      (ReadOnly.flags _ _ _ _)
  have f : ReadOnly s (setupArena base s) :=
    (e.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.statusResult _ _ _ _ _ _ (by decide))
  unfold afterSetup
  split
  · exact a.trans (ReadOnly.advanceTo _ _ _)
  split
  · exact b.trans (ReadOnly.advanceTo _ _ _)
  split
  · exact c.trans (ReadOnly.advanceTo _ _ _)
  split
  · exact d.trans (ReadOnly.advanceTo _ _ _)
  split
  · exact e.trans (ReadOnly.advanceTo _ _ _)
  split
  · exact f.trans (ReadOnly.advanceTo _ _ _)
  · exact ((f.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.put _ _ _ _ _ (by decide))).trans
      (ReadOnly.put _ _ _ _ _ (by decide))

theorem headerReadOnly (base : Address) (s : CPU) :
    ReadOnly s (headerTest base s).cpu := by
  simp only [headerTest]
  split
  · exact ReadOnly.advanceTo _ _ _
  have a : ReadOnly s (flags base 30 (advanceTo base 29 s) (maskFlags (reg s 7))) :=
    (ReadOnly.advanceTo _ _ _).trans (ReadOnly.flags _ _ _ _)
  split
  · exact a.trans (ReadOnly.advanceTo _ _ _)
  let link := reg s 7
  let src := reg s 1 + link
  let len := s.mem.read64 (src + 8)
  let start := flags base 30 (advanceTo base 29 s) (maskFlags link)
  let b := statusResult base 32 (advanceTo base 31 start) 9 (reg s 3) link
  have rb : ReadOnly s b :=
    (a.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.statusResult _ _ _ _ _ _ (by decide))
  split
  · exact rb.trans (ReadOnly.advanceTo _ _ _)
  let c := put base 34 (advanceTo base 33 b) 10 src
  let d := put base 35 c 2 len
  have rd : ReadOnly s d :=
    (((rb.trans (ReadOnly.advanceTo _ _ _)).trans
      (ReadOnly.put _ _ _ _ _ (by decide))).trans (ReadOnly.put _ _ _ _ _ (by decide)))
  split
  · exact rd.trans (ReadOnly.advanceTo _ _ _)
  let e := flags base 37 (advanceTo base 36 d) (compareFlags (reg s 3 - link) len)
  have re : ReadOnly s e :=
    (rd.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.flags _ _ _ _)
  split
  · exact re.trans (ReadOnly.advanceTo _ _ _)
  let f := statusResult base 39 (advanceTo base 38 e) 0 (reg s 0) len
  have rf : ReadOnly s f :=
    (re.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.statusResult _ _ _ _ _ _ (by decide))
  split
  · exact rf.trans (ReadOnly.advanceTo _ _ _)
  · exact (rf.trans (ReadOnly.advanceTo _ _ _)).trans (ReadOnly.put _ _ _ _ _ (by decide))

theorem statusTailReadOnly (resume : Address) (exit : Nat) (s : CPU) :
    ReadOnly s (statusTail resume exit s) := by
  constructor
  · exact (frameReg _ _ _ (by decide)).trans (framePC _ _)
  · rfl

theorem statusTailResult (resume : Address) (exit : Nat) (s : CPU) :
    reg (statusTail resume exit s) 0 =
      (if exit = 60 then 2 else if exit = 62 then 1 else 0) := by
  unfold statusTail
  rw [reg_setPC]
  exact readReg_writeSame (by decide : (0 : BitVec 5) ≠ 31)

end Quic.StreamRead.ARM64
