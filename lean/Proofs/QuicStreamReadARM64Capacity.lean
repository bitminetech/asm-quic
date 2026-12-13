import Proofs.QuicStreamReadARM64Branches
import Proofs.QuicStreamReadARM64Byte

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def dstStart (s : CPU) : Word := s.mem.read64 (reg s 3 + 16)
def dstExtent (s : CPU) : Word := s.mem.read64 (reg s 3 + 8)
def requested (s : CPU) : Word := s.mem.read64 (reg s 2 + 8)

def afterCapacity (base : Address) (s : CPU) : CPU :=
  let a := put base 1 s 5 (dstStart s)
  let b := put base 2 a 9 (dstExtent s)
  let c := statusResult base 3 b 9 (dstExtent s) (dstStart s)
  if dstExtent s < dstStart s then advanceTo base 62 c
  else
    let d := put base 5 (advanceTo base 4 c) 6 (requested s)
    let e := flags base 6 d (compareFlags (dstExtent s - dstStart s) (requested s))
    if dstExtent s - dstStart s < requested s then advanceTo base 62 e
    else advanceTo base (if requested s = 0#64 then 64 else 8) (advanceTo base 7 e)

def capacityTrace (base : Address) (s : CPU) : List Access :=
  [readAt base 0 (reg s 3 + 16), readAt base 1 (reg s 3 + 8), idle base 2, idle base 3] ++
    if dstExtent s < dstStart s then []
    else [readAt base 4 (reg s 2 + 8), idle base 5, idle base 6] ++
      if dstExtent s - dstStart s < requested s then [] else [idle base 7]

theorem capacityWalk {base resume : Address} {s : CPU} (ready : Ready base resume s)
    (pc : s.pc = site base 0)
    (readStart : s.mem.canRead (reg s 3 + 16) 8 = true)
    (readExtent : s.mem.canRead (reg s 3 + 8) 8 = true)
    (readCount : s.mem.canRead (reg s 2 + 8) 8 = true) :
    Walk base resume (capacityTrace base s) s (afterCapacity base s) := by
  let a := put base 1 s 5 (dstStart s)
  let b := put base 2 a 9 (dstExtent s)
  let c := statusResult base 3 b 9 (dstExtent s) (dstStart s)
  have ra : Ready base resume a := ready.put _ _ _
  have rb : Ready base resume b := ra.put _ _ _
  have rc : Ready base resume c := rb.statusResult _ _ _ _
  have w₀ : Walk base resume [readAt base 0 (reg s 3 + 16)] s a :=
    stepLoad (i := 0) (d := 5) (r := 3) (off := 16) (by decide) rfl ready pc readStart
  have w₁ : Walk base resume [readAt base 1 (reg s 3 + 8)] a b := by
    have addr : reg a 3 = reg s 3 := by simp [a]
    have grant : a.mem.canRead (reg a 3 + 8) 8 = true := by
      rw [addr]
      exact readExtent
    have step := stepLoad (i := 1) (d := 9) (r := 3) (off := 8) (by decide) rfl ra rfl grant
    simpa only [addr, armRead] using step
  have w₂ : Walk base resume [idle base 2] b c := by
    have start : reg b 5 = dstStart s := by simp [b, a]
    have extent : reg b 9 = dstExtent s := by simp [b]
    have step := stepSub (i := 2) (d := 9) (a := 9) (b := 5) (set := true)
      (by decide) rfl rb rfl
    simpa only [if_true, start, extent] using step
  have w₃ := stepChoose (i := 3) (j := 62) (cc := .CC) (delta := 236)
    (by decide) rfl (by decide) rc rfl (conditionBelow (dstExtent s) (dstStart s))
  simp only [capacityTrace, afterCapacity]
  by_cases startBad : dstExtent s < dstStart s
  · rw [if_pos startBad] at w₃
    simp only [startBad, if_true]
    exact w₀.append (w₁.append (w₂.append w₃))
  rw [if_neg startBad] at w₃
  simp only [startBad, if_false]
  let d := put base 5 (advanceTo base 4 c) 6 (requested s)
  let e := flags base 6 d (compareFlags (dstExtent s - dstStart s) (requested s))
  have rd : Ready base resume d := (rc.advanceTo _).put _ _ _
  have re : Ready base resume e := rd.flags _ _
  have w₄ : Walk base resume [readAt base 4 (reg s 2 + 8)] (advanceTo base 4 c) d := by
    have reg2 : reg c 2 = reg s 2 := by
      rw [show reg c 2 = reg b 2 from reg_status_other _ _ _ _ _ _ _ (by decide : 2#5 ≠ 9#5)]
      simp [b, a]
    have grant : c.mem.canRead (reg c 2 + 8) 8 = true := by
      rw [reg2]
      exact readCount
    have step := stepLoad (i := 4) (d := 6) (r := 2) (off := 8)
      (by decide) rfl (rc.advanceTo 4) rfl grant
    simpa only [reg_advanceTo, reg2, armRead] using step
  have count : reg d 6 = requested s := by simp [d]
  have w₅ : Walk base resume [idle base 5] d e := by
    have room : reg d 9 = dstExtent s - dstStart s := by
      rw [show reg d 9 = reg c 9 by simp [d]]
      exact reg_status_same _ _ _ _ _ _ (by decide)
    have step := stepCmp (i := 5) (a := 9) (b := 6) (by decide) rfl rd rfl
    simpa only [room, count] using step
  have w₆ := stepChoose (i := 6) (j := 62) (cc := .CC) (delta := 224)
    (by decide) rfl (by decide) re rfl (conditionBelow (dstExtent s - dstStart s) (requested s))
  have initial := w₀.append (w₁.append (w₂.append (w₃.append (w₄.append w₅))))
  by_cases short : dstExtent s - dstStart s < requested s
  · rw [if_pos short] at w₆
    simp only [short, if_true]
    exact initial.append w₆
  rw [if_neg short] at w₆
  simp only [short, if_false]
  have w₇ := stepCBZ (i := 7) (j := 64) (r := 6) (delta := 228)
    (by decide) rfl (by decide) (re.advanceTo 7) rfl
  have sameCount : reg (advanceTo base 7 e) 6 = requested s := count
  rw [sameCount] at w₇
  exact initial.append (w₆.append w₇)

end Quic.StreamRead.ARM64
