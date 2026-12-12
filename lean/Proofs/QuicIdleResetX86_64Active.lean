import Expected.QuicIdleResetX86_64Active
import Proofs.QuicIdleResetX86_64Ping

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped.X86_64 (address nonvolatile ambient)

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

private theorem basicFrame {s t : Cpu} (h : mathFrame s = mathFrame t) :
    (s.mem, s.ms, s.regs.rsp, nonvolatile s, ambient s) =
      (t.mem, t.ms, t.regs.rsp, nonvolatile t, ambient t) := by
  have memory : s.mem = t.mem := congrArg Prod.fst h
  have live : s.ms = t.ms := congrArg (Prod.fst ∘ Prod.snd) h
  have sp : s.regs.rsp = t.regs.rsp := congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h
  have nv : nonvolatile s = nonvolatile t := congrArg
    (Prod.fst ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h
  have am : ambient s = ambient t := congrArg
    (Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd ∘ Prod.snd) h
  rw [memory, live, sp, nv, am]

private theorem producedSum (a b sum : Word) (h : checkedAdd a b = some sum) :
    a+b = sum := by
  unfold checkedAdd at h
  split at h
  · contradiction
  · exact Option.some.inj h

private theorem tripleFinish (base : Word) (s : Cpu) (clock idle triple : Word)
    (ip : s.rip = address base 139) (live : s.ms = none)
    (image : memoryImage base s.mem = byteImage)
    (can : ∀ i < byteImage.length, canonical (address base i) = true)
    (value : s.regs.rax = triple)
    (clockSaved : s.mem.readSize .q (s.regs.rsp+8) = clock)
    (idleSaved : s.mem.readSize .q (s.regs.rsp+24) = idle) :
    let sum := checkedAdd (if triple.toNat < idle.toNat then idle else triple) (s.mem.readSize .q clock)
    ∃ t, Fetched base s
      ([(address base 139, some (s.regs.rsp+24,8), none), plain base 144, plain base 147,
        (address base 151, some (s.regs.rsp+8,8), none), (address base 156, some (clock,8), none), plain base 159] ++
        match sum with
        | none => Timer.idle.clampTrace base
        | some total => Timer.idle.capTrace base total) t ∧
      t.rip = address base 183 ∧ t.regs.rax = reserveDisabled sum ∧
      (t.mem, t.ms, t.regs.rsp, nonvolatile t, ambient t) =
        (s.mem, s.ms, s.regs.rsp, nonvolatile s, ambient s) := by
  dsimp only
  let q144 := move s .rcx idle (address base 144)
  let q147 := compare q144 triple idle (address base 147)
  let q151 := move q147 .rax (if triple.toNat < idle.toNat then idle else triple) (address base 151)
  let q156 := move q151 .rsi clock (address base 156)
  have e139 : Fetched base s [(address base 139, some (s.regs.rsp+24,8), none)] q144 := by
    have h := fetchedLoad base s .rcx .rsp 24 5 139 live ip image rfl (by decide)
    change Fetched base s [(address base 139, some (s.regs.rsp+24,8), none)]
      (move s .rcx (s.mem.readSize .q (s.regs.rsp+24)) (address base 144)) at h
    rwa [idleSaved] at h
  have e144 : Fetched base q144 [plain base 144] q147 := by
    refine fetched base 144 q144 q147 ⟨.bin .cmp .q (.reg .rax) (.reg .rcx),3⟩ _
      image live rfl rfl (by decide) rfl ?_
    refine (cmpReg q144 .rax .rcx live).trans ?_
    change compare q144 s.regs.rax idle (address base 144+BitVec.ofNat 64 3) = _
    rw [value, sumAddr]
  have e147 : Fetched base q147 [plain base 147] q151 := by
    refine fetched base 147 q147 q151 ⟨.cmov .b .q .rax (.reg .rcx),4⟩ _
      image live rfl rfl (by decide) rfl ?_
    refine (cmovReg q147 .b .rax .rcx live).trans ?_
    have flag : Cc.eval .b q147.flags = decide (triple.toNat < idle.toNat) :=
      carry triple idle q144.flags
    rw [flag]
    simp only [decide_eq_true_eq]
    change move q147 .rax (if triple.toNat < idle.toNat then idle else s.regs.rax)
      (address base 147 + BitVec.ofNat 64 4) = q151
    rw [value, sumAddr]
  have e151 : Fetched base q151 [(address base 151, some (s.regs.rsp+8,8), none)] q156 := by
    have h := fetchedLoad base q151 .rsi .rsp 8 5 151 live rfl image rfl (by decide)
    change Fetched base q151 [(address base 151, some (s.regs.rsp+8,8), none)]
      (move q151 .rsi (s.mem.readSize .q (s.regs.rsp+8)) (address base 156)) at h
    rwa [clockSaved] at h
  obtain ⟨q, hrun, qpc, qvalue, qframe⟩ := add_equal .idleDeadline base q156 rfl live image (can 167 (by decide))
  let interval := if triple.toNat < idle.toNat then idle else triple
  let sum := checkedAdd interval (s.mem.readSize .q clock)
  change q.rip = address base (if sum = none then 167 else 161) at qpc
  change q.regs.rax = interval + s.mem.readSize .q clock at qvalue
  have imageQ : memoryImage base q.mem = byteImage :=
    (congrArg (memoryImage base) (congrArg Prod.fst qframe)).trans image
  have liveQ : q.ms = none := (congrArg (fun f => f.2.1) qframe).trans live
  have path := append e139 (append e144 (append e147 (append e151 hrun)))
  cases h : sum with
  | none =>
    simp only [h, if_true] at qpc
    obtain ⟨t, finish, endPC, out, frame⟩ := clamp_equal .idle base q qpc liveQ imageQ (can 183 (by decide))
    refine ⟨t, ?_, endPC, ?_, show (t.mem, t.ms, t.regs.rsp, nonvolatile t, ambient t) =
          (s.mem, s.ms, s.regs.rsp, nonvolatile s, ambient s) from basicFrame (s := t) (t := q156) (frame.trans qframe)⟩
    · have sumEq : checkedAdd (if triple.toNat < idle.toNat then idle else triple) (s.mem.readSize .q clock) = none := h
      rw [sumEq]
      exact append path finish
    · have sumEq : checkedAdd (if triple.toNat < idle.toNat then idle else triple) (s.mem.readSize .q clock) = none := h
      rw [sumEq]
      exact out
  | some total =>
    have ne : sum ≠ none := by rw [h]; exact Option.some_ne_none _
    rw [if_neg ne] at qpc
    obtain ⟨t, finish, endPC, out, frame⟩ := cap_equal .idle base q qpc liveQ imageQ (can 183 (by decide))
    have qsum : q.regs.rax = total := qvalue.trans (producedSum _ _ _ h)
    rw [qsum] at finish out
    refine ⟨t, ?_, endPC, ?_, show (t.mem, t.ms, t.regs.rsp, nonvolatile t, ambient t) =
          (s.mem, s.ms, s.regs.rsp, nonvolatile s, ambient s) from basicFrame (s := t) (t := q156) (frame.trans qframe)⟩
    · have sumEq : checkedAdd (if triple.toNat < idle.toNat then idle else triple) (s.mem.readSize .q clock) = some total := h
      rw [sumEq]
      exact append path finish
    · have sumEq : checkedAdd (if triple.toNat < idle.toNat then idle else triple) (s.mem.readSize .q clock) = some total := h
      rw [sumEq]
      exact out

theorem active_equal : ActiveExpected := by
  intro base s clock idle period ip live image can clockSaved idleSaved idleNZ status output
  let q119 := (tested s .rax).setRip (address base 119)
  have e116 : Fetched base s [plain base 116] q119 :=
    fetchedTest base s .rax 116 live ip image rfl (by decide)
  have e119 := fetchedJump base q119 .ne 46 119 167 live rfl image rfl (by decide)
    ((congrArg (·+46#64) (sumAddr base 119 2)).trans (sumAddr base 121 46)) (can 167 (by decide))
  have flag : Cc.eval .ne q119.flags = !(decide (s.regs.rax = 0)) :=
    congrArg Bool.not (testZero s .rax)
  cases period with
  | none =>
    have statusNZ : s.regs.rax ≠ 0 := fun hz => by have bad := status.mp hz; contradiction
    let q167 := q119.setRip (address base 167)
    have e119' : Fetched base q119 [plain base 119] q167 := by
      simpa only [flag, statusNZ, decide_false, Bool.not_false, if_true] using e119
    obtain ⟨t, finish, endPC, val, frame⟩ := clamp_equal .idle base q167 rfl live image (can 183 (by decide))
    have path := append e116 (append e119' finish)
    exact ⟨t, path, endPC, by rw [val]; simp only [checkedIdle, if_neg idleNZ, bind, Option.bind, reserveDisabled], basicFrame (s := t) (t := q167) frame⟩
  | some p =>
    have statusZero : s.regs.rax = 0 := status.mpr rfl
    let q121 := q119.setRip (address base 121)
    let q126 := move q121 .rax p (address base 126)
    let q129 := move q126 .r8 p (address base 129)
    have e119' : Fetched base q119 [plain base 119] q121 := by
      simpa only [flag, statusZero, decide_true, Bool.not_true, Bool.false_eq_true, if_false] using e119
    have periodRead := output p (by simp : p ∈ some p)
    have e121 : Fetched base q121 [(address base 121, some (s.regs.rsp+40,8), none)] q126 := by
      have h := fetchedLoad base q121 .rax .rsp 40 5 121 live rfl image rfl (by decide)
      change Fetched base q121 [(address base 121, some (s.regs.rsp+40,8), none)]
        (move q121 .rax (s.mem.readSize .q (s.regs.rsp+40)) (address base 126)) at h
      rwa [periodRead] at h
    have e126 : Fetched base q126 [plain base 126] q129 := by
      refine fetched base 126 q126 q129 ⟨.mov .q (.reg .r8) (.reg .rax),3⟩ _
        image live rfl rfl (by decide) rfl ?_
      refine (moveReg q126 .r8 .rax live).trans ?_
      change move q126 .r8 p (address base 126+BitVec.ofNat 64 3) = _
      rw [sumAddr]
    obtain ⟨q, addDouble, ipQ, valQ, frameQ⟩ := add_equal .double base q129 rfl live image (can 167 (by decide))
    change q.rip = address base (if checkedAdd p p = none then 167 else 134) at ipQ
    change q.regs.rax = p+p at valQ
    have imageQ : memoryImage base q.mem = byteImage :=
      (congrArg (memoryImage base) (congrArg Prod.fst frameQ)).trans image
    have liveQ : q.ms = none := (congrArg (fun f => f.2.1) frameQ).trans live
    have pref := append e116 (append e119' (append e121 (append e126 addDouble)))
    cases doubled : checkedAdd p p with
    | none =>
      simp only [doubled, if_true] at ipQ
      obtain ⟨t, finish, endPC, val, frame⟩ := clamp_equal .idle base q ipQ liveQ imageQ (can 183 (by decide))
      have path := append pref finish
      exact ⟨t, by simp only [activeTrace, doubled]; exact path, endPC,
        by rw [val]; simp only [checkedIdle, if_neg idleNZ, bind, Option.bind, doubled, reserveDisabled], basicFrame (s := t) (t := q129) (frame.trans frameQ)⟩
    | some double =>
      simp only [doubled, Option.some_ne_none, if_false] at ipQ
      have qDouble : q.regs.rax = double := valQ.trans (producedSum _ _ _ doubled)
      have qPeriod : q.regs.r8 = p := congrArg (fun f => f.2.2.2.2.2.2.2.1) frameQ
      obtain ⟨u, addTriple, ipU, valU, frameU⟩ := add_equal .triple base q ipQ liveQ imageQ (can 167 (by decide))
      change u.rip = address base (if checkedAdd q.regs.rax q.regs.r8 = none then 167 else 139) at ipU
      change u.regs.rax = q.regs.rax+q.regs.r8 at valU
      rw [qDouble, qPeriod] at ipU valU
      have frameUQ := frameU.trans frameQ
      have imageU : memoryImage base u.mem = byteImage :=
        (congrArg (memoryImage base) (congrArg Prod.fst frameUQ)).trans image
      have liveU : u.ms = none := (congrArg (fun f => f.2.1) frameUQ).trans live
      have spU : u.regs.rsp = s.regs.rsp := congrArg (fun f => f.2.2.1) frameUQ
      have memU : u.mem = s.mem := congrArg Prod.fst frameUQ
      have pref' := append pref addTriple
      cases tripled : checkedAdd double p with
      | none =>
        simp only [tripled, if_true] at ipU
        obtain ⟨t, finish, endPC, val, frame⟩ := clamp_equal .idle base u ipU liveU imageU (can 183 (by decide))
        have path := append pref' finish
        exact ⟨t, by simp only [activeTrace, doubled, tripled]; exact path, endPC,
          by rw [val]; simp only [checkedIdle, if_neg idleNZ, bind, Option.bind, doubled, tripled, reserveDisabled], basicFrame (s := t) (t := q129) (frame.trans frameUQ)⟩
      | some triple =>
        simp only [tripled, Option.some_ne_none, if_false] at ipU
        have uTriple : u.regs.rax = triple := valU.trans (producedSum _ _ _ tripled)
        obtain ⟨t, finish, endPC, val, frame⟩ :=
          tripleFinish base u clock idle triple ipU liveU imageU can uTriple
            (by rw [memU, spU]; exact clockSaved) (by rw [memU, spU]; exact idleSaved)
        rw [memU, spU] at finish
        rw [memU] at val
        have path := append pref' finish
        exact ⟨t, by simp only [activeTrace, doubled, tripled]; exact path, endPC,
          by rw [val]; simp only [checkedIdle, if_neg idleNZ, bind, Option.bind, doubled, tripled], frame.trans (basicFrame (s := u) (t := q129) frameUQ)⟩

end Quic.IdleReset.X86_64
