import Proofs.QuicShellInitARM64Body

namespace Quic.ShellInit.ARM64
open Arm64 hiding TraceEvent
open Quic.ShellSockaddr (Address OS TraceEvent Within Apart)

set_option maxRecDepth 14000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

private theorem advance (base : Address) (i : Nat) : atSite base i + 4#64 = atSite base (i+1) := by
  unfold atSite
  rw [BitVec.add_assoc, show 4#64 = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]


def endTrace (b : Address) (s : State) : List TraceEvent :=
  let rd (i j : Nat) : TraceEvent := (atSite b i,some (saveBase s + BitVec.ofNat 64 j,16),none)
  [rd 15 80,rd 16 64,rd 17 48,rd 18 32,rd 19 16,rd 20 0,(atSite b 21,none,none)]

private def pop (u : State) (b : Address) (s : State) (i j : Nat) (a d : Reg) :=
  ((u.writeReg64 a (saved s j)).writeReg64 d (saved s (j+1))).setPC (atSite b (i+1))

private theorem pair (p : Program) (s u : State) (b : Address) (i j : Nat) (a d : Reg)
    (aligned : u.spAligned = true) (pc : u.pc = atSite b i)
    (lo : u.mem.canRead (u.sp + BitVec.ofNat 64 (8*j)) 8 = true)
    (hi : u.mem.canRead (u.sp + BitVec.ofNat 64 (8*j) + 8) 8 = true)
    (sp : u.sp = saveBase s) (k : Storage s n u.mem 12) (bound : j+1 < 12) :
    p.evalInst (.ldp .W64 false a d (.Offset .sp (BitVec.ofNat 64 (8*j)))) u =
      pop u b s i j a d := by
  rw [readPair p u _ a d aligned lo hi]
  have upper : u.sp + BitVec.ofNat 64 (8*j) + 8 = slot s (j+1) := by
    rw [sp,slot,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  have lower : u.sp + BitVec.ofNat 64 (8*j) = slot s j := by rw [sp]; rfl
  unfold restorePair State.advancePC
  rw [upper,lower,k.restore j (by omega),k.restore (j+1) bound]
  change ((u.writeReg64 a (saved s j)).writeReg64 d (saved s (j+1))).setPC (u.pc+4#64) = _
  rw [pc,advance]
  rfl

theorem restore {os b s n m} (e : Entry os b n s) (k : Storage s n m 12) (v : Address) :
    ∃ t, Fetched (program os b) (ready b s m v) (endTrace b s) t ∧
      t.mem = m ∧ t.readReg64 .x0 = v ∧ NormalReturn s t := by
  have aligned := alignedMask (saveBase s) (saveAligned _ e.stack)
  have permit (i : Nat) (hi : i + 8 ≤ 96) :
      m.canRead (saveBase s + BitVec.ofNat 64 i) 8 = true := k.readable _ (e.stackRead i 8 hi)
  let u15 := ready b s m v
  let u16 := pop u15 b s 15 10 (.gpr 27) (.gpr 28)
  have p15 : Fetched (program os b) u15
      [(atSite b 15,some (saveBase s + BitVec.ofNat 64 80,16),none)] u16 := by
    refine retired (t := u15) (stepIndex := 15) e k.safe e.running rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp (BitVec.ofNat 64 (8*10))))
      (by cases os <;> decide +kernel) rfl ?_
    refine pair _ s u15 b 15 10 _ _ ?_ rfl (permit 80 (by decide)) ?_ rfl k (by decide)
    · change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    · change m.canRead (saveBase s + 80 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact permit 88 (by decide)
  let u17 := pop u16 b s 16 8 (.gpr 25) (.gpr 26)
  have p16 : Fetched (program os b) u16
      [(atSite b 16,some (saveBase s + BitVec.ofNat 64 64,16),none)] u17 := by
    refine retired (t := u16) (stepIndex := 16) e k.safe e.running rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp (BitVec.ofNat 64 (8*8))))
      (by cases os <;> decide +kernel) rfl ?_
    refine pair _ s u16 b 16 8 _ _ ?_ rfl (permit 64 (by decide)) ?_ rfl k (by decide)
    · change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    · change m.canRead (saveBase s + 64 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact permit 72 (by decide)
  let u18 := pop u17 b s 17 6 (.gpr 23) (.gpr 24)
  have p17 : Fetched (program os b) u17
      [(atSite b 17,some (saveBase s + BitVec.ofNat 64 48,16),none)] u18 := by
    refine retired (t := u17) (stepIndex := 17) e k.safe e.running rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp (BitVec.ofNat 64 (8*6))))
      (by cases os <;> decide +kernel) rfl ?_
    refine pair _ s u17 b 17 6 _ _ ?_ rfl (permit 48 (by decide)) ?_ rfl k (by decide)
    · change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    · change m.canRead (saveBase s + 48 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact permit 56 (by decide)
  let u19 := pop u18 b s 18 4 (.gpr 21) (.gpr 22)
  have p18 : Fetched (program os b) u18
      [(atSite b 18,some (saveBase s + BitVec.ofNat 64 32,16),none)] u19 := by
    refine retired (t := u18) (stepIndex := 18) e k.safe e.running rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp (BitVec.ofNat 64 (8*4))))
      (by cases os <;> decide +kernel) rfl ?_
    refine pair _ s u18 b 18 4 _ _ ?_ rfl (permit 32 (by decide)) ?_ rfl k (by decide)
    · change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    · change m.canRead (saveBase s + 32 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact permit 40 (by decide)
  let u20 := pop u19 b s 19 2 (.gpr 19) (.gpr 20)
  have p19 : Fetched (program os b) u19
      [(atSite b 19,some (saveBase s + BitVec.ofNat 64 16,16),none)] u20 := by
    refine retired (t := u19) (stepIndex := 19) e k.safe e.running rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp (BitVec.ofNat 64 (8*2))))
      (by cases os <;> decide +kernel) rfl ?_
    refine pair _ s u19 b 19 2 _ _ ?_ rfl (permit 16 (by decide)) ?_ rfl k (by decide)
    · change (saveBase s &&& 15#64 == 0#64) = true
      rw [aligned]; rfl
    · change m.canRead (saveBase s + 16 + 8) 8 = true
      rw [BitVec.add_assoc]
      exact permit 24 (by decide)

  let u21 := pop (u20.writeReg64 .sp s.sp) b s 20 0 (.gpr 29) .lr
  have p20 : Fetched (program os b) u20
      [(atSite b 20,some (saveBase s + BitVec.ofNat 64 0,16),none)] u21 := by
    refine retired (t := u20) (stepIndex := 20) e k.safe e.running rfl (by simp [words])
      (i := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96))
      (by cases os <;> decide +kernel) ?_ ?_
    · rw [show saveBase s + BitVec.ofNat 64 0 = saveBase s from BitVec.add_zero _]
      rfl
    · have al : u20.spAligned = true := by
        change (saveBase s &&& 15#64 == 0#64) = true
        rw [aligned]; rfl
      have lo : m.canRead (saveBase s) 8 = true := by simpa using permit 0 (by decide)
      rw [readLast _ _ al lo (permit 8 (by decide))]
      change (((u20.writeReg64 .sp (saveBase s + 96)).writeReg64 (.gpr 29)
        (m.read64 (saveBase s))).writeReg64 .lr (m.read64 (saveBase s + 8))).setPC
        (atSite b 20 + 4#64) = _
      have low : m.read64 (saveBase s) = saved s 0 := by simpa [slot] using k.restore 0 (by decide)
      have high : m.read64 (saveBase s + 8) = saved s 1 := k.restore 1 (by decide)
      rw [advance,low,high,show saveBase s + 96 = s.sp from BitVec.sub_add_cancel _ _]
      rfl
  let t := u21.setPC (s.readReg64 .lr)
  have p21 : Fetched (program os b) u21 [(atSite b 21,none,none)] t := by
    refine retired (t := u21) (stepIndex := 21) e k.safe e.running rfl (by simp [words])
      (i := .ret .lr) (by cases os <;> decide +kernel) rfl ?_
    change u21.setPC (u21.readReg64 .lr) = _
    rfl
  refine ⟨t,p15.append (p16.append (p17.append (p18.append (p19.append (p20.append p21))))),
    rfl,rfl,rfl,rfl,e.running,?_,rfl,funext k.safe.perms⟩
  intro reg ne0 ne1 ne9 ne10
  simp [t,u21,u20,u19,u18,u17,u16,u15,pop,ready,q11,q10,q9,q8,start,enter,put,
    State.setPC,State.writeReg64,State.readReg64,State.setPState,State.setMem,
    RegFile.write,RegFile.read,saved,ne0,ne1,ne9,ne10]
  change reg ≠ 0#5 at ne0
  change reg ≠ 1#5 at ne1
  change reg ≠ 9#5 at ne9
  change reg ≠ 10#5 at ne10
  by_cases h30 : reg = 30#5
  · subst reg; rfl
  by_cases h29 : reg = 29#5
  · subst reg; rfl
  by_cases h20 : reg = 20#5
  · subst reg; rfl
  by_cases h19 : reg = 19#5
  · subst reg; rfl
  by_cases h22 : reg = 22#5
  · subst reg; rfl
  by_cases h21 : reg = 21#5
  · subst reg; rfl
  by_cases h24 : reg = 24#5
  · subst reg; rfl
  by_cases h23 : reg = 23#5
  · subst reg; rfl
  by_cases h26 : reg = 26#5
  · subst reg; rfl
  by_cases h25 : reg = 25#5
  · subst reg; rfl
  by_cases h28 : reg = 28#5
  · subst reg; rfl
  by_cases h27 : reg = 27#5
  · subst reg; rfl
  simp only [h30,h29,h20,h19,h22,h21,h24,h23,h26,h25,h28,h27,ne0,ne1,ne9,ne10,ite_false]

def trace (b : Address) (s : State) (short : Bool) :=
  preTrace b s ++ (bodyTrace b s short ++ endTrace b s)

theorem verified {os b s n} (e : Entry os b n s) :
    ∃ t, Fetched (program os b) s (trace b s (decide (n < required))) t ∧
      t.readReg64 .x0 = result n ∧ Written n (s.readReg64 .x0) t.mem.read8 ∧
      Frame n (s.readReg64 .x0) (saveBase s) 96 s.mem.read8 t.mem.read8 ∧ NormalReturn s t := by
  obtain ⟨run,f,out⟩ := body e
  obtain ⟨t,back,mem,status,normal⟩ := restore e f (result n)
  refine ⟨t,(prologue e).append (run.append back),status,?_,?_,normal⟩
  · rw [mem]; exact out
  · rw [mem]; exact f.safe.outsideFrame

#print axioms verified
end Quic.ShellInit.ARM64
