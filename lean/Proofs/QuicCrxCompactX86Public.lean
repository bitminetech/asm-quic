import Proofs.QuicCrxCompactX86Output

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline Quic.Reference.CrxCompact
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

structure PublicInput (a b : State) : Prop where
  space : a.cpu.regs.rdi = b.cpu.regs.rdi
  origin : inputOrigin a = inputOrigin b
  taken : inputTaken a = inputTaken b
  count : inputCount a = inputCount b
  ranges : ∀ i, i < 4 → i < inputCount a →
    rangeAt a.cpu.mem.read a.cpu.regs.rdi i = rangeAt b.cpu.mem.read a.cpu.regs.rdi i

theorem publicInput {os : OS} {l l' : Load os.profile} {s s' : State}
    (agree : agreement (machine os) l l' s s') : PublicInput s s' := by
  have space : s.cpu.regs.rdi = s'.cpu.regs.rdi := congrArg Public.space agree.1
  have view : PublicMetadata s.cpu.mem.read s'.cpu.mem.read s.cpu.regs.rdi := agree.2
  refine ⟨space, ?_, ?_, ?_, view.2.2.2⟩
  · unfold inputOrigin
    rw [← space, view.1]
  · unfold inputTaken
    rw [← space, view.2.1]
  · unfold inputCount
    rw [← space, view.2.2.1]

theorem publicDecode {a b : State} (rel : PublicInput a b) (small : inputCount a ≤ 4) :
    (inputState a).base = (inputState b).base ∧
      (inputState a).taken = (inputState b).taken ∧
      (inputState a).ranges = (inputState b).ranges := by
  have cb : inputCount b ≤ 4 := rel.count ▸ small
  have av := decodeRanges a.cpu.mem.read a.cpu.regs.rdi a.cpu.regs.rsi (inputCount a) rfl small
  have bv := decodeRanges b.cpu.mem.read b.cpu.regs.rdi b.cpu.regs.rsi (inputCount b) rfl cb
  refine ⟨congrArg BitVec.toNat rel.origin, congrArg BitVec.toNat rel.taken, ?_⟩
  change (inputState a).ranges = _ at av
  change (inputState b).ranges = _ at bv
  rw [av, bv, rangeInputView, rangeInputView, ← rel.space, ← rel.count]
  apply List.map_congr_left
  intro i hi
  exact rel.ranges i (Nat.lt_of_lt_of_le (List.mem_range.mp hi) small) (List.mem_range.mp hi)

theorem publicStatus {a b : Quic.Reference.CrxCompact.State}
    (h : a.base = b.base ∧ a.taken = b.taken ∧ a.ranges = b.ranges) : status a = status b := by
  unfold status valid contiguousPrefix
  rw [h.1, h.2.1, h.2.2]

theorem wordsPublic {a b : Bytes} {space : Word} {i : Nat} (rel : rangeAt a space i = rangeAt b space i) :
    word a (slotAt space i) = word b (slotAt space i) ∧
      word a (offset (slotAt space i) 8) = word b (offset (slotAt space i) 8) :=
  ⟨BitVec.eq_of_toNat_eq (congrArg Range.start rel), by
    simp only [slotAt, offsetAdd]
    exact BitVec.eq_of_toNat_eq (congrArg Range.stop rel)⟩

private theorem scanPlanPublic (base space stop : Word) (a b : Bytes) (i n : Nat)
    (agree : ∀ j, i < j → j ≤ i+n → rangeAt a space j = rangeAt b space j) :
    scanPlan base a n (slotAt space i) stop = scanPlan base b n (slotAt space i) stop := by
  induction n generalizing i stop with
  | zero => rfl
  | succ n ih =>
    have words := wordsPublic (agree (i+1) (by omega) (by omega))
    rw [scanPlan, scanPlan, ← slotSucc, words.1, words.2]
    have tail := ih (word b (offset (slotAt space (i+1)) 8)) (i+1) (fun j lo hi => agree j (by omega) (by omega))
    rw [tail]

private theorem scanPublic (base space taken : Word) (a b : Bytes) (n : Nat)
    (agree : ∀ j, j < n → rangeAt a space j = rangeAt b space j) :
    scanTrace base space taken a n = scanTrace base space taken b n ∧
      scanEnd base space taken a n = scanEnd base space taken b n := by
  cases n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n =>
    have words := wordsPublic (agree 0 (by omega))
    have rest := scanPlanPublic base space (word b (offset (slotAt space 0) 8)) a b 0 n
      (fun j _ hi => agree j (by omega))
    simp only [scanTrace, scanEnd, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, words.1, words.2, rest, and_self]

theorem validationPublic {os : OS} {l l' : Load os.profile} {s s' : State}
    (agree : agreement (machine os) l l' s s') (small : inputCount s ≤ 4) :
    validationTrace l s = validationTrace l' s' := by
  have rel := publicInput agree
  have keyEq : key l s = key l' s' := agree.1
  have scans := scanPublic (key l s).entry (key l s).space (inputTaken s) s.cpu.mem.read s'.cpu.mem.read (inputCount s)
    (fun i hi => rel.ranges i (by omega) hi)
  simp only [validationTrace, ← keyEq, ← rel.taken, ← rel.count, ← rel.origin, scans.1, scans.2]

private theorem rewritePublic (k : Public) (g : (spaceLoan k).Valid) (take : Word) (n : Nat)
    (small : n < 4) (a b : Bytes)
    (countA : word a (offset k.space countOffset) = BitVec.ofNat 64 (n+1))
    (countB : word b (offset k.space countOffset) = BitVec.ofNat 64 (n+1))
    (last : word a (offset (slotAt k.space 0) 8) = word b (offset (slotAt k.space 0) 8)) :
    rewriteTrace k.entry k.space take n a = rewriteTrace k.entry k.space take n b := by
  have retireA := (rewriteMetadata g a take n small countA).1
  have retireB := (rewriteMetadata g b take n small countB).1
  have firstEq := congrArg (fun w : Word => w - take = 0#64) last
  have retire := retireA.trans (firstEq.trans retireB.symm)
  unfold rewriteTrace
  by_cases h : shouldRetire k.space (shiftedView k.space take n a)
  · rw [if_pos h, if_pos (retire ▸ h)]
  · rw [if_neg h, if_neg (retire ▸ h)]

private theorem compactPublic {os : OS} {l l' : Load os.profile} {s s' : State}
    (entry : Entered (machine os) l s)
    (agree : agreement (machine os) l l' s s') (small : inputCount s ≤ 4)
    (writing : Writing s) :
    compactTrace (key l s) s.cpu.mem.read (inputOrigin s) (inputTaken s) (inputCount s-1) (copyLen s) =
      compactTrace (key l' s') s'.cpu.mem.read (inputOrigin s') (inputTaken s') (inputCount s'-1) (copyLen s') := by
  have pub := publicInput agree
  have model := publicDecode pub small
  have keyEq : key l s = key l' s' := agree.1
  have lengthEq : copyLen s = copyLen s' := by unfold copyLen; rw [model.2.2, pub.taken]
  obtain ⟨pos, _, room, _⟩ := compactParams small writing
  let k := key l s
  let n := inputCount s-1
  let take := inputTaken s
  let origin := inputOrigin s
  let len := copyLen s
  let a := compactIntermediate k s.cpu.mem.read origin take len
  let b := compactIntermediate k s'.cpu.mem.read origin take len
  have geom : Geometry os.profile (linkedImage os.profile) k := entry.2.1
  have count : inputCount s = n+1 := by unfold n; omega
  have nBound : n < 4 := by omega
  have lenCap : len ≤ capacity := by unfold len; omega
  have countEq : word s.cpu.mem.read (offset k.space countOffset) =
      word s'.cpu.mem.read (offset k.space countOffset) := agree.2.2.2.1
  have a0 : word a (offset k.space countOffset) = word s.cpu.mem.read (offset k.space countOffset) :=
    middleCount (os := os) geom _ _ _ _ lenCap
  have b0 : word b (offset k.space countOffset) = word s'.cpu.mem.read (offset k.space countOffset) :=
    middleCount (os := os) geom _ _ _ _ lenCap
  have rawCount : word s.cpu.mem.read (offset k.space countOffset) = BitVec.ofNat 64 (n+1) := by
    rw [← count]
    change word s.cpu.mem.read (offset k.space countOffset) =
      BitVec.ofNat 64 (word s.cpu.mem.read (offset k.space countOffset)).toNat
    rw [BitVec.ofNat_toNat]
    rfl
  have countA := a0.trans rawCount
  have countB := b0.trans (countEq.symm.trans rawCount)
  have a1 : word a (offset (slotAt k.space 0) 8) = word s.cpu.mem.read (offset (slotAt k.space 0) 8) :=
    middleSlot (os := os) geom _ _ _ _ lenCap 0 8 (by decide) (.inr rfl)
  have b1 : word b (offset (slotAt k.space 0) 8) = word s'.cpu.mem.read (offset (slotAt k.space 0) 8) :=
    middleSlot (os := os) geom _ _ _ _ lenCap 0 8 (by decide) (.inr rfl)
  have last := a1.trans ((wordsPublic (pub.ranges 0 (by decide) pos)).2.trans b1.symm)
  simp only [← keyEq, ← pub.taken, ← pub.origin, ← pub.count, ← lengthEq]
  have h := rewritePublic k geom.spaceValid take n nBound a b countA countB last
  exact congrArg (fun tail => publishTrace k.entry k.space ++ prepTrace k.entry ++
    copyTrace k.entry (offset k.block take.toNat) k.block 0 len ++ tail) h

theorem checkedTracePublic {os : OS} {l l' : Load os.profile} {s s' : State}
    (entry : Entered (machine os) l s)
    (agree : agreement (machine os) l l' s s') (small : inputCount s ≤ 4) :
    checkedTrace l s = checkedTrace l' s' := by
  have keyEq : key l s = key l' s' := agree.1
  have decoded := publicDecode (publicInput agree) small
  have code := publicStatus decoded
  have site : validationSite (inputState s) = validationSite (inputState s') := by
    unfold validationSite
    rw [code, decoded.2.1]
  have path : returnPath s = returnPath s' := by unfold returnPath; rw [code]
  simp only [checkedTrace, validationPublic agree small, path]
  by_cases go : validationSite (inputState s) = 175
  · have go' := site.symm.trans go
    rw [if_pos go, if_pos go', compactPublic entry agree small (compactSite s go), keyEq]
  · rw [if_neg go, if_neg (site ▸ go), keyEq]

end Quic.CrxCompact.X86_64
