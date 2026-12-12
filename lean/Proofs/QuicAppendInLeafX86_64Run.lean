import Proofs.QuicAppendInLeafX86_64Loop

namespace Quic.AppendIn.Leaf.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

private theorem checksFrame (base : Val) (s : Cpu) : CoreFrame s (afterChecks base s) := by
  unfold afterChecks
  split <;> exact ⟨rfl,rfl⟩

private theorem unchangedCheck (base : Val) (s : Cpu) :
    (afterChecks base s).ms = s.ms ∧ (afterChecks base s).mem = s.mem ∧
    (afterChecks base s).regs.rdi = s.regs.rdi ∧ (afterChecks base s).regs.rsi = s.regs.rsi ∧
    (afterChecks base s).regs.rax = usedWord s ∧ (afterChecks base s).regs.rcx = countWord s ∧
    (afterChecks base s).regs.rsp = s.regs.rsp := by
  unfold afterChecks
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem codeLength (os : OS) : imageLength os.profile = 68 := by cases os <;> rfl

theorem notResume (loaded : Loaded os l s) (i : Nat) (hi : i < 68) :
    atOffset l.actualEntry i ≠ continuation l := by
  intro same
  apply loaded.geometry.resume
  change (codeRegion os.profile (key l s)).Contains (continuation l)
  rw [← same]
  apply inside_offset (loaded.geometry.validReads _ (by simp [readLoans]))
  rwa [codeRegion, codeLength]

theorem validCode (loaded : Loaded os l s) : (codeRegion os.profile (key l s)).Valid :=
  loaded.geometry.validReads _ (by simp [readLoans])

private theorem writeOther (m : Mem) (p q v : Val) (n : Nat)
    (apart : ∀ i < n, q ≠ atOffset p i) : (m.writeN p v n).read q = m.read q := by
  induction n generalizing m p v with
  | zero => rfl
  | succ n ih =>
    unfold Mem.writeN
    rw [ih]
    · apply Mem.read_write_ne
      simpa [atOffset] using apart 0 (by omega)
    · intro i hi
      have addr : atOffset (p + 1) i = atOffset p (i+1) := by
        simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm 1#64]
      rw [addr]
      exact apart (i+1) (by omega)

private theorem wordOther (m : Mem) (p q v : Val)
    (apart : ∀ i < 8, q ≠ atOffset p i) : (m.writeSize .q p v).read q = m.read q :=
  writeOther m p q v 8 apart

private theorem joinByte (n : Nat) (small : n < 8) (v : BitVec 64) :
    (((v >>> (8 : Nat)) <<< (64 - 8*n)) >>> (64 - 8*n)) <<< (8 : Nat) |||
      (v.setWidth 8).setWidth 64 = (v <<< (64 - 8*(n+1))) >>> (64 - 8*(n+1)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_setWidth, hi, Bool.true_and]
  by_cases low : i < 8
  · simp [low, show 64 - 8*(n+1) + i < 64 by omega]
  · have cut : 64 - 8*n + (i - 8) = 64 - 8*(n+1) + i := by omega
    have left : ¬ 64 - 8*n + (i-8) < 64 - 8*n := by omega
    have right : ¬ 64 - 8*(n+1) + i < 64 - 8*(n+1) := by omega
    have idx : 8 + (64 - 8*n + (i-8) - (64 - 8*n)) = i := by omega
    rw [cut] at left idx
    simp only [low, left, right, idx, Nat.add_sub_cancel_left, cut, decide_false, decide_true,
      Bool.not_false, Bool.and_true, Bool.true_and, Bool.false_and, Bool.or_false]

private theorem writeReadShift (n : Nat) (m : Mem) (a : Val) (v : BitVec 64)
    (count : n ≤ 8) :
    (m.writeN a v n).readN a n = (v <<< (64 - 8*n)) >>> (64 - 8*n) := by
  induction n generalizing m a v with
  | zero =>
    simp only [Mem.readN, Nat.mul_zero, Nat.sub_zero]
    simp
  | succ n ih =>
    have apart (i : Nat) (hi : i < n) : a ≠ atOffset (a + 1) i := by
      intro same
      unfold atOffset at same
      have zero : 1#64 + BitVec.ofNat 64 i = 0 := by bv_omega
      have nat := congrArg BitVec.toNat zero
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.reducePow, Nat.reduceMod] at nat
      rw [Nat.mod_eq_of_lt (show i < 18446744073709551616 by omega),
        Nat.mod_eq_of_lt (show 1+i < 18446744073709551616 by omega)] at nat
      change 1 + i = 0 at nat
      omega
    have byte : ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a = v.setWidth 8 := by
      rw [writeOther _ _ _ _ _ apart]
      simp [Mem.read, Mem.write]
    change ((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).readN (a+1) n <<< (8 : Nat) |||
      (((m.write a (v.setWidth 8)).writeN (a+1) (v >>> (8 : Nat)) n).read a).setWidth 64 = _
    rw [ih _ _ _ (by omega), byte]
    exact joinByte n (by omega) v

private theorem wordRoundtrip (m : Mem) (a v : Val) : (m.writeSize .q a v).readSize .q a = v := by
  simpa [Mem.writeSize, Mem.readSize, Size.bytes] using writeReadShift 8 m a v (by decide)

def trace (k : Public) : List Access :=
  let base := k.entry
  let headers := [readAt base 0 3 k.state 8, readAt base 3 3 k.length 8, plain base 6 6, plain base 12 3]
  let bad := [plain base 62 5, readAt base 67 1 k.sp 8]
  if capacity < k.used then
    headers ++ [plain base 15 2] ++ bad
  else
    let checks := [plain base 15 2, plain base 17 3, plain base 20 2]
    if capacity - k.used < k.count then headers ++ checks ++ bad
    else headers ++ checks ++ [plain base 22 4, plain base 26 5, plain base 31 3, plain base 34 2] ++
      loopTrace base k.src (dst k) k.count ++
      [writeAt base 56 3 k.state 8, plain base 59 2, readAt base 61 1 k.sp 8]

structure RunResult (k : Public) (s t : State) : Prop where
  bounds : fits k.used k.count → t.cpu.regs.rax = 0 ∧
    t.cpu.mem.readSize .q k.state = BitVec.ofNat 64 (k.used + k.count) ∧
    ∀ i < k.count, t.cpu.mem.read (atOffset (dst k) i) = s.cpu.mem.read (atOffset k.src i)
  reject : ¬ fits k.used k.count → t.cpu.regs.rax = 1 ∧ t.cpu.mem = s.cpu.mem
  other : ∀ a, ¬ (countRegion k).Contains a → ¬ (destination k).Contains a → t.cpu.mem.read a = s.cpu.mem.read a
  core : CoreFrame s.cpu t.cpu
  metadata : {t with cpu := s.cpu} = s
  pc : t.cpu.rip = k.resume
  live : t.cpu.ms = none
  stack : t.cpu.regs.rsp = atOffset k.sp 8

theorem run (loaded : Loaded os l s) :
    ∃ t, Steps l.actualEntry (continuation l) s (trace (key l s)) t ∧ RunResult (key l s) s t := by
  let k := key l s
  let base := l.actualEntry
  let resume := continuation l
  let a : State := {s with cpu := afterChecks base s.cpu}
  have away := notResume loaded
  have entry : s.cpu.rip = atOffset base 0 := by simpa [atOffset] using loaded.pc
  have head := readHeaders entry away loaded.image loaded.live
  have checks := checkCapacity s away loaded.image loaded.live (loaded.canonicalCode 62 (by decide))
  have prelim := head.join checks
  rcases unchangedCheck base s.cpu with ⟨aLive,aMem,aArg,aSrc,aUsed,aCount,aStack⟩
  have framea := checksFrame base s.cpu
  have alink : a.cpu.mem.readSize .q a.cpu.regs.rsp = resume := by
    change (afterChecks base s.cpu).mem.readSize .q (afterChecks base s.cpu).regs.rsp = _
    rw [aMem, aStack]
    exact loaded.link
  have imgA : Image base a := by
    intro i hi
    exact ⟨by rw [show a.cpu.mem = s.cpu.mem from aMem]; exact (loaded.image i hi).1, (loaded.image i hi).2⟩
  have alive : a.cpu.ms = none := aLive.trans loaded.live
  have used : (usedWord s.cpu).toNat = k.used := rfl
  have count : (countWord s.cpu).toNat = k.count := rfl
  have first : 7440#64 < usedWord s.cpu ↔ capacity < k.used := by
    rw [BitVec.lt_def, used]; rfl
  have second (h : k.used ≤ capacity) :
      7440#64 - usedWord s.cpu < countWord s.cpu ↔ capacity - k.used < k.count := by
    rw [BitVec.lt_def, count, BitVec.toNat_sub]
    change (2^64 - k.used + 7440) % 2^64 < k.count ↔ _
    have vv : (2^64 - k.used + 7440) % 2^64 = capacity - k.used := by
      change k.used ≤ 7440 at h
      change _ = 7440 - k.used
      omega
    rw [vv]
  have reject (bad : ¬ fits k.used k.count) (pc : a.cpu.rip = atOffset base 62) :
      ∃ t, Steps base resume a [plain base 62 5, readAt base 67 1 k.sp 8] t ∧ RunResult k s t := by
    let t : State := {a with cpu := retired resume (rejected base a.cpu)}
    have execution := rejectTail a pc away imgA alive loaded.returnCanonical alink
    rw [show a.cpu.regs.rsp = k.sp from aStack] at execution
    exact ⟨t, execution, fun ok => (bad ok).elim, fun _ => ⟨rfl,aMem⟩,
      fun addr _ _ => congrArg (fun m : Mem => m.read addr) aMem,
      framea.trans ⟨rfl,rfl⟩, rfl, rfl, alive, congrArg (fun x => atOffset x 8) aStack⟩
  by_cases badUsed : capacity < k.used
  · have bad := first.mpr badUsed
    have pc : a.cpu.rip = atOffset base 62 := by simp [a, afterChecks, if_pos bad]
    obtain ⟨t, ret, outcome⟩ := reject (fun ok => (Nat.not_le_of_lt badUsed) ok.1) pc
    refine ⟨t, ?_, outcome⟩
    simpa [trace, headersTrace, checksTrace, if_pos badUsed, if_pos bad, a, base, resume, k,
      List.append_assoc] using prelim.appendTo ret
  · have roomUsed : k.used ≤ capacity := by omega
    have b₁ : ¬ 7440#64 < usedWord s.cpu := fun bad => badUsed (first.mp bad)
    by_cases badCount : capacity - k.used < k.count
    · have b₂ := (second roomUsed).mpr badCount
      have pc : a.cpu.rip = atOffset base 62 := by simp [a, afterChecks, if_neg b₁, if_pos b₂]
      obtain ⟨t, ret, outcome⟩ := reject (fun ok => (Nat.not_le_of_lt badCount) ok.2) pc
      refine ⟨t, ?_, outcome⟩
      simpa [trace, headersTrace, checksTrace, if_neg badUsed, if_pos badCount, if_neg b₁,
        a, base, resume, k, List.append_assoc] using prelim.appendTo ret
    · have room : fits k.used k.count := ⟨roomUsed, by omega⟩
      have exactly := capacity_sum room
      have b₂ : ¬ 7440#64 - usedWord s.cpu < countWord s.cpu := fun bad => badCount ((second roomUsed).mp bad)
      have pc : a.cpu.rip = atOffset base 22 := by simp [a, afterChecks, if_neg b₁, if_neg b₂]
      let b : State := {a with cpu := afterSetup base a.cpu}
      have init := setupStep a pc away imgA alive (loaded.canonicalCode 56 (by decide))
      have bf := framea.trans (show CoreFrame a.cpu b.cpu from ⟨rfl,rfl⟩)
      have bMem : b.cpu.mem = s.cpu.mem := aMem
      have bStatus : b.cpu.ms = none := alive
      have bArg : b.cpu.regs.rdi = k.state := aArg
      have bSrc : b.cpu.regs.rsi = k.src := aSrc
      have bCount : b.cpu.regs.rcx = countWord s.cpu := aCount
      have bStack : b.cpu.regs.rsp = k.sp := aStack
      have bDst : b.cpu.regs.r10 = dst k := by
        change (afterChecks base s.cpu).regs.rdi + (afterChecks base s.cpu).regs.rax + 8 = _
        rw [aArg, aUsed]
        change k.state + usedWord s.cpu + 8 = atOffset k.state (8 + k.used)
        rw [atOffset, BitVec.ofNat_add, ← used, BitVec.ofNat_toNat]
        rw [BitVec.setWidth_eq]
        ac_rfl
      have bTotal : b.cpu.regs.r9 = BitVec.ofNat 64 (k.used + k.count) := by
        change (afterChecks base s.cpu).regs.rax + (afterChecks base s.cpu).regs.rcx = _
        rw [aUsed,aCount,BitVec.ofNat_add, ← used, ← count]
        simp
      have bPC : b.cpu.rip = atOffset base (if k.count = 0 then 56 else 36) := by
        change atOffset base (if (afterChecks base s.cpu).regs.rcx = 0 then 56 else 36) = _
        rw [aCount]
        have eq : countWord s.cpu = 0 ↔ k.count = 0 := by
          rw [← count]
          constructor
          · intro h; rw [h]; rfl
          · intro h; exact BitVec.eq_of_toNat_eq h
        simp only [eq]
      have geometry : Geometry os.profile k := loaded.geometry
      have stateValid := geometry.validState
      have codeApart : ∀ i < 8 + capacity, ∀ j < 68, atOffset k.state i ≠ atOffset k.entry j := by
        intro i hi j hj eq
        have stateInside : (stateRegion k).Contains (atOffset k.state i) :=
          inside_offset stateValid hi
        have codeInside : (codeRegion os.profile k).Contains (atOffset k.entry j) := by
          apply inside_offset (validCode loaded)
          rw [codeRegion, codeLength]
          exact hj
        exact geometry.separate _ (by simp [readLoans]) _ stateInside (eq.symm ▸ codeInside)
      have loan : CopyLoan base k.count b := by
        refine ⟨(congrArg BitVec.toNat bCount).trans count, bPC, imgA, bStatus, ?_, ?_, ?_⟩
        · intro i hi j hj same
          rw [bSrc,bDst] at same
          have rs : (sourceRegion k).Contains (atOffset k.src i) :=
            inside_offset (geometry.validReads _ (by simp [readLoans])) (Nat.lt_of_lt_of_le hi loaded.geometry.sourceExtent)
          have ws := destination_inside stateValid room hj
          exact geometry.separate _ (by simp [readLoans]) _ ws (same ▸ rs)
        · intro i hi j hj
          rw [bDst, at_dst]
          exact codeApart _ (by omega) _ hj
        · intro i hi j hj same
          rw [bDst, at_dst, at_dst] at same
          have eq := offset_unique stateValid (show 8+k.used+i < 8+capacity by omega)
            (show 8+k.used+j < 8+capacity by omega) same
          omega
      obtain ⟨c, copy, copied⟩ := copyLoop (loaded.canonicalCode 36 (by decide)) away loan
      have addr : c.cpu.regs.rdi = k.state := copied.transcript.trans bArg
      have total : c.cpu.regs.r9 = BitVec.ofNat 64 (k.used + k.count) := copied.total.trans bTotal
      let d : State := {c with cpu := published base c.cpu}
      have publication := publishStep c copied.pc (away 56 (by decide)) copied.image copied.live
      have imageD : Image base d := by
        intro j hj
        have seen := copied.image j hj
        refine ⟨?_, seen.2⟩
        change (c.cpu.mem.writeSize .q c.cpu.regs.rdi c.cpu.regs.r9).read _ = _
        rw [addr, wordOther c.cpu.mem k.state (atOffset base j) c.cpu.regs.r9
          (fun i hi => (codeApart i (by omega) j hj).symm)]
        exact seen.1
      have df := (bf.trans copied.core).trans (show CoreFrame c.cpu d.cpu from ⟨rfl,rfl⟩)
      have stackD : d.cpu.regs.rsp = k.sp := copied.stack.trans bStack
      have stackApart : ∀ i < 8, ∀ a, (stateRegion k).Contains a → atOffset k.sp i ≠ a := by
        intro i hi a ha eq
        have inside : (stackRegion os.profile k).Contains (atOffset k.sp i) := by
          apply inside_offset (geometry.validReads _ (by simp [readLoans]))
          have size : (stackRegion os.profile k).size = 8 := by cases os <;> rfl
          omega
        exact geometry.separate (stackRegion os.profile k) (by simp [readLoans]) _ ha (eq ▸ inside)
      have linkD : d.cpu.mem.readSize .q d.cpu.regs.rsp = resume := by
        rw [stackD, show resume = s.cpu.mem.readSize .q k.sp from loaded.link.symm]
        apply Mem.readN_congr
        intro i hi
        change i < 8 at hi
        change (c.cpu.mem.writeSize .q c.cpu.regs.rdi c.cpu.regs.r9).read (atOffset k.sp i) = _
        rw [addr, wordOther c.cpu.mem k.state (atOffset k.sp i) c.cpu.regs.r9
          (fun j hj => stackApart i hi _ (inside_offset stateValid (show j < 8+capacity by omega)))]
        rw [copied.unchanged _ (fun j hj => ?_), bMem]
        · rfl
        · rw [bDst]
          exact stackApart i hi _ (destination_inside stateValid room hj)
      let t : State := {d with cpu := retired resume (cleared base d.cpu)}
      have ret := successTail d rfl away imageD copied.live loaded.returnCanonical linkD
      have combined := (((prelim.join init).join copy).join publication).appendTo ret
      refine ⟨t, ?_, ?_⟩
      · rw [bSrc,bDst,addr,stackD] at combined
        simpa [trace, k, headersTrace, checksTrace, if_neg badUsed, if_neg badCount,
          if_neg b₁, a, b, d, t, base, resume, List.append_assoc] using combined
      · have noHeader (i : Nat) (hi : i < 8) (ix : Nat) (hx : ix < k.count) :
            atOffset (dst k) ix ≠ atOffset k.state i := by
          rw [at_dst]
          intro eq
          have bad := offset_unique stateValid (show 8+k.used+ix < 8+capacity by omega)
            (show i < 8+capacity by omega) eq
          omega
        refine ⟨?_, fun h => (h room).elim, ?_, df.trans ⟨rfl,rfl⟩, (congrArg (fun u : State => {u with cpu := s.cpu}) copied.metadata), rfl, copied.live, congrArg (fun x => atOffset x 8) stackD⟩
        · intro _
          refine ⟨rfl, ?_, ?_⟩
          · change (c.cpu.mem.writeSize .q (c.cpu.regs.rdi) (c.cpu.regs.r9)).readSize .q k.state = _
            rw [addr, total, wordRoundtrip]
          · intro i hi
            change (c.cpu.mem.writeSize .q (c.cpu.regs.rdi) (c.cpu.regs.r9)).read _ = _
            rw [addr, wordOther _ _ _ _ (fun j hj => noHeader j hj i hi)]
            have fact := copied.copied i hi
            rw [bDst,bSrc,bMem] at fact
            exact fact
        · intro address nh nd
          change (c.cpu.mem.writeSize .q (c.cpu.regs.rdi) (c.cpu.regs.r9)).read address = _
          rw [addr, wordOther _ _ _ _ (fun i hi => ?_)]
          · rw [copied.unchanged _ (fun i hi => ?_), bMem]
            rw [bDst]
            intro same
            apply nd
            rw [same]
            change i < k.count at hi
            exact inside_offset (dst_valid stateValid room (Nat.zero_lt_of_lt hi)) hi
          · intro same
            apply nh
            rw [same]
            apply inside_offset _ hi
            change k.state.toNat + 8 ≤ 2^64
            change k.state.toNat + (8 + capacity) ≤ 2^64 at stateValid
            omega

end Quic.AppendIn.Leaf.X86_64
