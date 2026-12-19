import Proofs.QuicTlsAppendARM64Loop
import Proofs.QuicTlsAppendBaseline
import Std.Tactic.BVDecide

namespace Quic.TlsAppend.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

private theorem framePC (s : CPU) (pc : Word) : CoreFrame s (s.setPC pc) :=
  ⟨fun _ _ => rfl, by cases s; rfl⟩

private theorem frameMem (s : CPU) (m : Memory) : CoreFrame s (s.setMem m) :=
  ⟨fun _ _ => rfl, by cases s; rfl⟩

private theorem framePS (s : CPU) (p : PState) : CoreFrame s (s.setPState p) :=
  ⟨fun _ _ => rfl, by cases s; rfl⟩

private theorem frameReg (s : CPU) (r : BitVec 5) (v : Word) (h : r.toNat ≤ 7) :
    CoreFrame s (s.writeReg64 (g r) v) := by
  have low : r ≠ 31#5 := by intro eq; subst r; contradiction
  refine ⟨?_, ?_⟩
  · intro q hq
    have different : q ≠ r := by intro eq; subst q; omega
    simp [State.writeReg64, RegFile.read, RegFile.write, low, different]
  · simp only [State.writeReg64]

private theorem headersFrame (base : Word) (s : CPU) : CoreFrame s (afterHeaders base s) := by
  unfold afterHeaders
  exact (frameReg _ 3 _ (by decide)).trans <| (frameReg _ 4 _ (by decide)).trans <|
    (frameReg _ 5 _ (by decide)).trans <| (framePS _ _).trans <| framePC _ _

private theorem checksFrame (base : Word) (s : CPU) : CoreFrame s (afterChecks base s) := by
  unfold afterChecks
  split
  · exact (headersFrame _ _).trans (framePC _ _)
  · exact (headersFrame _ _).trans ((framePS _ _).trans (framePC _ _))

private theorem setupFrame (base : Word) (s : CPU) : CoreFrame s (afterSetup base s) := by
  unfold afterSetup
  exact (frameReg _ 6 _ (by decide)).trans <| (frameReg _ 5 _ (by decide)).trans <| framePC _ _

private theorem publishFrame (base : Word) (s : CPU) : CoreFrame s (published base s) := by
  exact (frameMem _ _).trans (framePC _ _)

private theorem returnFrame (resume status : Word) (s : CPU) : CoreFrame s (returned resume status s) :=
  (frameReg _ 0 _ (by decide)).trans (framePC _ _)

private theorem unchangedCheck (base : Word) (s : CPU) :
    (afterChecks base s).status = s.status ∧ (afterChecks base s).mem = s.mem ∧
    reg (afterChecks base s) 0 = reg s 0 ∧ reg (afterChecks base s) 1 = reg s 1 ∧
    reg (afterChecks base s) 3 = usedWord s ∧ reg (afterChecks base s) 4 = countWord s := by
  unfold afterChecks
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem returnLink (h : CoreFrame s t) : reg t 30 = reg s 30 := h.1 30 (by decide)

theorem codeLength (os : OS) : imageLength os.profile = 80 := by cases os <;> rfl

theorem notResume (loaded : Loaded os l s) (i : Nat) (hi : i < 20) :
    site l.actualEntry i ≠ continuation l := by
  intro same
  apply loaded.geometry.resume
  change (codeRegion os.profile (key l s)).Contains (continuation l)
  rw [← same]
  apply inside_offset (loaded.geometry.validReads _ (by simp [readLoans]))
  rw [codeRegion, codeLength]
  change 4*i < 80
  omega

theorem validCode (loaded : Loaded os l s) : (codeRegion os.profile (key l s)).Valid :=
  loaded.geometry.validReads _ (by simp [readLoans])

private theorem addOffset (a : Address) (i j : Nat) :
    atOffset a i + BitVec.ofNat 64 j = atOffset a (i + j) := by
  rw [← offset_add]
  rfl

private theorem wordRoundtrip (m : Memory) (a v : Word) : (m.write64 a v).read64 a = v := by
  simp [Memory.write64, Memory.read64, Memory.write8, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

private theorem wordOther (m : Memory) (p q v : Word)
    (outside : ∀ i < 8, q ≠ atOffset p i) : (m.write64 p v).read8 q = m.read8 q := by
  have h₀ := outside 0 (by decide)
  have h₁ := outside 1 (by decide)
  have h₂ := outside 2 (by decide)
  have h₃ := outside 3 (by decide)
  have h₄ := outside 4 (by decide)
  have h₅ := outside 5 (by decide)
  have h₆ := outside 6 (by decide)
  have h₇ := outside 7 (by decide)
  simp [atOffset] at h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp [Memory.write64, Memory.write8, Memory.read8, h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]

private theorem wordPerm (m : Memory) (p v : Word) : (m.write64 p v).perm = m.perm := by
  funext a
  simp only [Memory.write64, permUnchanged]

def trace (k : Public) : List Access :=
  let base := k.entry
  let headers := [readEvent base 0 k.state 8, readEvent base 1 k.length 8, plain base 2, plain base 3]
  if capacity < k.used then
    headers ++ [plain base 4, plain base 18, plain base 19]
  else if capacity - k.used < k.count then
    headers ++ [plain base 4, plain base 5, plain base 6, plain base 18, plain base 19]
  else
    headers ++ withinTrace base ++ ([7,8,9,10].map (plain base)) ++
      loopTrace base k.src (dst k) k.count ++ [writeEvent base 15 k.state 8, plain base 16, plain base 17]

structure RunResult (k : Public) (s t : CPU) : Prop where
  bounds : fits k.used k.count → reg t 0 = 0 ∧
    t.mem.read64 k.state = BitVec.ofNat 64 (k.used + k.count) ∧
    ∀ i < k.count, t.mem.read8 (atOffset (dst k) i) = s.mem.read8 (atOffset k.src i)
  reject : ¬ fits k.used k.count → reg t 0 = 1 ∧ t.mem = s.mem
  other : ∀ a, ¬ (countRegion k).Contains a → ¬ (destination k).Contains a → t.mem.read8 a = s.mem.read8 a
  core : CoreFrame s t
  permissions : t.mem.perm = s.mem.perm
  readable : ∀ v n, s.mem.canRead v n = true → t.mem.canRead v n = true
  pc : t.pc = k.resume
  live : t.status = .Running

theorem run (loaded : Loaded os l s) :
    ∃ t, Steps l.actualEntry (continuation l) s.cpu (trace (key l s)) t ∧
      RunResult (key l s) s.cpu t := by
  let k := key l s
  let base := l.actualEntry
  let resume := continuation l
  let a := afterChecks base s.cpu
  have away := notResume loaded
  have entry : s.cpu.pc = site base 0 := by simpa [site, atOffset] using loaded.pc
  have head := readHeaders entry away loaded.image loaded.live loaded.countRead loaded.lengthRead
  have checks := checkCapacity away loaded.image loaded.live
  have prelim := head.join checks
  have af := unchangedCheck base s.cpu
  have framea := checksFrame base s.cpu
  have alink : reg a 30 = resume := (returnLink framea).trans loaded.link
  have imgA : Image base a.mem := by rw [af.2.1]; exact loaded.image
  have alive : a.status = .Running := af.1.trans loaded.live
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
  by_cases badUsed : capacity < k.used
  · have bad := first.mpr badUsed
    have aPC : a.pc = site base 18 := by simp [a, afterChecks, if_pos bad, State.setPC]
    let t := returned resume 1 a
    have rejected := finish true aPC away imgA alive alink
    have combined := prelim.appendTo rejected
    refine ⟨t, ?_, ?_⟩
    · simpa [trace, k, headersTrace, checksTrace, if_pos badUsed, if_pos bad, a, base, resume] using combined
    · refine ⟨?_, fun _ => ⟨rfl,af.2.1⟩, ?_, framea.trans (returnFrame _ _ _),
        congrArg Memory.perm af.2.1, (by change ∀ v n, _ → a.mem.canRead v n = true; rw [af.2.1]; exact fun _ _ h => h), rfl, alive⟩
      · intro room
        exact ((Nat.not_le_of_lt badUsed) room.1).elim
      · intro addr _ _
        exact congrArg (fun m : Memory => m.read8 addr) af.2.1
  · have roomUsed : k.used ≤ capacity := by omega
    have b₁ : ¬ 7440#64 < usedWord s.cpu := fun bad => badUsed (first.mp bad)
    by_cases badCount : capacity - k.used < k.count
    · have b₂ := (second roomUsed).mpr badCount
      have aPC : a.pc = site base 18 := by simp [a, afterChecks, if_neg b₁, if_pos b₂, State.setPC]
      let t := returned resume 1 a
      have rejected := finish true aPC away imgA alive alink
      have combined := prelim.appendTo rejected
      refine ⟨t, ?_, ?_⟩
      · simpa [trace, k, headersTrace, checksTrace, if_neg badUsed, if_pos badCount,
          if_neg b₁, withinTrace, a, base, resume] using combined
      · refine ⟨?_, fun _ => ⟨rfl,af.2.1⟩, ?_, framea.trans (returnFrame _ _ _),
          congrArg Memory.perm af.2.1, (by change ∀ v n, _ → a.mem.canRead v n = true; rw [af.2.1]; exact fun _ _ h => h), rfl, alive⟩
        · intro room
          exact ((Nat.not_le_of_lt badCount) room.2).elim
        · intro addr _ _
          exact congrArg (fun m : Memory => m.read8 addr) af.2.1
    · have room : fits k.used k.count := ⟨roomUsed, by omega⟩
      have exactly := capacity_sum room
      have b₂ : ¬ 7440#64 - usedWord s.cpu < countWord s.cpu := fun bad => badCount ((second roomUsed).mp bad)
      have aPC : a.pc = site base 7 := by simp [a, afterChecks, if_neg b₁, if_neg b₂, State.setPC]
      let b := afterSetup base a
      have init := setupCursor aPC away imgA alive
      have bf := framea.trans (setupFrame base a)
      have bMem : b.mem = s.cpu.mem := af.2.1
      have bStatus : b.status = .Running := alive
      have bArg : reg b 0 = k.state := af.2.2.1
      have bSrc : reg b 1 = k.src := af.2.2.2.1
      have bCount : reg b 4 = countWord s.cpu := af.2.2.2.2.2
      have bDst : reg b 5 = dst k := by
        change atOffset (reg a 0) 8 + reg a 3 = _
        have uEq : usedWord s.cpu = BitVec.ofNat 64 k.used := by rw [← used]; simp
        rw [af.2.2.1, af.2.2.2.2.1, uEq, addOffset]
        rfl
      have bTotal : reg b 6 = BitVec.ofNat 64 (k.used + k.count) := by
        change reg a 3 + reg a 4 = _
        rw [af.2.2.2.2.1, af.2.2.2.2.2, BitVec.ofNat_add, ← used, ← count]
        simp
      have bPC : b.pc = site base (if k.count = 0 then 15 else 11) := by
        change site base (if reg a 4 = 0 then 15 else 11) = _
        rw [af.2.2.2.2.2]
        have eq : countWord s.cpu = 0 ↔ k.count = 0 := by
          rw [← count]
          constructor
          · intro h; rw [h]; rfl
          · intro h; exact BitVec.eq_of_toNat_eq h
        simp only [eq]
      have geometry : Geometry os.profile k := loaded.geometry
      have stateValid := geometry.validState
      have codeApart : ∀ i < 8 + capacity, ∀ j < 80, atOffset k.state i ≠ atOffset k.entry j := by
        intro i hi j hj eq
        have stateInside : (stateRegion k).Contains (atOffset k.state i) :=
          inside_offset stateValid hi
        have codeInside : (codeRegion os.profile k).Contains (atOffset k.entry j) := by
          apply inside_offset (validCode loaded)
          rw [codeRegion, codeLength]
          exact hj
        exact geometry.separate _ (by simp [readLoans]) _ stateInside (eq.symm ▸ codeInside)
      have loan : CopyLoan base k.count b := by
        refine ⟨congrArg BitVec.toNat bCount, bPC, imgA, bStatus, ?_, ?_, ?_, ?_, ?_⟩
        · intro i hi
          rw [bMem,bSrc]
          exact loaded.sourceRead i (Nat.lt_of_lt_of_le hi loaded.geometry.sourceExtent)
        · intro i hi
          rw [bMem,bDst,at_dst]
          simpa only [Nat.add_assoc] using loaded.stateWrite (k.used + i) (by omega)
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
      obtain ⟨c, copy, copied⟩ := copyLoop away loan
      have addr : reg c 0 = k.state := copied.transcript.trans bArg
      have total : reg c 6 = BitVec.ofNat 64 (k.used + k.count) := copied.total.trans bTotal
      have writable : c.mem.canWrite (reg c 0) 8 = true := by
        rw [writePermUnchanged copied.permissions, bMem, addr]
        exact loaded.countWrite
      let d := published base c
      have publication := publishCount copied.pc away copied.image copied.live writable
      have dp : d.mem.perm = s.cpu.mem.perm :=
        (wordPerm c.mem (reg c 0) (reg c 6)).trans (copied.permissions.trans (congrArg Memory.perm bMem))
      have imageD : Image base d.mem := preserveImage64 copied.image
        (by rw [addr]; intro i hi j hj; exact codeApart i (by omega) j hj) _
      have df := (bf.trans copied.core).trans (publishFrame base c)
      have linkD := (returnLink df).trans loaded.link
      let t := returned resume 0 d
      have ret := finish false rfl away imageD copied.live linkD
      have combined := (((prelim.join init).join copy).join publication).appendTo ret
      refine ⟨t, ?_, ?_⟩
      · rw [bSrc,bDst,addr] at combined
        simpa [trace, k, headersTrace, checksTrace, if_neg badUsed, if_neg badCount,
          if_neg b₁, a, b, d, t, base, resume, List.append_assoc] using combined
      · have noHeader (i : Nat) (hi : i < 8) (ix : Nat) (hx : ix < k.count) :
            atOffset (dst k) ix ≠ atOffset k.state i := by
          rw [at_dst]
          intro eq
          have bad := offset_unique stateValid (show 8+k.used+ix < 8+capacity by omega)
            (show i < 8+capacity by omega) eq
          omega
        refine ⟨?_, fun h => (h room).elim, ?_, df.trans (returnFrame _ _ _), dp, ?_, rfl, copied.live⟩
        · intro _
          refine ⟨rfl, ?_, ?_⟩
          · change (c.mem.write64 (reg c 0) (reg c 6)).read64 k.state = _
            rw [addr, total, wordRoundtrip]
          · intro i hi
            change (c.mem.write64 (reg c 0) (reg c 6)).read8 _ = _
            rw [addr, wordOther _ _ _ _ (fun j hj => noHeader j hj i hi)]
            have fact := copied.copied i hi
            rw [bDst,bSrc,bMem] at fact
            exact fact
        · intro address nh nd
          change (c.mem.write64 (reg c 0) (reg c 6)).read8 address = _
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
        · intro v w hv
          change (c.mem.write64 (reg c 0) (reg c 6)).canRead v w = true
          unfold Memory.write64
          repeat' apply readPermPreserved
          apply copied.readable
          rw [bMem];exact hv

end Quic.TlsAppend.ARM64
