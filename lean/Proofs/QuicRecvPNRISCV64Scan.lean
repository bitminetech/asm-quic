import Proofs.QuicRecvPNRISCV64Ranges

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

theorem BodyPrepared.branch {l : Load .linuxRV} {g : Guest} {off dst width : Nat} {s : RAMMachine}
    (p : BodyPrepared l g off s) {taken : Prop} [Decidable taken] :
    BodyPrepared l g (if taken then dst else off + width)
      (afterBranch s (addr l.actualEntry off) (addr l.actualEntry dst) width taken) := by
  refine ⟨afterBranchSite p.site, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | exact afterBranchKnown _ (by decide) (by decide) p.sp
    | exact afterBranchKnown _ (by decide) (by decide) p.space
    | exact afterBranchKnown _ (by decide) (by decide) p.pn
    | exact afterBranchKnown _ (by decide) (by decide) p.ranges
    | exact afterBranchKnown _ (by decide) (by decide) p.count
    | exact afterBranchKnown _ (by decide) (by decide) p.seen
    | intro j active v saved
      rw [afterBranchWord]
      exact p.saved j active v saved
    | intro a outside
      rw [afterBranchByte]
      exact p.outside a outside

theorem BodyPrepared.regular {l : Load .linuxRV} {g : Guest} {off width : Nat} {s : RAMMachine}
    (p : BodyPrepared l g off s) (r : GPR) (value : Address) (move : Transient r.reg)
    (sp : x2.reg ≠ r.reg) (space : x19.reg ≠ r.reg) (pn : x20.reg ≠ r.reg)
    (base : x21.reg ≠ r.reg) (count : x22.reg ≠ r.reg) (seen : x24.reg ≠ r.reg) :
    BodyPrepared l g (off + width) (afterRegister r s (addr l.actualEntry off) width value) :=
  ⟨p.site.afterRegister r value move,
   afterRegisterOther r x2 s _ _ _ _ (by decide) (by decide) sp p.sp,
   afterRegisterOther r x19 s _ _ _ _ (by decide) (by decide) space p.space,
   afterRegisterOther r x20 s _ _ _ _ (by decide) (by decide) pn p.pn,
   afterRegisterOther r x21 s _ _ _ _ (by decide) (by decide) base p.ranges,
   afterRegisterOther r x22 s _ _ _ _ (by decide) (by decide) count p.count,
   afterRegisterOther r x24 s _ _ _ _ (by decide) (by decide) seen p.seen,
   p.saved,p.outside⟩

theorem BodyPrepared.jump {l : Load .linuxRV} {g : Guest} {off dst width : Nat} {s : RAMMachine}
    (p : BodyPrepared l g off s) :
    BodyPrepared l g dst (afterJump s (addr l.actualEntry off) (addr l.actualEntry dst) width) :=
  ⟨afterJumpSite p.site,
    afterJumpKnown _ (by decide) (by decide) p.sp, afterJumpKnown _ (by decide) (by decide) p.space,
    afterJumpKnown _ (by decide) (by decide) p.pn, afterJumpKnown _ (by decide) (by decide) p.ranges,
    afterJumpKnown _ (by decide) (by decide) p.count, afterJumpKnown _ (by decide) (by decide) p.seen,
    p.saved,p.outside⟩

structure ScanHead (l : Load .linuxRV) (g : Guest) (off i : Nat) (s : RAMMachine) : Prop where
  prepared : BodyPrepared l g off s
  index : x23.has s (BitVec.ofNat 64 i)

structure CellHead (l : Load .linuxRV) (g : Guest) (off i : Nat) (s : RAMMachine) : Prop where
  scan : ScanHead l g off i s
  cell : x5.has s (slot g i)
  lo : x6.has s (lowerWord g i)
  hi : x7.has s (upperWord g i)

theorem ScanHead.branch {l : Load .linuxRV} {g : Guest} {off dst width index : Nat} {s : RAMMachine}
    (head : ScanHead l g off index s) {taken : Prop} [Decidable taken] :
    ScanHead l g (if taken then dst else off + width) index
      (afterBranch s (addr l.actualEntry off) (addr l.actualEntry dst) width taken) :=
  ⟨head.prepared.branch, afterBranchKnown x23 (by decide) (by decide) head.index⟩

theorem CellHead.branch {l : Load .linuxRV} {g : Guest} {off dst width index : Nat} {s : RAMMachine}
    (head : CellHead l g off index s) {taken : Prop} [Decidable taken] :
    CellHead l g (if taken then dst else off + width) index
      (afterBranch s (addr l.actualEntry off) (addr l.actualEntry dst) width taken) :=
  ⟨head.scan.branch, afterBranchKnown x5 (by decide) (by decide) head.cell,
    afterBranchKnown x6 (by decide) (by decide) head.lo, afterBranchKnown x7 (by decide) (by decide) head.hi⟩

theorem immediateJump (base : Address) (off dst : Nat) (imm : BitVec 21)
    (encoding : BitVec.ofNat 64 off + sign_extend imm = BitVec.ofNat 64 dst) :
    addr base off + sign_extend imm = addr base dst := by
  simp only [addr, BitVec.add_assoc, encoding]

theorem immediateBranch (base : Address) (off dst : Nat) (imm : BitVec 13)
    (encoding : BitVec.ofNat 64 off + sign_extend imm = BitVec.ofNat 64 dst) :
    addr base off + sign_extend imm = addr base dst := by
  simp only [addr, BitVec.add_assoc, encoding]

theorem overflowGuard {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) {s : RAMMachine}
    (h : BodyPrepared l g 46 s) (cap : x5.has s 12) :
    ∃ t, Fragment l g s
      ([event (addr l.actualEntry 46) 4] ++
        if 12 < (machineCount g).toNat then [] else [event (addr l.actualEntry 50) 2]) [] t ∧
      (if 12 < (machineCount g).toNat then BodyPrepared l g 182 t else ScanHead l g 52 0 t) := by
  let taken := 12 < (machineCount g).toNat
  let q := afterBranch s (addr l.actualEntry 46) (addr l.actualEntry 182) 4 taken
  have run := branchAt (width := 4) loaded h.site .lt x5.number x22.number 136 12 (machineCount g)
    (x5.stageRead cap (by decide)) (x22.stageRead h.count (by decide)) (addr l.actualEntry 182)
    (immediateBranch l.actualEntry 46 182 136 (by decide))
    (siteAligned loaded .receiver 182 (by decide)) (by decide) rfl
  have head : BodyPrepared l g (if taken then 182 else 50) q := h.branch (dst := 182) (width := 4)
  by_cases big : taken
  · have ready : BodyPrepared l g 182 q := by simpa only [if_pos big] using head
    have reject : 12 < (machineCount g).toNat := big
    rw [if_pos reject, List.append_nil]
    exact ⟨q, run, by simpa only [if_pos reject] using ready⟩
  · have ready : BodyPrepared l g 50 q := by simpa only [if_neg big] using head
    let t := afterRegister x23 q (addr l.actualEntry 50) 2 0
    have init := liAt (width := 2) loaded ready.site x23 0 (by decide) (by decide) rfl
    have legal : ¬ 12 < (machineCount g).toNat := big
    rw [if_neg legal]
    refine ⟨t, run.append init, ?_⟩
    rw [if_neg legal]
    refine ⟨?_, afterRegisterKnown _ _ _ _ _ (by decide)⟩
    exact ready.regular (width := 2) x23 0 (by simp [x23, Transient, ScratchRegister])
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem countGuard {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : ScanHead l g 52 i s) (bound : i ≤ (machineCount g).toNat)
    (legal : (machineCount g).toNat ≤ 12) :
    ∃ t, Fragment l g s [event (addr l.actualEntry 52) 4] [] t ∧
      (if i < (machineCount g).toNat then ScanHead l g 56 i t else ScanHead l g 150 i t) := by
  have idx : (BitVec.ofNat 64 i).toNat = i := by simp [Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  have retire := branchAt (width := 4) loaded head.prepared.site .ge x23.number x22.number 98
    (BitVec.ofNat 64 i) (machineCount g) (x23.stageRead head.index (by decide))
    (x22.stageRead head.prepared.count (by decide)) (addr l.actualEntry 150)
    (immediateBranch l.actualEntry 52 150 98 (by decide))
    (siteAligned loaded .receiver 150 (by decide)) (by decide) rfl
  have next := head.branch (dst := 150) (width := 4)
    (taken := Branch.ge.compare (BitVec.ofNat 64 i) (machineCount g))
  simp only [Branch.compare, idx] at next retire
  refine ⟨_, retire, ?_⟩
  by_cases inside : i < (machineCount g).toNat
  · simpa only [if_pos inside, if_neg (Nat.not_le.mpr inside)] using next
  · simpa only [if_neg inside, if_pos (Nat.le_of_not_gt inside)] using next

theorem slotArithmetic (g : Guest) (i : Nat) (bound : i < 12) :
    ((BitVec.ofNat 64 i) <<< (4 : Nat)) + addr g.layout.space.base 80 = slot g i := by
  have idx : (BitVec.ofNat 64 i).toNat = i := by simp [Nat.mod_eq_of_lt (show i < 2^64 by omega)]
  have shift : ((BitVec.ofNat 64 i) <<< (4 : Nat)) = BitVec.ofNat 64 (16 * i) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, idx, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    congr 1
    omega
  rw [shift]
  unfold slot addr
  simp only [BitVec.ofNat_add]
  bv_omega

def endpointEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  [event (addr l.actualEntry 56) 4, event (addr l.actualEntry 60) 2,
    event (addr l.actualEntry 62) 4 (some (slot g i,8)),
    event (addr l.actualEntry 66) 4 (some (addr (slot g i) 8,8))]

theorem readEndpoints {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : ScanHead l g 56 i s) (bound : i < 12) :
    ∃ t, Fragment l g s (endpointEvents l g i) [] t ∧ CellHead l g 70 i t := by
  let shifted := (BitVec.ofNat 64 i) <<< (4 : Nat)
  let a := afterRegister x5 s (addr l.actualEntry 56) 4 shifted
  have step0 := shiftFourAt (width := 4) loaded head.prepared.site x23 x5 _ head.index
    (by decide) (by decide) (by decide) rfl
  have prepA : BodyPrepared l g 60 a := head.prepared.regular (width := 4) x5 shifted (by simp [x5, Transient, ScratchRegister])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have valA : x5.has a shifted := afterRegisterKnown _ _ _ _ _ (by decide)
  have step1 := addAt (width := 2) loaded prepA.site x5 x21 x5 shifted _ valA prepA.ranges
    (by decide) (by decide) (by decide) (by decide) rfl
  have address : shifted + addr g.layout.space.base 80 = slot g i := slotArithmetic g i bound
  rw [address] at step1
  let b := afterRegister x5 a (addr l.actualEntry 60) 2 (slot g i)
  have prepB : BodyPrepared l g 62 b := prepA.regular (width := 2) x5 (slot g i) (by simp [x5, Transient, ScratchRegister])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have valB : x5.has b (slot g i) := afterRegisterKnown _ _ _ _ _ (by decide)
  have first := loadAt (width := 4) loaded prepB.site x5 x6 0 _ valB (by decide) (by decide) (by decide) rfl
    (slotRead loaded i 0 bound (Or.inl rfl))
  change Fragment l g b [event (addr l.actualEntry 62) 4 (some (addr (slot g i) 0,8))] []
    (afterRegister x6 b (addr l.actualEntry 62) 4 (liveWord g b (addr (slot g i) 0))) at first
  have lo := wordSlotUnchanged loaded prepB.outside i 0 bound (Or.inl rfl)
  rw [lo] at first
  have zeroAddr : addr (slot g i) 0 = slot g i := by simp [addr]
  rw [zeroAddr] at first
  let c := afterRegister x6 b (addr l.actualEntry 62) 4 (lowerWord g i)
  have prepC : BodyPrepared l g 66 c := prepB.regular (width := 4) x6 (lowerWord g i) (by simp [x6, Transient, ScratchRegister])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have valC : x5.has c (slot g i) := afterRegisterOther x6 x5 b _ 4 _ _ (by decide) (by decide) (by decide) valB
  have second := loadAt (width := 4) loaded prepC.site x5 x7 8 _ valC (by decide) (by decide) (by decide) rfl
    (slotRead loaded i 8 bound (Or.inr rfl))
  change Fragment l g c [event (addr l.actualEntry 66) 4 (some (addr (slot g i) 8,8))] []
    (afterRegister x7 c (addr l.actualEntry 66) 4 (liveWord g c (addr (slot g i) 8))) at second
  rw [wordSlotUnchanged loaded prepC.outside i 8 bound (Or.inr rfl)] at second
  let t := afterRegister x7 c (addr l.actualEntry 66) 4 (upperWord g i)
  have prep : BodyPrepared l g 70 t := prepC.regular (width := 4) x7 (upperWord g i) (by simp [x7, Transient, ScratchRegister])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨t, ((step0.append step1).append first).append second, ⟨⟨prep, ?_⟩, ?_, ?_, ?_⟩⟩
  · repeat' apply afterRegisterOther _ _ _ _ _ _ _ (by decide) (by decide) (by decide)
    exact head.index
  · exact afterRegisterOther x7 x5 c _ 4 _ _ (by decide) (by decide) (by decide) valC
  · exact afterRegisterOther x7 x6 c _ 4 _ _ (by decide) (by decide) (by decide)
      (afterRegisterKnown _ _ _ _ _ (by decide))
  · exact afterRegisterKnown _ _ _ _ _ (by decide)

theorem CellHead.regular {l : Load .linuxRV} {g : Guest} {off width i : Nat} {s : RAMMachine}
    (p : CellHead l g off i s) (r : GPR) (value : Address) (move : Transient r.reg)
    (sp : x2.reg ≠ r.reg) (space : x19.reg ≠ r.reg) (pn : x20.reg ≠ r.reg) (base : x21.reg ≠ r.reg)
    (count : x22.reg ≠ r.reg) (seen : x24.reg ≠ r.reg) (index : x23.reg ≠ r.reg)
    (cell : x5.reg ≠ r.reg) (lo : x6.reg ≠ r.reg) (hi : x7.reg ≠ r.reg) :
    CellHead l g (off + width) i (afterRegister r s (addr l.actualEntry off) width value) :=
  ⟨⟨p.scan.prepared.regular r value move sp space pn base count seen,
    afterRegisterOther r x23 s _ _ _ _ (by decide) (by decide) index p.scan.index⟩,
   afterRegisterOther r x5 s _ _ _ _ (by decide) (by decide) cell p.cell,
   afterRegisterOther r x6 s _ _ _ _ (by decide) (by decide) lo p.lo,
   afterRegisterOther r x7 s _ _ _ _ (by decide) (by decide) hi p.hi⟩

def classificationExit (g : Guest) (i : Nat) : Nat :=
  if (upperWord g i).toNat < (machinePacket g).toNat then 132
  else if (lowerWord g i).toNat ≤ (machinePacket g).toNat then 172
  else if machinePacket g ≠ lowerWord g i - 1 then 128
  else 86

def classificationEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : List Access :=
  [event (addr l.actualEntry 70) 4] ++
    if (upperWord g i).toNat < (machinePacket g).toNat then [] else
      [event (addr l.actualEntry 74) 4] ++
        if (lowerWord g i).toNat ≤ (machinePacket g).toNat then [] else
          [event (addr l.actualEntry 78) 4, event (addr l.actualEntry 82) 4]

theorem classifyCell {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : CellHead l g 70 i s) :
    ∃ t, Fragment l g s (classificationEvents l g i) [] t ∧
      CellHead l g (classificationExit g i) i t := by
  let hi := (upperWord g i).toNat < (machinePacket g).toNat
  let a := afterBranch s (addr l.actualEntry 70) (addr l.actualEntry 132) 4 hi
  have step0 := branchAt (width := 4) loaded head.scan.prepared.site .lt x7.number x20.number 62
    (upperWord g i) (machinePacket g) (x7.stageRead head.hi (by decide))
    (x20.stageRead head.scan.prepared.pn (by decide)) (addr l.actualEntry 132)
    (immediateBranch l.actualEntry 70 132 62 (by decide))
    (siteAligned loaded .receiver 132 (by decide)) (by decide) rfl
  have headA : CellHead l g (if hi then 132 else 74) i a := head.branch (width := 4) (dst := 132)
  change Fragment l g s [event (addr l.actualEntry 70) 4] [] a at step0
  by_cases above : (upperWord g i).toNat < (machinePacket g).toNat
  · rw [classificationEvents, classificationExit, if_pos above, if_pos above, List.append_nil]
    exact ⟨a, step0, by simpa only [hi, if_pos above] using headA⟩
  have nextA : CellHead l g 74 i a := by simpa only [hi, if_neg above] using headA
  let within := (lowerWord g i).toNat ≤ (machinePacket g).toNat
  let b := afterBranch a (addr l.actualEntry 74) (addr l.actualEntry 172) 4 within
  have step1 := branchAt (width := 4) loaded nextA.scan.prepared.site .ge x20.number x6.number 98
    (machinePacket g) (lowerWord g i) (x20.stageRead nextA.scan.prepared.pn (by decide))
    (x6.stageRead nextA.lo (by decide)) (addr l.actualEntry 172)
    (immediateBranch l.actualEntry 74 172 98 (by decide))
    (siteAligned loaded .receiver 172 (by decide)) (by decide) rfl
  have headB : CellHead l g (if within then 172 else 78) i b := nextA.branch (width := 4) (dst := 172)
  change Fragment l g a [event (addr l.actualEntry 74) 4] [] b at step1
  by_cases inside : (lowerWord g i).toNat ≤ (machinePacket g).toNat
  · rw [classificationEvents, classificationExit, if_neg above, if_neg above, if_pos inside, if_pos inside, List.append_nil]
    exact ⟨b, step0.append step1, by simpa only [within, if_pos inside] using headB⟩
  have nextB : CellHead l g 78 i b := by simpa only [within, if_neg inside] using headB
  let c := afterRegister x28 b (addr l.actualEntry 78) 4 (lowerWord g i - 1)
  have step2 := addiAt (width := 4) loaded nextB.scan.prepared.site x6 x28 (-1) _ nextB.lo
    (by decide) (by decide) (by decide) rfl
  have eq : lowerWord g i + sign_extend (m := 64) (-1 : BitVec 12) = lowerWord g i - 1 := by
    change lowerWord g i + (-1#64) = lowerWord g i - 1
    bv_omega
  rw [eq] at step2
  have nextC : CellHead l g 82 i c := nextB.regular (width := 4) x28 _ (by simp [x28, Transient])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have pred : x28.has c (lowerWord g i - 1) := afterRegisterKnown _ _ _ _ _ (by decide)
  have step3 := branchAt (width := 4) loaded nextC.scan.prepared.site .ne x20.number x28.number 46
    (machinePacket g) (lowerWord g i - 1) (x20.stageRead nextC.scan.prepared.pn (by decide))
    (x28.stageRead pred (by decide)) (addr l.actualEntry 128)
    (immediateBranch l.actualEntry 82 128 46 (by decide))
    (siteAligned loaded .receiver 128 (by decide)) (by decide) rfl
  have out := nextC.branch (width := 4) (dst := 128) (taken := machinePacket g ≠ lowerWord g i - 1)
  rw [classificationEvents, classificationExit, if_neg above, if_neg above, if_neg inside, if_neg inside]
  exact ⟨_, ((step0.append step1).append step2).append step3, out⟩

theorem advanceScan {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    {i : Nat} {s : RAMMachine} (head : CellHead l g 128 i s) :
    ∃ t, Fragment l g s [event (addr l.actualEntry 128) 2, event (addr l.actualEntry 130) 2] [] t ∧
      ScanHead l g 52 (i + 1) t := by
  let q := afterRegister x23 s (addr l.actualEntry 128) 2 (BitVec.ofNat 64 (i + 1))
  have a := addiAt (width := 2) loaded head.scan.prepared.site x23 x23 1 _ head.scan.index
    (by decide) (by decide) (by decide) rfl
  have eq : BitVec.ofNat 64 i + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (i + 1) := by
    rw [BitVec.ofNat_add]
    rfl
  rw [eq] at a
  have headQ : BodyPrepared l g 130 q := head.scan.prepared.regular (width := 2) x23 _
    (by simp [x23, Transient]) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have b := jumpAt (width := 2) loaded headQ.site (-78) (addr l.actualEntry 52)
    (immediateJump l.actualEntry 130 52 (-78) (by decide))
    (siteAligned loaded .receiver 52 (by decide)) (by decide) rfl
  have qIndex : x23.has q (BitVec.ofNat 64 (i + 1)) := afterRegisterKnown _ _ _ _ _ (by decide)
  exact ⟨_, a.append b, ⟨headQ.jump (dst := 52) (width := 2),
    afterJumpKnown _ (by decide) (by decide) qIndex⟩⟩

end Quic.RecvPN.RISCV64
