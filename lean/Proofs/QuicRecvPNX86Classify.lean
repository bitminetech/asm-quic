import Proofs.QuicRecvPNX86Scan

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 3000000

set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

def compareRegisters (s : Cpu) (left right : GPR) (n : Nat) : Cpu :=
  statusAt s (Flags.sub .q (s.regs.get left) (s.regs.get right) s.flags) n

structure SameInputs (s t : Cpu) : Prop where
  mem : t.mem = s.mem
  live : t.ms = s.ms
  stack : t.regs.rsp = s.regs.rsp
  space : t.regs.r12 = s.regs.r12
  packet : t.regs.r13 = s.regs.r13
  idx : t.regs.rcx = s.regs.rcx
  range : t.regs.r8 = s.regs.r8
  low : t.regs.r9 = s.regs.r9
  high : t.regs.r10 = s.regs.r10

def classifyExit (packet lo hi : Word) : Nat :=
  if hi.toNat < packet.toNat then
    if packet = hi + 1 then 185 else 191
  else if lo.toNat ≤ packet.toNat then 235
  else if packet = lo - 1 then 116 else 169

private def upperEvents (base : Address) : List Access :=
  [instruction base 93 3, instruction base 96 2]

theorem classifyUpper {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (pc : s.rip = addr l.actualEntry 93) (live : s.ms = none)
    (img : HasImage s.mem l.actualEntry Linked.recvX86.bytes) :
    ∃ es t, Fragment l s es [] t ∧ es.length = 2 ∧ SameInputs s t ∧
      t.rip = addr l.actualEntry (if s.regs.r10.toNat < s.regs.r13.toNat then 176 else 98) ∧ es = upperEvents l.actualEntry := by
  let a := compareRegisters s .r10 .r13 3
  let t := nextBlock a l.actualEntry (s.regs.r10.toNat < s.regs.r13.toNat) 176 98
  have f0 : Fragment l s [observe (row ⟨25, by decide⟩) s] [] a :=
    one loaded ⟨25, by decide⟩ img live pc (cmpReg _ _ _ _ live)
  have apc : a.rip = addr l.actualEntry 96 := by
    change addr s.rip 3 = _
    rw [pc, address_add]
  have cond : Cc.eval .b a.flags = decide (s.regs.r10.toNat < s.regs.r13.toNat) :=
    carryBelow _ _ _
  have f1 := branchAt loaded (i := ⟨26, by decide⟩) rfl rfl apc live img cond
    (show addr (addr l.actualEntry 96) 2 + (78 : Word) = addr l.actualEntry 176 by
      change addr (addr (addr l.actualEntry 96) 2) 78 = _
      rw [address_add, address_add])
    (show 96+2 = 98 by decide) (by decide)
  refine ⟨_, t, f0.append f1, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  unfold upperEvents
  observe_word
  rw [pc, apc]
  rfl

private def lowerEvents (base : Address) : List Access :=
  [instruction base 98 3, instruction base 101 6]

theorem classifyLower {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (pc : s.rip = addr l.actualEntry 98) (live : s.ms = none)
    (img : HasImage s.mem l.actualEntry Linked.recvX86.bytes) :
    ∃ es t, Fragment l s es [] t ∧ es.length = 2 ∧ SameInputs s t ∧
      t.rip = addr l.actualEntry (if s.regs.r9.toNat ≤ s.regs.r13.toNat then 235 else 107) ∧ es = lowerEvents l.actualEntry := by
  let a := compareRegisters s .r13 .r9 3
  let t := nextBlock a l.actualEntry (s.regs.r9.toNat ≤ s.regs.r13.toNat) 235 107
  have f0 : Fragment l s [observe (row ⟨27, by decide⟩) s] [] a :=
    one loaded ⟨27, by decide⟩ img live pc (cmpReg _ _ _ _ live)
  have apc : a.rip = addr l.actualEntry 101 := by
    change addr s.rip 3 = _
    rw [pc, address_add]
  have cond : Cc.eval .ae a.flags = decide (s.regs.r9.toNat ≤ s.regs.r13.toNat) :=
    notBelow _ _ _
  have f1 := branchAt loaded (i := ⟨28, by decide⟩) rfl rfl apc live img cond
    (show addr (addr l.actualEntry 101) 6 + (128 : Word) = addr l.actualEntry 235 by
      change addr (addr (addr l.actualEntry 101) 6) 128 = _
      rw [address_add, address_add])
    (show 101+6 = 107 by decide) (by decide)
  refine ⟨_, t, f0.append f1, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  unfold lowerEvents
  observe_word
  rw [pc, apc]
  rfl

private def adjacentLowEvents (base : Address) : List Access :=
  [instruction base 107 4, instruction base 111 3, instruction base 114 2]

theorem classifyAdjacentLow {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (pc : s.rip = addr l.actualEntry 107) (live : s.ms = none)
    (img : HasImage s.mem l.actualEntry Linked.recvX86.bytes) :
    ∃ es t, Fragment l s es [] t ∧ es.length = 3 ∧ SameInputs s t ∧
      t.rip = addr l.actualEntry (if s.regs.r13 = s.regs.r9 - 1 then 116 else 169) ∧ es = adjacentLowEvents l.actualEntry := by
  let a := move s .r11 (s.regs.r9 - 1) 4
  let b := compareRegisters a .r13 .r11 3
  let t := nextBlock b l.actualEntry (s.regs.r13 ≠ s.regs.r9 - 1) 169 116
  have f0 : Fragment l s [observe (row ⟨29, by decide⟩) s] [] a := by
    have eq : step (row ⟨29, by decide⟩) s = a := by
      rw [show row ⟨29, by decide⟩ = ⟨.lea .q .r11 {base := some .r9, disp := (-1)},4⟩ from rfl,
        leaWord _ _ _ _ _ live]
      change move s .r11 (s.regs.r9 + (-1 : Word)) 4 = _
      have x : s.regs.r9 + (-1 : Word) = s.regs.r9 - 1 := by bv_omega
      rw [x]
    exact one loaded ⟨29, by decide⟩ img live pc eq
  have apc : a.rip = addr l.actualEntry 111 := by
    change addr s.rip 4 = _
    rw [pc, address_add]
  have f1 : Fragment l a [observe (row ⟨30, by decide⟩) a] [] b :=
    one loaded ⟨30, by decide⟩ img live apc (cmpReg _ _ _ _ live)
  have bpc : b.rip = addr l.actualEntry 114 := by
    change addr a.rip 3 = _
    rw [apc, address_add]
  have cond : Cc.eval .ne b.flags = decide (s.regs.r13 ≠ s.regs.r9 - 1) := by
    change (!(Flags.sub .q s.regs.r13 (s.regs.r9 - 1) s.flags).zf) = _
    rw [zeroEqual]
    rw [decide_not]
    congr 1
  have f2 := branchAt loaded (i := ⟨31, by decide⟩) rfl rfl bpc live img cond
    (show addr (addr l.actualEntry 114) 2 + (53 : Word) = addr l.actualEntry 169 by
      change addr (addr (addr l.actualEntry 114) 2) 53 = _
      rw [address_add, address_add])
    (show 114+2 = 116 by decide) (by decide)
  refine ⟨_, t, (f0.append f1).append f2, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · by_cases h : s.regs.r13 = s.regs.r9 - 1 <;> simp [t, nextBlock, h]
  · unfold adjacentLowEvents
    observe_word
    rw [pc, apc, bpc]
    rfl

private def adjacentHighEvents (base : Address) : List Access :=
  [instruction base 176 4, instruction base 180 3, instruction base 183 2]

theorem classifyAdjacentHigh {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (pc : s.rip = addr l.actualEntry 176) (live : s.ms = none)
    (img : HasImage s.mem l.actualEntry Linked.recvX86.bytes) :
    ∃ es t, Fragment l s es [] t ∧ es.length = 3 ∧ SameInputs s t ∧
      t.rip = addr l.actualEntry (if s.regs.r13 = s.regs.r10 + 1 then 185 else 191) ∧ es = adjacentHighEvents l.actualEntry := by
  let a := move s .r11 (s.regs.r10 + 1) 4
  let b := compareRegisters a .r13 .r11 3
  let t := nextBlock b l.actualEntry (s.regs.r13 ≠ s.regs.r10 + 1) 191 185
  have f0 : Fragment l s [observe (row ⟨49, by decide⟩) s] [] a :=
    one loaded ⟨49, by decide⟩ img live pc (leaWord _ _ _ _ _ live)
  have apc : a.rip = addr l.actualEntry 180 := by
    change addr s.rip 4 = _
    rw [pc, address_add]
  have f1 : Fragment l a [observe (row ⟨50, by decide⟩) a] [] b :=
    one loaded ⟨50, by decide⟩ img live apc (cmpReg _ _ _ _ live)
  have bpc : b.rip = addr l.actualEntry 183 := by
    change addr a.rip 3 = _
    rw [apc, address_add]
  have cond : Cc.eval .ne b.flags = decide (s.regs.r13 ≠ s.regs.r10 + 1) := by
    change (!(Flags.sub .q s.regs.r13 (s.regs.r10 + 1) s.flags).zf) = _
    rw [zeroEqual]
    rw [decide_not]
    congr 1
  have f2 := branchAt loaded (i := ⟨51, by decide⟩) rfl rfl bpc live img cond
    (show addr (addr l.actualEntry 183) 2 + (6 : Word) = addr l.actualEntry 191 by
      change addr (addr (addr l.actualEntry 183) 2) 6 = _
      rw [address_add, address_add])
    (show 183+2 = 185 by decide) (by decide)
  refine ⟨_, t, (f0.append f1).append f2, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · by_cases h : s.regs.r13 = s.regs.r10 + 1 <;> simp [t, nextBlock, h]
  · unfold adjacentHighEvents
    observe_word
    rw [pc, apc, bpc]
    rfl

theorem SameInputs.trans {s t u : Cpu} (a : SameInputs s t) (b : SameInputs t u) :
    SameInputs s u :=
  ⟨b.mem.trans a.mem, b.live.trans a.live, b.stack.trans a.stack, b.space.trans a.space,
    b.packet.trans a.packet, b.idx.trans a.idx, b.range.trans a.range, b.low.trans a.low, b.high.trans a.high⟩

def classificationEvents (base : Address) (pn lo hi : Word) : List Access :=
  upperEvents base ++
    if hi.toNat < pn.toNat then adjacentHighEvents base
    else lowerEvents base ++ if lo.toNat ≤ pn.toNat then [] else adjacentLowEvents base

theorem classifySlot {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (pc : s.rip = addr l.actualEntry 93) (live : s.ms = none)
    (img : HasImage s.mem l.actualEntry Linked.recvX86.bytes) :
    ∃ es t, Fragment l s es [] t ∧ es.length ≤ 7 ∧ SameInputs s t ∧
      t.rip = addr l.actualEntry (classifyExit s.regs.r13 s.regs.r9 s.regs.r10) ∧
      es = classificationEvents l.actualEntry s.regs.r13 s.regs.r9 s.regs.r10 := by
  obtain ⟨_, a, upper, size, sa, apc, upTrace⟩ := classifyUpper loaded pc live img
  by_cases ahead : s.regs.r10.toNat < s.regs.r13.toNat
  · rw [if_pos ahead] at apc
    obtain ⟨_, b, adj, len, sb, bpc, adjTrace⟩ := classifyAdjacentHigh loaded apc (sa.live.trans live) (sa.mem.symm ▸ img)
    refine ⟨_, b, upper.append adj, by simp [size, len], sa.trans sb, ?_, by simp [classificationEvents, ahead, upTrace, adjTrace]⟩
    simpa only [classifyExit, if_pos ahead, sa.packet, sa.high] using bpc
  · rw [if_neg ahead] at apc
    obtain ⟨_, b, lower, len, sb, bpc, loTrace⟩ := classifyLower loaded apc (sa.live.trans live) (sa.mem.symm ▸ img)
    rw [sa.low, sa.packet] at bpc
    by_cases duplicate : s.regs.r9.toNat ≤ s.regs.r13.toNat
    · exact ⟨_, b, upper.append lower, by simp [size, len], sa.trans sb,
        by simpa only [classifyExit, if_neg ahead, if_pos duplicate] using bpc, by simp [classificationEvents, ahead, duplicate, upTrace, loTrace]⟩
    · rw [if_neg duplicate] at bpc
      have eq := sa.trans sb
      obtain ⟨_, c, adj, alen, sc, cpc, adjTrace⟩ := classifyAdjacentLow loaded bpc (eq.live.trans live) (eq.mem.symm ▸ img)
      refine ⟨_, c, (upper.append lower).append adj, by simp [size, len, alen], eq.trans sc, ?_,
        by simp [classificationEvents, ahead, duplicate, upTrace, loTrace, adjTrace, List.append_assoc]⟩
      simpa only [classifyExit, if_neg ahead, if_neg duplicate, eq.packet, eq.low] using cpc

end Quic.RecvPN.X86_64
