import Proofs.QuicRecvPNARM64Frame
import Proofs.QuicRecvPNARM64Plan
import Proofs.QuicRecvPNARM64Mutate

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000

def entryEvents (base fp space pn : Address) (count : Nat) : List Access :=
  prologueEvents base fp ++ bodyStartEvents base space pn ++
    if count > 12 then [] else [plain base 56]

def machineCount (s : Guest) : Word := s.machine.mem.read64 (s.layout.space.base + 72)
def machinePacket (s : Guest) : Word := s.machine.mem.read64 s.layout.packet.base

structure Prepared {os : OS} (l : Load os.profile) (s : Guest) (q : State) : Prop where
  fragment : Fragment l s.machine
    (entryEvents l.actualEntry (localStack os.profile s.machine.sp).base
      s.layout.space.base s.layout.packet.base (machineCount s).toNat) [] q
  ready : Ready l q
  memory : q.mem = frameSavedMemory s.machine
  stack : q.sp = (localStack os.profile s.machine.sp).base
  pc : q.pc = addr l.actualEntry (if (machineCount s).toNat > 12 then 248 else 60)
  legal : (machineCount s).toNat ≤ 12 →
    WalkInvariant q (s.layout.space.base + 80) (machinePacket s) 0 (machineCount s).toNat ∧
    w q 21 = s.layout.space.base ∧ w q 26 = s.layout.seen.base

theorem preparation {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s) :
    ∃ q, Prepared l s q := by
  obtain ⟨a, frameTrace, frame, start, memory, same⟩ := prologue loaded
  have r0 : w a 0 = s.layout.space.base := by
    simpa only [w, State.readReg64, same 0 (by decide)] using loaded.stateArg
  have r1 : w a 1 = s.layout.packet.base := by
    simpa only [w, State.readReg64, same 1 (by decide)] using loaded.pnArg
  have r2 : w a 2 = s.layout.seen.base := by
    simpa only [w, State.readReg64, same 2 (by decide)] using loaded.seenArg
  have countFits : Fits s.layout.spaceRegion (s.layout.space.base + 72) 8 :=
    helperWriteFits loaded.geom (Or.inl rfl)
  have packetFits : Fits s.layout.packetRegion s.layout.packet.base 8 := by
    unfold Fits Layout.packetRegion
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have countRead : a.mem.canRead (w a 0 + 72) 8 = true := by
    rw [memory, r0]
    exact frameSavedCanRead s.machine _ (loaded.read _ _ (Or.inl rfl) (Or.inl countFits))
  have packetRead : a.mem.canRead (w a 1) 8 = true := by
    rw [memory, r1]
    exact frameSavedCanRead s.machine _ (loaded.read _ _ (Or.inl rfl) (Or.inr (Or.inl packetFits)))
  have count : a.mem.read64 (w a 0 + 72) = machineCount s := by
    rw [memory, r0]
    exact frameSavedReadOutside s.machine _ (fun i hi j hj => spaceApartFrame loaded _ countFits i hi j (by omega))
  have packet : a.mem.read64 (w a 1) = machinePacket s := by
    rw [memory, r1]
    exact frameSavedReadOutside s.machine _ (fun i hi j hj => packetApartFrame loaded i hi j (by omega))
  let q := prepared l.actualEntry a
  have bodyTrace := setup frame.text start packetRead countRead
  have qPC := preparedPC l.actualEntry a start
  rw [count] at qPC
  have resultMem := preparedMemory l.actualEntry a
  have resultStatus := preparedStatus l.actualEntry a
  have resultStack := preparedStack l.actualEntry a
  refine ⟨q, ?_, readyTransport frame.text resultMem resultStatus, resultMem.trans memory,
    resultStack.trans frame.atFrame, by simpa only [apply_ite] using qPC, ?_⟩
  · unfold bodyEvents at bodyTrace
    rw [count, r0, r1] at bodyTrace
    simpa only [entryEvents, List.append_assoc, List.nil_append] using frameTrace.append bodyTrace
  · intro legal
    have h := initialScanRegisters l.actualEntry a (by rw [count]; exact legal)
    rw [count, packet, r0, r2] at h
    exact ⟨⟨h.2.2.1, h.2.1, h.2.2.2.2.1, congrArg BitVec.toNat h.2.2.2.1⟩,
      h.1, h.2.2.2.2.2⟩

theorem restoredPreserves {s t : State} (kept : KeepsDormant s t)
    (stack : t.sp = s.sp) (running : t.status = s.status)
    (restored : ∀ i < 12, t.readReg64 (frameRegister i) = s.readReg64 (frameRegister i)) :
    preserved s t := by
  constructor
  · intro r saved
    have register (i : Nat) (inside : i < 12) (r : BitVec 5) (eq : frameRegister i = .gpr r) :
        t.regs.read r = s.regs.read r := by
      have value := restored i inside
      rw [eq] at value
      have reg31 : r ≠ 31#5 := by
        intro same
        subst r
        have possible : ∀ j : Fin 12, frameRegister j.val ≠ .gpr 31 := by decide
        exact possible ⟨i, inside⟩ eq
      simpa [State.readReg64, reg31] using value
    by_cases p : r = 18#5
    · subst r
      exact kept.1
    by_cases q : r = 29#5
    · subst r
      exact register 0 (by decide) _ rfl
    by_cases e : r = 30#5
    · subst r
      exact register 1 (by decide) _ rfl
    by_cases z : r = 31#5
    · subst r
      exact kept.2.1
    have lower : 19 ≤ r.toNat := by
      have ne : r.toNat ≠ 18 := fun eq => p (BitVec.eq_of_toNat_eq eq)
      omega
    have upper : r.toNat ≤ 28 := by
      have n29 : r.toNat ≠ 29 := fun eq => q (BitVec.eq_of_toNat_eq eq)
      have n30 : r.toNat ≠ 30 := fun eq => e (BitVec.eq_of_toNat_eq eq)
      have n31 : r.toNat ≠ 31 := fun eq => z (BitVec.eq_of_toNat_eq eq)
      have bound := r.isLt
      omega
    apply register (r.toNat - 19 + 2) (by omega)
    change Reg.gpr (BitVec.ofNat 5 (r.toNat - 19 + 19)) = .gpr r
    rw [Nat.sub_add_cancel lower]
    exact congrArg Reg.gpr (BitVec.eq_of_toNat_eq (by simp))
  · have eq := kept.2.2
    cases s
    cases t
    simp only [dormant, State.mk.injEq] at eq ⊢
    simp_all

theorem invalidExecution {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (bad : 12 < (machineCount s).toNat) :
    ∃ actual, Executes l s.machine
      (entryEvents l.actualEntry (localStack os.profile s.machine.sp).base
        s.layout.space.base s.layout.packet.base (machineCount s).toNat ++
        [plain l.actualEntry 248] ++ epilogueEvents l.actualEntry (localStack os.profile s.machine.sp).base)
      [] actual ∧ w actual 0 = 2 ∧ actual.sp = s.machine.sp ∧ actual.mem = frameSavedMemory s.machine ∧
      actual.pc = retPC l ∧ actual.status = .Running ∧ preserved s.machine actual := by
  obtain ⟨q, p⟩ := preparation loaded
  have qpc := p.pc
  rw [if_pos bad] at qpc
  obtain ⟨t, part, tp, tm, tsp, ts, val⟩ := failStatus p.ready qpc
  have stack : t.sp = (localStack os.profile s.machine.sp).base := tsp.trans p.stack
  have base : t.sp = s.machine.sp - 112 := by
    rw [stack]
    simp [localStack, stackRegion, frameBytes]
  have mem : t.mem = frameSavedMemory s.machine := tm.trans p.memory
  have ready := readyTransport p.ready tm ts
  have readable : RestoreReadable t := by
    refine ⟨?_, ?_⟩
    · change (t.sp &&& 15#64 == 0#64) = true
      apply beq_iff_eq.mpr
      apply BitVec.eq_of_toNat_eq
      change t.sp.toNat &&& 15 = 0
      rw [Nat.and_two_pow_sub_one_eq_mod t.sp.toNat 4, stack]
      exact frameAligned loaded
    · intro i inside
      rw [stack, mem]
      apply frameSavedCanRead s.machine
      exact frameReadable loaded (off := 8*i) (by omega)
  have link : t.mem.read64 (t.sp + 8#64) = retPC l := by
    rw [mem, base]
    exact (savedRegisterWord s.machine 1 (by decide)).trans loaded.link
  obtain ⟨actual, returned, sp', ram', running, zero, pc', keeps, registers⟩ :=
    epilogue ready tp readable link
  have actualSP : actual.sp = s.machine.sp := by
    rw [sp', base]
    bv_omega
  have state : actual.status = .Running := running.trans ready.2.1
  have initialState : actual.status = s.machine.status := state.trans loaded.running.symm
  have dormant := (p.fragment.append part).keepsDormant.trans keeps
  have restored (i : Nat) (hi : i < 12) :
      actual.readReg64 (frameRegister i) = s.machine.readReg64 (frameRegister i) := by
    rw [registers i hi, base, mem]
    exact savedRegisterWord s.machine i hi
  refine ⟨actual, ?_, zero.trans val, actualSP, ram'.trans mem, pc', state,
    restoredPreserves dormant actualSP initialState restored⟩
  · rw [stack] at returned
    exact (p.fragment.append part).finish returned

theorem slotAtEq (space : Address) (i : Nat) :
    slotAt (space + 80) i = Quic.RangeInsert.ARM64.rangeAddr space i := by
  unfold slotAt Quic.RangeInsert.ARM64.rangeAddr
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofNat_mul]
  change space + (80 : Word) + BitVec.ofNat 64 i * 16#64 =
    space + (80 : Word) + 16#64 * BitVec.ofNat 64 i
  rw [BitVec.mul_comm]

theorem rangeAddrNat (space : Address) (i : Nat) :
    Quic.RangeInsert.ARM64.rangeAddr space i = BitVec.ofNat 64 (slotAddress space.toNat i) := by
  unfold Quic.RangeInsert.ARM64.rangeAddr slotAddress rangesOffset
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.ofNat_toNat]
  rfl

theorem readCountBytes (s : Guest) :
    (machineCount s).toNat = readWord (entryBytes s) (s.layout.space.base.toNat + countOffset) := by
  have address : s.layout.space.base + (72 : Word) =
      BitVec.ofNat 64 (s.layout.space.base.toNat + countOffset) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat]
    rfl
  unfold machineCount
  rw [address]
  exact read64Bytes s.machine.mem _

theorem readPacketBytes (s : Guest) :
    (machinePacket s).toNat = readWord (entryBytes s) s.layout.packet.base.toNat := by
  unfold machinePacket
  simpa only [BitVec.ofNat_toNat] using read64Bytes s.machine.mem s.layout.packet.base.toNat

def machineRanges (s : Guest) : List Range :=
  decode (entryBytes s) s.layout.space.base.toNat (machineCount s).toNat

theorem rangeLength (s : Guest) : (machineRanges s).length = (machineCount s).toNat := by
  simp [machineRanges, decode]

theorem rangeWordsAt (s : Guest) (i : Nat) (h : i < (machineRanges s).length) :
    let a := Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i
    rangeWords (machineRanges s)[i] = (s.machine.mem.read64 a, s.machine.mem.read64 (a + 8#64)) := by
  have entry : (machineRanges s)[i] = decodeRange (entryBytes s) s.layout.space.base.toNat i := by
    simp [machineRanges, decode]
  have addrPlus : Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i + 8#64 =
      BitVec.ofNat 64 (slotAddress s.layout.space.base.toNat i + 8) := by
    rw [BitVec.ofNat_add, rangeAddrNat]
  dsimp only
  rw [entry]
  unfold rangeWords decodeRange
  simp only
  rw [show entryBytes s = memoryBytes s.machine.mem from rfl]
  rw [← read64Bytes s.machine.mem (slotAddress s.layout.space.base.toNat i),
      ← read64Bytes s.machine.mem (slotAddress s.layout.space.base.toNat i + 8)]
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, ← rangeAddrNat, ← addrPlus]
  simp

theorem slotsReady {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    {q : State} (prologue : Prepared l s q) (legal : (machineCount s).toNat ≤ 12) :
    SlotWords q (s.layout.space.base + 80) 0 ((machineRanges s).map rangeWords) := by
  intro i
  have bound : i.val < (machineRanges s).length := by
    have h := i.isLt
    simpa only [List.length_map] using h
  have active : i.val < 12 := by rw [rangeLength] at bound; omega
  have loWithin : HelperWrites s.layout.space.base (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i.val) :=
    Or.inr ⟨i.val, active, 0#64, Or.inl rfl, (BitVec.add_zero _).symm⟩
  have hiWithin : HelperWrites s.layout.space.base (Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i.val + 8#64) :=
    Or.inr ⟨i.val, active, 8#64, Or.inr rfl, rfl⟩
  have loFit := helperWriteFits loaded.geom loWithin
  have hiFit := helperWriteFits loaded.geom hiWithin
  let a := Quic.RangeInsert.ARM64.rangeAddr s.layout.space.base i.val
  have sameLow : (frameSavedMemory s.machine).read64 a = s.machine.mem.read64 a :=
    frameSavedReadOutside _ _ (fun k hk j hj => spaceApartFrame loaded _ loFit k hk j (by omega))
  have sameHigh : (frameSavedMemory s.machine).read64 (a + 8#64) = s.machine.mem.read64 (a + 8#64) :=
    frameSavedReadOutside _ _ (fun k hk j hj => spaceApartFrame loaded _ hiFit k hk j (by omega))
  have pair := rangeWordsAt s i.val bound
  have lo : s.machine.mem.canRead a 8 = true := loaded.read _ _ (Or.inl rfl) (Or.inl loFit)
  have hi : s.machine.mem.canRead (a + 8#64) 8 = true := loaded.read _ _ (Or.inl rfl) (Or.inl hiFit)
  change q.mem.canRead (slotAt (s.layout.space.base + 80) (0 + i.val)) 8 = true ∧ _
  simp only [Nat.zero_add, slotAtEq, prologue.memory]
  change (frameSavedMemory s.machine).canRead a 8 = true ∧
    (frameSavedMemory s.machine).canRead (a + 8#64) 8 = true ∧ _
  refine ⟨frameSavedCanRead _ _ lo, frameSavedCanRead _ _ hi, ?_, ?_⟩
  · change _ = ((machineRanges s).map rangeWords)[i.val].1
    rw [List.getElem_map]
    have low := congrArg Prod.fst pair
    exact sameLow.trans low.symm
  · change _ = ((machineRanges s).map rangeWords)[i.val].2
    rw [List.getElem_map]
    have high := congrArg Prod.snd pair
    exact sameHigh.trans high.symm

def recvPlan (s : Guest) : Nat × WalkAction :=
  walkPlan (machinePacket s) 0 (machineRanges s |>.map rangeWords)

def recvWalkEvents {os : OS} (l : Load os.profile) (s : Guest) : List Access :=
  walkEvents l.actualEntry (s.layout.space.base + 80) (machinePacket s) 0
    (machineRanges s |>.map rangeWords)

theorem legalWalk {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (legal : (machineCount s).toNat ≤ 12) :
    let goal := recvPlan s
    ∃ t, Fragment l s.machine
      (entryEvents l.actualEntry (localStack os.profile s.machine.sp).base
        s.layout.space.base s.layout.packet.base (machineCount s).toNat ++ recvWalkEvents l s) [] t ∧
      Ready l t ∧ t.pc = addr l.actualEntry goal.2.offset ∧
      t.mem = frameSavedMemory s.machine ∧ t.sp = (localStack os.profile s.machine.sp).base ∧
      WalkInvariant t (s.layout.space.base + 80) (machinePacket s) goal.1 (machineCount s).toNat ∧
      w t 21 = s.layout.space.base ∧ w t 26 = s.layout.seen.base ∧
      (goal.2 ≠ .last → w t 9 = slotAt (s.layout.space.base + 80) goal.1) := by
  obtain ⟨q, p⟩ := preparation loaded
  have qPC := p.pc
  rw [if_neg (Nat.not_lt.mpr legal)] at qPC
  have indexCount : 0 + ((machineRanges s).map rangeWords).length = (machineCount s).toNat := by
    simp only [Nat.zero_add, List.length_map, rangeLength]
  have inInv : WalkInvariant q (s.layout.space.base + 80) (machinePacket s) 0
      (0 + ((machineRanges s).map rangeWords).length) := indexCount.symm ▸ (p.legal legal).1
  obtain ⟨t, walk, pc, mem, live, stack, inv, stateArg, seenArg, cursor⟩ :=
    fetchedWalk q p.ready qPC _ _ 0 _ (indexCount.symm ▸ legal) inInv (slotsReady loaded p legal)
  exact ⟨t, p.fragment.append walk, readyTransport p.ready mem live, pc,
    mem.trans p.memory, stack.trans p.stack, indexCount ▸ inv,
    stateArg.trans (p.legal legal).2.1, seenArg.trans (p.legal legal).2.2, cursor⟩

theorem recvPlanReference {os : OS} {l : Load os.profile} {s : Guest} (loaded : Loaded os l s)
    (legal : (machineCount s).toNat ≤ 12) :
    fromPlan (machinePacket s).toNat (machineRanges s) (recvPlan s) =
      select (machinePacket s).toNat (machineRanges s) := by
  have pn : (machinePacket s).toNat < pnLimit := by
    rw [readPacketBytes]
    exact loaded.valid.1
  have canon : Canonical (machineRanges s) := by
    unfold machineRanges
    rw [readCountBytes]
    exact loaded.valid.2 (by rw [← readCountBytes]; exact legal)
  have h := planAgrees (machinePacket s).toNat pn (machineRanges s) canon
  rw [BitVec.ofNat_toNat] at h
  exact h

end Quic.RecvPN.ARM64
