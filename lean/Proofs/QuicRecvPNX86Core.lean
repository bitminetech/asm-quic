import Proofs.QuicRecvPNX86Memory
import Proofs.QuicRecvPNX86Run
import Proofs.QuicRangeInsertX86Bytes
import Proofs.QuicRangeRemoveX86Bytes

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

def ActionBound (n : Nat) : Update → Prop
  | .duplicate => True
  | .insert i => i ≤ n
  | .lower i | .raise i => i < n
  | .bridge i => i+1 < n

theorem actionBound (g : Guest) : ActionBound (machineCount g).toNat (bodyAction g) := by
  unfold bodyAction
  dsimp only
  generalize h : select g 0 (machineCount g).toNat = p
  have facts := selectRoutes g 0 (machineCount g).toNat
  rw [h, Nat.zero_add] at facts
  unfold actionAt
  split
  · rename_i pc
    have active : p.1 < (machineCount g).toNat := by simp [pc] at facts; omega
    split <;> simp_all [ActionBound]
  · split
    · rename_i pc
      have active : p.1 < (machineCount g).toNat := by simp [pc] at facts; omega
      exact active
    · split
      · trivial
      · exact facts.2.1

theorem directCore {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (base : FrameOnly g.machine m) {i : Nat} (idx : i < (machineRanges g).length)
    (legal : (machineCount g).toNat ≤ 12) (high : Bool) (v : Word) (a : Address)
    (outside : ¬ (⟨frame g.machine,96⟩ : Region).Contains a) :
    memoryBytes (m.writeSize .q (addr (slot g i) (if high then 8 else 0)) v) a.toNat =
      rangeImage (entryBytes g) g.layout.space.base.toNat
        (modifyRanges (machineRanges g) i v.toNat high) a.toNat := by
  let h := if high then 8 else 0
  have half : h ≤ 8 := by cases high <;> exact of_decide_eq_true rfl
  have active : i < 12 := by rw [rangesLength] at idx; omega
  have fit : (addr (slot g i) h).toNat + 8 ≤ 2^64 :=
    Nat.le_trans (slotFits loaded active half).2 (spaceRegionValid loaded)
  rw [writeMemoryBytes _ _ _ fit _ a.isLt, spaceSlotValue loaded active half,
    ← modifyImage _ _ _ _ high _ (memoryEncoding g) idx]
  unfold wordStore
  split
  · rfl
  · exact frameByte base _ (by simpa using outside)

theorem countOfFrame {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {m : Mem} (fr : FrameOnly g.machine m) :
    m.readSize .q (g.layout.space.base + 72) = machineCount g :=
  frameRead fr _ (countApart loaded)

theorem insertFrame {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (working : FrameOnly g.machine s.mem) (stack : s.regs.rsp = bodyStack g) :
    FrameOnly g.machine (insertLinked g l s).mem := by
  have stackPush : s.regs.rsp - 8#64 = frame g.machine := by rw [stack]; exact bodyStackBottom g
  change FrameOnly g.machine (((s.mem.writeSize .q (addr (frame g.machine) 24) s.regs.rsi).writeSize .q
    (addr (frame g.machine) 32) s.regs.r13).writeSize .q (s.regs.rsp - 8#64) _)
  rw [stackPush]
  have cap : Fits ⟨frame g.machine, 96⟩ (frame g.machine) 8 := by
    simpa only [zeroAddress] using frameWordAddress loaded 0 (by decide)
  apply frameStore loaded _ cap
  apply frameStore loaded _ (frameWordAddress loaded 32 (by decide))
  exact frameStore loaded working (frameWordAddress loaded 24 (by decide))


theorem insertWords {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (stack : s.regs.rsp = bodyStack g) :
    Quic.RangeInsert.X86_64.index (insertLinked g l s) = s.regs.rsi ∧
      Quic.RangeInsert.X86_64.packet (insertLinked g l s) = s.regs.r13 := by
  let m := s.mem.writeSize .q (addr (frame g.machine) 24) s.regs.rsi
  let a := insertArguments g s
  have stackPush : s.regs.rsp - 8#64 = frame g.machine := by rw [stack]; exact bodyStackBottom g
  have memory : (insertLinked g l s).mem = a.mem.writeSize .q (addr (frame g.machine) 0) (addr a.rip 5) := by
    change a.mem.writeSize .q (s.regs.rsp - 8#64) _ = _
    rw [stackPush, zeroAddress]
  constructor
  · change (insertLinked g l s).mem.readSize .q (addr (frame g.machine) 24) = _
    rw [memory, wordOutside _ _ _ _ (frameWordsApart loaded (by decide) (by decide) (by decide))]
    change (m.writeSize .q (addr (frame g.machine) 32) s.regs.r13).readSize .q (addr (frame g.machine) 24) = _
    rw [wordOutside _ _ _ _ (frameWordsApart loaded (by decide) (by decide) (by decide))]
    exact wordOn _ _ _
  · change (insertLinked g l s).mem.readSize .q (addr (frame g.machine) 32) = _
    rw [memory, wordOutside _ _ _ _ (frameWordsApart loaded (by decide) (by decide) (by decide))]
    exact wordOn _ _ _

theorem insertCore {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (same : FrameOnly g.machine s.mem) (stack : s.regs.rsp = bodyStack g)
    (space : s.regs.r12 = g.layout.space.base) (packet : s.regs.r13 = machinePacket g)
    {i : Nat} (cursor : s.regs.rsi = BitVec.ofNat 64 i) (within : i ≤ (machineCount g).toNat)
    (legal : (machineCount g).toNat ≤ 12) (a : Address)
    (outside : ¬ (⟨frame g.machine,96⟩ : Region).Contains a) :
    memoryBytes (Quic.RangeInsert.X86_64.callMemory (insertLinked g l s)) a.toNat =
      rangeImage (entryBytes g) g.layout.space.base.toNat
        (insertRanges (machineRanges g) i (machinePacket g).toNat) a.toNat := by
  let t := insertLinked g l s
  have base : t.regs.rdi = g.layout.space.base := space
  have fit : t.regs.rdi.toNat + Quic.RangeInsert.spaceSize ≤ 2^64 := by
    rw [base]
    exact spaceRegionValid loaded
  have machine := congrFun (Quic.RangeInsert.X86_64.byte_bridge t fit) a.toNat
  have framed := insertFrame loaded (l := l) same stack
  have ct : Quic.RangeInsert.X86_64.count t = machineCount g := by
    change t.mem.readSize .q (t.regs.rdi + 72) = _
    rw [base]
    exact countOfFrame loaded framed
  obtain ⟨idx, pn⟩ := insertWords loaded (l := l) stack
  have bnd : i < 2^64 := by omega
  simp only [Quic.RangeInsert.X86_64.bytes, if_pos a.isLt] at machine
  change memoryBytes (Quic.RangeInsert.X86_64.callMemory t) a.toNat = _ at machine
  change memoryBytes (Quic.RangeInsert.X86_64.callMemory t) a.toNat = _
  rw [machine, base, ct, idx, cursor, pn, packet, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bnd]
  have counter : (machineRanges g).length = (machineCount g).toNat := rangesLength g
  rw [← counter]
  have pure := congrFun (insertImage _ _ i (UInt64.ofBitVec (machinePacket g)) _
    (memoryEncoding g) (counter.symm ▸ within) (counter.symm ▸ legal)) a.toNat
  simp only [UInt64.toNat_ofBitVec] at pure
  rw [← pure]
  have source (n : Nat) (bound : n < 2^64)
      (apart : ¬ (⟨frame g.machine,96⟩ : Region).Contains (BitVec.ofNat 64 n)) :
      Quic.RangeInsert.X86_64.bytes t.mem n = entryBytes g n := by
    rw [Quic.RangeInsert.X86_64.bytes, if_pos bound]
    exact frameByte framed n apart
  have direct := source a.toNat a.isLt (by simpa using outside)
  unfold Quic.RangeInsert.memoryAfter
  split
  · split
    · rfl
    · split
      · rfl
      · split
        · rename_i enabled noCount noSingleton shift
          have maxCount : Quic.RangeInsert.nextCount (machineRanges g).length i ≤ 12 := by
            simp [Quic.RangeInsert.nextCount, enabled.1, Quic.RangeInsert.capacity]
            omega
          have inside : g.layout.space.base.toNat ≤ a.toNat-16 ∧
              a.toNat-16 < g.layout.space.base.toNat + spaceSize := by
            simp [Quic.RangeInsert.slotAddress, spaceSize] at shift ⊢
            omega
          exact source _ (by omega) (spaceFitsAddress loaded inside)
        · exact direct
  · exact direct

theorem bridgeLinkedMemory {os : OS} {l : Load os.profile} {g : Guest} {i : Nat} {s : Cpu}
    (stack : s.regs.rsp = bodyStack g) :
    let a := bridgeArguments g i (lowerBridgeCheck l g i s)
    (removeLinked g l i s).mem =
      (((s.mem.writeSize .q (slot g i) (machinePacket g)).writeSize .q
        (slot g i) (lowerWord g (i+1))).writeSize .q (addr (frame g.machine) 32) (BitVec.ofNat 64 (i+1))).writeSize .q
        (addr (frame g.machine) 0) (addr a.rip 5) := by
  have stackPush : s.regs.rsp - 8#64 = frame g.machine := by rw [stack]; exact bodyStackBottom g
  let a := bridgeArguments g i (lowerBridgeCheck l g i s)
  change a.mem.writeSize .q (a.regs.rsp - 8#64) (addr a.rip 5) = _
  have rsp : a.regs.rsp - 8#64 = frame g.machine := stackPush
  rw [rsp, zeroAddress]
  rfl

theorem bridgeWords {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} {i : Nat} (stack : s.regs.rsp = bodyStack g) (within : i < 12)
    (same : FrameOnly g.machine s.mem) :
    Quic.RangeRemove.X86_64.count (removeLinked g l i s) = machineCount g ∧
      Quic.RangeRemove.X86_64.index (removeLinked g l i s) = BitVec.ofNat 64 (i+1) := by
  let t := removeLinked g l i s
  have aAddr : (slot g i).toNat = slotAddress g.layout.space.base.toNat i := by
    simpa only [zeroAddress, Nat.add_zero] using spaceSlotValue loaded (i := i) (h := 0) within (by decide)
  have aFit : (slot g i).toNat + 8 ≤ 2^64 := by
    have inside := slotFits loaded (i := i) within (h := 0) (by decide)
    have h := Nat.le_trans inside.2 (spaceRegionValid loaded)
    simpa only [zeroAddress] using h
  have ctNat : (g.layout.space.base + 72).toNat = g.layout.space.base.toNat + 72 := by
    have fit := spaceRegionValid loaded
    change g.layout.space.base.toNat + 496 ≤ 2^64 at fit
    exact addrValue g.layout.space.base 72 (by omega)
  have apart : ∀ j < 8, ∀ k < 8, addr (g.layout.space.base + 72) j ≠ addr (slot g i) k := by
    intro j hj k hk eq
    have h := congrArg BitVec.toNat eq
    have ctFit := Nat.le_trans (countFieldFits loaded).2 (spaceRegionValid loaded)
    have ctFits : (g.layout.space.base + 72).toNat + 8 ≤ 2^64 := ctFit
    rw [addrValue _ _ (by omega), addrValue _ _ (by omega), ctNat, aAddr] at h
    simp [slotAddress, rangesOffset] at h
    omega
  have againstFrame (off : Nat) (proper : off+8 ≤ 96) :
      ∀ j < 8, ∀ k < 8, addr (g.layout.space.base+72) j ≠ addr (addr (frame g.machine) off) k := by
    intro j hj k hk eq
    apply countApart loaded j hj
    rw [eq, address_add]
    exact regionAt (frameValid loaded) (by change off+k < 96; omega)
  constructor
  · change t.mem.readSize .q (g.layout.space.base + 72) = _
    rw [bridgeLinkedMemory stack, wordOutside _ _ _ _ (againstFrame 0 (by decide)),
      wordOutside _ _ _ _ (againstFrame 32 (by decide)), wordOutside _ _ _ _ apart,
      wordOutside _ _ _ _ apart]
    exact countOfFrame loaded same
  · change t.mem.readSize .q (addr (frame g.machine) 32) = _
    rw [bridgeLinkedMemory stack, wordOutside _ _ _ _ (frameWordsApart loaded (by decide) (by decide) (by decide))]
    exact wordOn _ _ _

theorem bridgeBase {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (same : FrameOnly g.machine s.mem) (stack : s.regs.rsp = bodyStack g)
    {i : Nat} (next : i+1 < (machineRanges g).length) (legal : (machineCount g).toNat ≤ 12)
    {a : Nat} (limit : a < 2^64) (outside : ¬ (⟨frame g.machine,96⟩ : Region).Contains (BitVec.ofNat 64 a)) :
    memoryBytes (removeLinked g l i s).mem a =
      wordStore (entryBytes g) (slotAddress g.layout.space.base.toNat i) (machineRanges g)[i+1].lo a := by
  have within : i < 12 := by rw [rangesLength] at next; omega
  have fits : (slot g i).toNat + 8 ≤ 2^64 := by
    have h := Nat.le_trans (slotFits loaded (i := i) within (h := 0) (by decide)).2 (spaceRegionValid loaded)
    simpa only [zeroAddress] using h
  have base : (slot g i).toNat = slotAddress g.layout.space.base.toNat i := by
    simpa only [zeroAddress, Nat.add_zero] using spaceSlotValue loaded (i := i) (h := 0) within (by decide)
  have offFrame (off : Nat) (proper : off+8 ≤ 96) (mem : Mem) (v : Word) :
      memoryBytes (mem.writeSize .q (addr (frame g.machine) off) v) a = memoryBytes mem a := by
    have h := frameWordAddress loaded off proper
    rw [writeMemoryBytes _ _ _ (Nat.le_trans h.2 (frameValid loaded)) _ limit]
    apply if_neg
    intro hit
    apply outside
    unfold Region.Contains
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
    exact ⟨Nat.le_trans h.1 hit.1, Nat.lt_of_lt_of_le hit.2 h.2⟩
  rw [bridgeLinkedMemory stack, offFrame 0 (by decide), offFrame 32 (by decide), writeMemoryBytes _ _ _ fits _ limit,
    ← (rangeWordsAt g next).1, base]
  unfold wordStore
  split
  · rfl
  · rename_i notThere
    rw [writeMemoryBytes _ _ _ fits _ limit, base, if_neg notThere]
    exact frameByte same a outside

theorem bridgeCore {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (same : FrameOnly g.machine s.mem) (stack : s.regs.rsp = bodyStack g)
    {i : Nat} (next : i+1 < (machineRanges g).length) (legal : (machineCount g).toNat ≤ 12)
    (a : Address) (outside : ¬ (⟨frame g.machine,96⟩ : Region).Contains a) :
    memoryBytes (Quic.RangeRemove.X86_64.callMemory (removeLinked g l i s)) a.toNat =
      rangeImage (entryBytes g) g.layout.space.base.toNat
        ((Update.bridge i).record (machinePacket g).toNat (machineRanges g)) a.toNat := by
  let t := removeLinked g l i s
  have base : t.regs.rdi = g.layout.space.base := rfl
  have fit : t.regs.rdi.toNat + Quic.RangeRemove.spaceSize ≤ 2^64 := by
    rw [base]
    exact spaceRegionValid loaded
  have machine := congrFun (Quic.RangeRemove.X86_64.byte_bridge t fit) a.toNat
  have within : i < 12 := by rw [rangesLength] at next; omega
  obtain ⟨count, idx⟩ := bridgeWords loaded (i := i) stack within same
  have bnd : i+1 < 2^64 := by omega
  simp only [Quic.RangeRemove.X86_64.bytes, if_pos a.isLt] at machine
  change memoryBytes (Quic.RangeRemove.X86_64.callMemory t) a.toNat = _ at machine
  change memoryBytes (Quic.RangeRemove.X86_64.callMemory t) a.toNat = _
  rw [machine, base, count, idx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bnd, ← rangesLength]
  have pure := congrFun (bridgeImage (entryBytes g) g.layout.space.base.toNat i
    (machineRanges g) (memoryEncoding g) next ((rangesLength g).symm ▸ legal)) a.toNat
  rw [show (Update.bridge i).record (machinePacket g).toNat (machineRanges g) =
    (Update.bridge i).record 0 (machineRanges g) from rfl, ← pure]
  have rew (n : Nat) (limit : n < 2^64)
      (apart : ¬ (⟨frame g.machine,96⟩ : Region).Contains (BitVec.ofNat 64 n)) :
      Quic.RangeRemove.X86_64.bytes t.mem n =
        wordStore (entryBytes g) (slotAddress g.layout.space.base.toNat i) (machineRanges g)[i+1].lo n := by
    rw [Quic.RangeRemove.X86_64.bytes, if_pos limit]
    exact bridgeBase loaded same stack next legal limit apart
  have direct := rew a.toNat a.isLt (by simpa using outside)
  unfold Quic.RangeRemove.memoryAfter
  split
  · split
    · rfl
    · split
      · rename_i active noCount shift
        have cnt : (machineRanges g).length ≤ 12 := (rangesLength g).symm ▸ legal
        have inside : g.layout.space.base.toNat ≤ a.toNat+16 ∧
            a.toNat+16 < g.layout.space.base.toNat + spaceSize := by
          simp [Quic.RangeRemove.slotAddress, spaceSize] at shift ⊢
          omega
        have valid : g.layout.space.base.toNat + spaceSize ≤ 2^64 := spaceRegionValid loaded
        exact rew _ (by omega) (spaceFitsAddress loaded inside)
      · exact direct
  · exact direct

end Quic.RecvPN.X86_64
