import Proofs.QuicStreamReadX86Setup
import Proofs.QuicStreamReadX86Loop

namespace Quic.StreamRead.X86_64

open X86 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 4400000

instance (r : Request) : Decidable (destinationFits r) := by
  unfold destinationFits
  infer_instance

instance (r : Request) (q : Queue) : Decidable (queueFits r q) := by
  unfold queueFits
  infer_instance

def CapacityChecks (s : Cpu) : Prop :=
  destinationStart s ≤ destinationExtent s ∧ requested s ≤ destinationExtent s - destinationStart s

theorem capacityChecks {os : OS} (l : Load os.profile) (s : State) :
    destinationFits (key l s).values ↔ CapacityChecks s.cpu := by
  change (destinationStart s.cpu).toNat + (requested s.cpu).toNat ≤ (destinationExtent s.cpu).toNat ↔ _
  unfold CapacityChecks
  constructor
  · intro h
    have ordered : destinationStart s.cpu ≤ destinationExtent s.cpu := by
      change (destinationStart s.cpu).toNat ≤ (destinationExtent s.cpu).toNat
      omega
    refine ⟨ordered, ?_⟩
    change (requested s.cpu).toNat ≤ (destinationExtent s.cpu - destinationStart s.cpu).toNat
    rw [BitVec.toNat_sub_of_le ordered]
    omega
  · rintro ⟨ordered, room⟩
    change (requested s.cpu).toNat ≤ (destinationExtent s.cpu - destinationStart s.cpu).toNat at room
    rw [BitVec.toNat_sub_of_le ordered] at room
    change (destinationStart s.cpu).toNat ≤ (destinationExtent s.cpu).toNat at ordered
    omega

theorem capacityStable (base : Address) (s : State) :
    let t := afterCapacity base s.cpu
    frame s {s with cpu := t} ∧ t.mem = s.cpu.mem ∧ t.ms = s.cpu.ms ∧
      t.regs.rsp = s.cpu.regs.rsp ∧ t.regs.r8 = s.cpu.regs.r8 ∧ t.regs.rsi = s.cpu.regs.rsi ∧
      t.regs.rdi = s.cpu.regs.rdi ∧ t.regs.rdx = s.cpu.regs.rdx ∧ t.regs.rcx = s.cpu.regs.rcx := by
  unfold afterCapacity
  split <;> try split
  all_goals try split
  all_goals exact ⟨⟨rfl,rfl,rfl⟩, rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem capacityReject (base : Address) (s : Cpu) (failure : ¬ CapacityChecks s) :
    (afterCapacity base s).rip = site base 67 := by
  unfold afterCapacity
  split
  · rfl
  rename_i start
  split
  · rfl
  rename_i count
  exact False.elim (failure ⟨BitVec.not_lt.mp start, BitVec.not_lt.mp count⟩)

theorem capacityOk (base : Address) (s : Cpu) (fits : CapacityChecks s) :
    let t := afterCapacity base s
    t.rip = site base (if requested s = 0#64 then 69 else 9) ∧
      t.regs.rax = destinationStart s ∧ t.regs.r9 = requested s := by
  simp only [afterCapacity, if_neg (BitVec.not_lt.mpr fits.1), if_neg (BitVec.not_lt.mpr fits.2)]
  exact ⟨rfl,rfl,rfl⟩

def SetupChecks (s : Cpu) : Prop :=
  queueEnd s >>> 62 = 0#64 ∧ inputOffset s ≤ queueEnd s ∧ s.regs.r9 ≤ available s ∧
  queueStart s ≤ inputOffset s ∧ queued s ≤ outerExtent s ∧ 16#64 ≤ outerExtent s

theorem setupAccept (base : Address) (s : State) (h : SetupChecks s.cpu) :
    let t := afterSetup base s.cpu
    t.rip = site base 29 ∧ t.regs.rdi = queued s.cpu ∧ t.regs.rsi = s.cpu.regs.rsi ∧
      t.regs.rcx = outerExtent s.cpu - 16 ∧ t.regs.r8 = s.cpu.regs.r8 + s.cpu.regs.rax ∧
      t.regs.r10 = skipBytes s.cpu ∧ t.regs.r9 = s.cpu.regs.r9 ∧ t.regs.r11 = queueLink s.cpu := by
  rcases h with ⟨top, off, cnt, start, budget, extent⟩
  simp only [afterSetup, if_neg (not_not_intro top), if_neg (BitVec.not_lt.mpr off),
    if_neg (BitVec.not_lt.mpr cnt), if_neg (BitVec.not_lt.mpr start),
    if_neg (BitVec.not_lt.mpr budget), if_neg (BitVec.not_lt.mpr extent)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem setupReject (base : Address) (s : Cpu) (checks : ¬ SetupChecks s) :
    (afterSetup base s).rip = site base 65 := by
  unfold afterSetup
  split
  · rfl
  rename_i top
  split
  · rfl
  rename_i offset
  split
  · rfl
  rename_i count
  split
  · rfl
  rename_i start
  split
  · rfl
  rename_i budget
  split
  · rfl
  rename_i extent
  exact False.elim (checks ⟨Classical.not_not.mp top, BitVec.not_lt.mp offset,
    BitVec.not_lt.mp count, BitVec.not_lt.mp start, BitVec.not_lt.mp budget, BitVec.not_lt.mp extent⟩)

theorem setupStable (base : Address) (s : State) :
    let t := afterSetup base s.cpu
    frame s {s with cpu := t} ∧ t.mem = s.cpu.mem ∧ t.ms = s.cpu.ms ∧ t.regs.rsp = s.cpu.regs.rsp := by
  unfold afterSetup
  split <;> try split <;> try split <;> try split <;> try split <;> try split
  all_goals exact ⟨⟨rfl,rfl,rfl⟩, rfl,rfl,rfl⟩

theorem limitCheck (value : Val) : value >>> 62 = 0#64 ↔ value.toNat < streamLimit := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change value.toNat / 2^62 = 0 ↔ value.toNat < streamLimit
  simp [Nat.div_eq_zero_iff, streamLimit]

theorem queueArithmetic (s : Cpu)
    (off : inputOffset s ≤ queueEnd s) (start : queueStart s ≤ inputOffset s) :
    (queued s).toNat = (queueEnd s).toNat - (queueStart s).toNat := by
  have avail : (available s).toNat = (queueEnd s).toNat - (inputOffset s).toNat :=
    BitVec.toNat_sub_of_le off
  have skip : (skipBytes s).toNat = (inputOffset s).toNat - (queueStart s).toNat :=
    BitVec.toNat_sub_of_le start
  change (inputOffset s).toNat ≤ (queueEnd s).toNat at off
  change (queueStart s).toNat ≤ (inputOffset s).toNat at start
  have bound := (queueEnd s).isLt
  unfold queued
  rw [BitVec.toNat_add_of_lt (by omega), avail, skip]
  omega

theorem setupMatchesQueue (s : Cpu) (q : Queue) (r : Request)
    (written : q.written = (queueEnd s).toNat) (start : q.base = (queueStart s).toNat)
    (off : r.offset = (inputOffset s).toNat) (count : r.count = s.regs.r9.toNat)
    (extent : r.arenaExtent = (outerExtent s).toNat) :
    SetupChecks s ↔ queueFits r q ∧ 16 ≤ r.arenaExtent := by
  constructor
  · intro h
    rcases h with ⟨top, availableOffset, requestedCount, stale, arena, minArena⟩
    have availableCount : (available s).toNat = (queueEnd s).toNat - (inputOffset s).toNat :=
      BitVec.toNat_sub_of_le availableOffset
    have queuedCount := queueArithmetic s availableOffset stale
    change s.regs.r9.toNat ≤ (available s).toNat at requestedCount
    change (queued s).toNat ≤ (outerExtent s).toNat at arena
    change (queueStart s).toNat ≤ (inputOffset s).toNat at stale
    change (inputOffset s).toNat ≤ (queueEnd s).toNat at availableOffset
    refine ⟨⟨by omega, by omega, written ▸ (limitCheck _).mp top, by omega⟩, ?_⟩
    exact extent ▸ minArena
  · rintro ⟨⟨old, endpoint, limit, budget⟩, minArena⟩
    have allowed : inputOffset s ≤ queueEnd s := by
      change (inputOffset s).toNat ≤ (queueEnd s).toNat
      omega
    have fresh : queueStart s ≤ inputOffset s := by
      change (queueStart s).toNat ≤ (inputOffset s).toNat
      omega
    have availableCount : (available s).toNat = (queueEnd s).toNat - (inputOffset s).toNat :=
      BitVec.toNat_sub_of_le allowed
    have queuedCount := queueArithmetic s allowed fresh
    refine ⟨(limitCheck _).mpr (written ▸ limit), allowed, ?_, fresh, ?_, ?_⟩
    · change s.regs.r9.toNat ≤ (available s).toNat
      omega
    · change (queued s).toNat ≤ (outerExtent s).toNat
      omega
    · change 16 ≤ (outerExtent s).toNat
      exact extent ▸ minArena

def wordOf (value : Nat) : Val := BitVec.ofNat 64 value

@[simp] theorem wordOf_toNat (v : Val) : wordOf v.toNat = v := by
  rw [wordOf, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def capacityEvents (k : Public) : List Access :=
  let start := wordOf k.values.destinationStart
  let extent := wordOf k.values.destinationExtent
  let count := wordOf k.values.count
  [readAt k.entry 0 4 (k.extents + 16), readAt k.entry 1 4 (k.extents + 8), idle k.entry 2 3,
    idle k.entry 3 6] ++
  if extent < start then [] else
  [readAt k.entry 4 4 (k.request + 8), idle k.entry 5 3, idle k.entry 6 6] ++
  if extent - start < count then [] else [idle k.entry 7 3, idle k.entry 8 6]

theorem capacityEventsMatch {os : OS} (l : Load os.profile) (s : State) :
    capacityTrace l.actualEntry s.cpu = capacityEvents (key l s) := by
  unfold capacityEvents capacityTrace
  change _ = ([readAt l.actualEntry 0 4 (s.cpu.regs.rcx + 16),
    readAt l.actualEntry 1 4 (s.cpu.regs.rcx + 8), idle l.actualEntry 2 3, idle l.actualEntry 3 6] ++
    if wordOf (destinationExtent s.cpu).toNat < wordOf (destinationStart s.cpu).toNat then [] else
    [readAt l.actualEntry 4 4 (s.cpu.regs.rdx + 8), idle l.actualEntry 5 3, idle l.actualEntry 6 6] ++
    if wordOf (destinationExtent s.cpu).toNat - wordOf (destinationStart s.cpu).toNat <
      wordOf (requested s.cpu).toNat then [] else [idle l.actualEntry 7 3, idle l.actualEntry 8 6])
  simp only [wordOf_toNat]

def setupEvents (k : Public) : List Access :=
  let written := wordOf k.queue.written
  let offset := wordOf k.values.offset
  let count := wordOf k.values.count
  let start := wordOf k.queue.base
  let extent := wordOf k.values.arenaExtent
  [idle k.entry 9 3, readAt k.entry 10 3 k.request, readAt k.entry 11 3 k.extents,
    readAt k.entry 12 4 (k.stream + 96), idle k.entry 13 3, idle k.entry 14 4, idle k.entry 15 6] ++
  if written >>> 62 ≠ 0#64 then [] else
  [idle k.entry 16 3, idle k.entry 17 6] ++
  if written < offset then [] else
  [idle k.entry 18 3, idle k.entry 19 6] ++
  if written - offset < count then [] else
  [readAt k.entry 20 4 (k.stream + 88), idle k.entry 21 6] ++
  if offset < start then [] else
  [idle k.entry 22 3, idle k.entry 23 3, idle k.entry 24 2] ++
  if extent < written - offset + (offset - start) then [] else
  [idle k.entry 25 4, idle k.entry 26 2] ++
  if extent < 16#64 then [] else
  [readAt k.entry 27 4 (k.stream + 72), idle k.entry 28 3]

theorem setupEventsMatch (k : Public) (s : Cpu)
    (stream : s.regs.rdi = k.stream) (req : s.regs.rdx = k.request) (extents : s.regs.rcx = k.extents)
    (written : k.queue.written = (queueEnd s).toNat) (start : k.queue.base = (queueStart s).toNat)
    (offset : k.values.offset = (inputOffset s).toNat) (count : k.values.count = s.regs.r9.toNat)
    (extent : k.values.arenaExtent = (outerExtent s).toNat) :
    setupTrace k.entry s = setupEvents k := by
  unfold setupEvents setupTrace
  simp only [stream, req, extents, written, start, offset, count, extent, wordOf_toNat,
    queued, available, skipBytes]

def capacityFailEvents (k : Public) : List Access :=
  [idle k.entry 67 5, readAt k.entry 68 1 k.sp]

def invocationEvents (k : Public) (md : Nat → Chunk) : List Access :=
  capacityEvents k ++
  if ¬ destinationFits k.values then capacityFailEvents k
  else if k.values.count = 0 then okEvents k
  else setupEvents k ++
    if queueFits k.values k.queue ∧ 16 ≤ k.values.arenaExtent then
      loopEvents k md k.queue.head (k.queue.written - k.queue.base)
        (k.values.offset - k.queue.base) k.values.count 0
    else invalidEvents k

theorem invocationEventsPublic (k : Public) (md md' : Nat → Chunk)
    (agreement : destinationFits k.values → 0 < k.values.count → queueFits k.values k.queue →
      ∀ link remaining, Reaches k md link remaining →
        headerFits k.values.arenaExtent link → md link = md' link) :
    invocationEvents k md = invocationEvents k md' := by
  unfold invocationEvents
  split
  · rfl
  rename_i cap
  split
  · rfl
  rename_i count
  split
  · rename_i queue
    rw [loopEventsPublic k md md' (agreement (Classical.not_not.mp cap) (Nat.pos_of_ne_zero count)
      queue.1) _ _ _ _ _ .head]
  · rfl

end Quic.StreamRead.X86_64
