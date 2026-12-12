import Proofs.QuicAppPendingARM64Execution
import Proofs.QuicAppPending

namespace Quic.AppPending.ARM64

open Arm64

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

private def reg (s : State) (r : BitVec 5) : Word := s.readReg64 (.gpr r)

private def connection (mem : Memory) (ptr : Word) : Quic.Reference.AppPending.Connection :=
  { state := mem.read64 (ptr + 8), keys := mem.read64 (ptr + 1336),
    flags := mem.read64 (ptr + 72), retire := mem.read64 (ptr + 224),
    sent := mem.read64 (ptr + 2120), limit := mem.read64 (ptr + 2112) }

def slotAddress (table index : Word) : Word := table + index * 352

private def stream (mem : Memory) (ptr : Word) : Quic.Reference.AppPending.Stream :=
  { id := mem.read64 (ptr + 32), flags := mem.read64 (ptr + 48),
    lost := (mem.read8 (ptr + 128)).zeroExtend 64, sent := mem.read64 (ptr + 104),
    written := mem.read64 (ptr + 96), limit := mem.read64 (ptr + 120) }

private theorem low_byte (b : BitVec 8) : (b.zeroExtend 64).truncate 8 = b := by
  simp [BitVec.zeroExtend, BitVec.truncate, BitVec.setWidth_setWidth]

private def heuristicBody (s : Quic.Reference.AppPending.Stream) : Bool :=
  s.flags &&& 0x1080 != 0 || s.lost.truncate 8 != 0 || decide (s.sent < s.written) ||
    s.flags &&& 0x30 == 0x10

private def sendableBody (c : Quic.Reference.AppPending.Connection)
    (s : Quic.Reference.AppPending.Stream) : Bool :=
  (s.flags.getLsbD 12 && !s.flags.getLsbD 8) || (!s.flags.getLsbD 11 &&
    (s.lost.truncate 8 != 0 || (if s.sent = s.written then
      s.flags.getLsbD 7 || s.flags &&& 0x30 == 0x10 else
        decide (s.sent < s.written ∧ s.sent < s.limit ∧ c.sent < c.limit))))

def slotPending (mem : Memory) (conn mode ptr : Word) : Bool :=
  let s := stream mem ptr
  s.id != -1 && (s.flags &&& 0x600 != 0 ||
    if mode = 0 then heuristicBody s else sendableBody (connection mem conn) s)

structure SlotReadable (mem : Memory) (ptr : Word) : Prop where
  next : mem.canRead (ptr + 24) 8 = true
  id : mem.canRead (ptr + 32) 8 = true
  flags : mem.canRead (ptr + 48) 8 = true
  lost : mem.canRead (ptr + 128) 1 = true
  sent : mem.canRead (ptr + 104) 8 = true
  written : mem.canRead (ptr + 96) 8 = true
  credit : mem.canRead (ptr + 120) 8 = true

structure ConnectionCreditReadable (mem : Memory) (ptr : Word) : Prop where
  sent : mem.canRead (ptr + 2120) 8 = true
  limit : mem.canRead (ptr + 2112) 8 = true

private def ScanFrame (s t : State) : Prop :=
  t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
    ∀ r : BitVec 5, r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → reg t r = reg s r

private theorem ScanFrame.trans {s t u : State} (st : ScanFrame s t) (tu : ScanFrame t u) :
    ScanFrame s u :=
  ⟨tu.1.trans st.1, tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, tu.2.2.2.1.trans st.2.2.2.1,
    fun r h9 h10 h11 h12 h13 =>
      (tu.2.2.2.2 r h9 h10 h11 h12 h13).trans (st.2.2.2.2 r h9 h10 h11 h12 h13)⟩

/-- A non-sentinel iteration consumes one slot, retaining the next index
even on the early pending path. -/
theorem fetched_iteration (base stop : Word) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 22) (inside : ∀ i < words.length, site base i ≠ stop)
    (stride : reg s 4 = 352) (indexValid : reg s 9 ≠ -1)
    (permissions : SlotReadable s.mem (slotAddress (reg s 0) (reg s 9)))
    (credit : ConnectionCreditReadable s.mem (reg s 1)) :
    let ptr := slotAddress (reg s 0) (reg s 9)
    let pending := slotPending s.mem (reg s 1) (reg s 2) ptr
    ∃ pcs t, Path base stop pcs s t ∧ pcs.length ≤ 29 ∧
      t.pc = site base (if pending then 65 else 22) ∧
      reg t 9 = s.mem.read64 (ptr + 24) ∧ ScanFrame s t := by
  intro ptr pending
  obtain ⟨q, hQ, pcQ, liveQ, memQ, spQ, vecQ, selected, keepQ⟩ :=
    fetched_slot base stop s loaded running entry inside stride
      (fun _ => permissions.next) (fun _ => permissions.id)
  have qIndex : reg q 9 = s.mem.read64 (ptr + 24) := (selected indexValid).1
  have qSlot : reg q 10 = ptr := (selected indexValid).2
  have frameQ : ScanFrame s q := ⟨liveQ.trans running.symm, memQ, spQ, vecQ,
    fun r n9 n10 n11 _ _ => keepQ r n9 n10 n11⟩
  have lengthQ : (List.map (site base)
      (if reg s 9 = -1 then [22, 23] else [22, 23, 24, 25, 26, 27, 28])).length = 7 := by
    simp only [indexValid, if_false, List.length_map]
    rfl
  change Path base stop ((if reg s 9 = -1 then [22, 23] else [22, 23, 24, 25, 26, 27, 28]).map
    (site base)) s q at hQ
  change q.pc = site base (if reg s 9 = -1 then 69 else
    if s.mem.read64 (ptr + 32) = -1 then 22 else 29) at pcQ
  rw [if_neg indexValid] at pcQ
  by_cases missing : s.mem.read64 (ptr + 32) = -1
  · have none : pending = false := by
      change ((s.mem.read64 (ptr + 32) != -1) && _) = false
      rw [missing]
      rfl
    exact ⟨_, q, hQ, by omega, by rw [none]; exact pcQ.trans (by rw [if_pos missing]; rfl), qIndex, frameQ⟩
  have headQ : q.pc = site base 29 := pcQ.trans (by rw [if_neg missing])
  have codeQ : Loaded base q.mem := memQ.symm ▸ loaded
  have flagsQ : q.mem.canRead (reg q 10 + 48) 8 = true := by
    rw [qSlot, memQ]
    exact permissions.flags
  obtain ⟨u, hU, pcU, liveU, memU, spU, vecU, flagsU, keepU⟩ :=
    fetched_stream_control base stop q codeQ liveQ headQ inside flagsQ
  let flags := s.mem.read64 (ptr + 48)
  let control := flags &&& 0x600 != 0
  have qMode : reg q 2 = reg s 2 := keepQ 2 (by decide) (by decide) (by decide)
  have uIndex : reg u 9 = s.mem.read64 (ptr + 24) := (keepU 9 (by decide)).trans qIndex
  have knownFlags : q.mem.read64 (q.readReg64 (.gpr 10) + 48) = flags := by
    rw [show q.readReg64 (.gpr 10) = ptr from qSlot, memQ]
  rw [knownFlags, show q.readReg64 .x2 = reg s 2 from qMode] at pcU
  rw [knownFlags] at hU flagsU
  change u.pc = site base (if control then 65 else if reg s 2 = 0 then 53 else 33) at pcU
  change Path base stop ((if control then [29, 30, 31] else [29, 30, 31, 32]).map
    (site base)) q u at hU
  have frameU : ScanFrame s u := frameQ.trans
    ⟨liveU.trans liveQ.symm, memU, spU, vecU, fun r _ _ n11 _ _ => keepU r n11⟩
  have lengthU : (List.map (site base) (if control then [29, 30, 31] else [29, 30, 31, 32])).length ≤ 4 := by
    rw [List.length_map]
    split <;> decide
  have pre := hQ.append hU
  have p :
      pending = (control || if reg s 2 = 0 then heuristicBody (stream s.mem ptr) else
        sendableBody (connection s.mem (reg s 1)) (stream s.mem ptr)) := by
    unfold pending slotPending
    have assigned : (s.mem.read64 (ptr + 32) != (-1 : Word)) = true := by
      change Bool.not (s.mem.read64 (ptr + 32) == (-1 : Word)) = true
      rw [show (s.mem.read64 (ptr + 32) == (-1 : Word)) = false from beq_eq_false_iff_ne.mpr missing]
      rfl
    change ((s.mem.read64 (ptr + 32) != (-1 : Word)) && _) = _
    simp only [assigned, Bool.true_and]
    rfl
  by_cases yes : control = true
  ·
    refine ⟨_, u, pre, by rw [List.length_append]; omega, ?_, uIndex, frameU⟩
    rw [p, yes, Bool.true_or]
    simpa only [yes, if_true] using pcU
  have hCtl : control = false := Bool.eq_false_iff.mpr yes
  rw [p, hCtl, Bool.false_or]
  have memS := frameU.2.1
  have slotU : reg u 10 = ptr := (keepU 10 (by decide)).trans qSlot
  have connU : reg u 1 = reg s 1 := frameU.2.2.2.2 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have codeU : Loaded base u.mem := memS.symm ▸ loaded
  have allow (off : Word) (n : Nat) (h : s.mem.canRead (ptr + off) n = true) :
      u.mem.canRead (u.readReg64 (.gpr 10) + off) n = true := by
    rwa [show u.readReg64 (.gpr 10) = ptr from slotU, memS]
  by_cases mode : reg s 2 = 0
  · have headU : u.pc = site base 53 := by simpa only [hCtl, Bool.false_eq_true, if_false, mode, if_true] using pcU
    obtain ⟨pcs, t, hT, boundT, pcT, liveT, memT, spT, vecT, regsT⟩ :=
      fetched_heuristic_work base stop u codeU liveU headU inside
        (allow 128 1 permissions.lost) (allow 104 8 permissions.sent) (allow 96 8 permissions.written)
    refine ⟨_, t, pre.append hT, by simp only [List.length_append]; omega, ?_,
      (regsT 9 (by decide) (by decide) (by decide)).trans uIndex, ?_⟩
    · rw [if_pos mode]
      rw [flagsU, show u.readReg64 (.gpr 10) = ptr from slotU, memS] at pcT
      simpa only [heuristicBody, stream, flags, low_byte] using pcT
    · exact frameU.trans ⟨liveT.trans liveU.symm, memT, spT, vecT, fun r _ _ n11 n12 n13 => regsT r n11 n12 n13⟩
  have headU : u.pc = site base 33 := by simpa only [hCtl, Bool.false_eq_true, if_false, mode] using pcU
  have connSent : u.mem.canRead (u.readReg64 .x1 + 2120) 8 = true := by
    rw [show u.readReg64 .x1 = reg s 1 from connU, memS]
    exact credit.sent
  have connLimit : u.mem.canRead (u.readReg64 .x1 + 2112) 8 = true := by
    rw [show u.readReg64 .x1 = reg s 1 from connU, memS]
    exact credit.limit
  obtain ⟨pcs, t, hT, boundT, pcT, frameT⟩ :=
    fetched_sendable_work base stop u codeU liveU headU inside
      (allow 128 1 permissions.lost) (allow 104 8 permissions.sent)
      (allow 96 8 permissions.written) (allow 120 8 permissions.credit) connSent connLimit
  refine ⟨_, t, pre.append hT, by simp only [List.length_append]; omega, ?_,
    (frameT.2.2.2.2 9 (by decide) (by decide) (by decide)).trans uIndex, ?_⟩
  · rw [if_neg mode]
    rw [flagsU, show u.readReg64 (.gpr 10) = ptr from slotU,
      show u.readReg64 .x1 = reg s 1 from connU, memS] at pcT
    simpa only [sendableBody, connection, stream, flags, low_byte] using pcT
  · exact frameU.trans ⟨frameT.1, frameT.2.1, frameT.2.2.1, frameT.2.2.2.1,
      fun r _ _ n11 n12 n13 => frameT.2.2.2.2 r n11 n12 n13⟩

inductive ReadableSlots (mem : Memory) (table : Word) : Word → List Word → Prop where
  | end : ReadableSlots mem table (-1) []
  | next {slot tail} :
      slot ≠ -1 → SlotReadable mem (slotAddress table slot) →
      ReadableSlots mem table (mem.read64 (slotAddress table slot + 24)) tail →
      ReadableSlots mem table slot (slot :: tail)

/-- A finite readable chain bounds the number of fetched iterations, even
when every live stream is skipped and the sentinel supplies the result. -/
theorem fetched_walk (base stop : Word) (mem : Memory) (table conn mode : Word)
    {index : Word} {slots : List Word} (linked : ReadableSlots mem table index slots)
    (inside : ∀ i < words.length, site base i ≠ stop)
    (credit : ConnectionCreditReadable mem conn) (s : State)
    (loaded : Loaded base s.mem) (running : s.status = .Running)
    (entry : s.pc = site base 22) (stride : reg s 4 = 352)
    (memory : s.mem = mem) (tableReg : reg s 0 = table) (connReg : reg s 1 = conn)
    (modeReg : reg s 2 = mode) (slotReg : reg s 9 = index) :
    let pending := slots.any (fun slot => slotPending mem conn mode (slotAddress table slot))
    ∃ pcs t, Path base stop pcs s t ∧ pcs.length ≤ 29 * slots.length + 2 ∧
      t.pc = site base (if pending then 65 else 69) ∧ ScanFrame s t := by
  intro pending
  induction linked generalizing s with
  | «end» =>
    obtain ⟨t, path, pc, live, memT, spT, vecT, _, regsT⟩ :=
      fetched_slot base stop s loaded running entry inside stride
        (fun h => False.elim (h slotReg)) (fun h => False.elim (h slotReg))
    change Path base stop ((if reg s 9 = -1 then [22, 23] else [22, 23, 24, 25, 26, 27, 28]).map
      (site base)) s t at path
    change t.pc = site base (if reg s 9 = -1 then 69 else _) at pc
    rw [if_pos slotReg] at path pc
    exact ⟨_, t, path, by change 2 ≤ 2; decide, pc,
      ⟨live.trans running.symm, memT, spT, vecT, fun r h9 h10 h11 _ _ => regsT r h9 h10 h11⟩⟩
  | @next index tail valid read next ih =>
    have validReg : reg s 9 ≠ -1 := fun h => valid (slotReg.symm.trans h)
    have readReg : SlotReadable s.mem (slotAddress (reg s 0) (reg s 9)) := by
      rwa [memory, tableReg, slotReg]
    have creditReg : ConnectionCreditReadable s.mem (reg s 1) := by rwa [memory, connReg]
    obtain ⟨pcs, t, path, bound, pc, tIndex, frame⟩ :=
      fetched_iteration base stop s loaded running entry inside stride validReg readReg creditReg
    rw [slotReg, tableReg, memory, connReg, modeReg] at pc
    rw [slotReg, tableReg, memory] at tIndex
    let hit := slotPending mem conn mode (slotAddress table index)
    change t.pc = site base (if hit then 65 else 22) at pc
    by_cases found : hit = true
    · refine ⟨pcs, t, path, ?_, ?_, frame⟩
      · have n : 1 ≤ (index :: tail).length := by simp
        omega
      · change t.pc = site base (if (hit || _) then 65 else 69)
        simp only [found, Bool.true_or, if_true]
        simpa only [found, if_true] using pc
    have headT : t.pc = site base 22 := pc.trans (by rw [if_neg found])
    have hframe := frame.2.2.2.2
    have keep (r : BitVec 5) (h9 : r ≠ 9) (h10 : r ≠ 10) (h11 : r ≠ 11)
        (h12 : r ≠ 12) (h13 : r ≠ 13) := hframe r h9 h10 h11 h12 h13
    obtain ⟨rest, u, pathRest, boundRest, pcRest, frameRest⟩ :=
      ih t (frame.2.1.symm ▸ loaded) (frame.1.trans running) headT
        ((keep 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans stride)
        (frame.2.1.trans memory)
        ((keep 0 (by decide) (by decide) (by decide) (by decide) (by decide)).trans tableReg)
        ((keep 1 (by decide) (by decide) (by decide) (by decide) (by decide)).trans connReg)
        ((keep 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans modeReg) tIndex
    refine ⟨_, u, path.append pathRest, ?_, ?_, frame.trans frameRest⟩
    · rw [List.length_append, List.length_cons]
      omega
    · change u.pc = site base (if (hit || _) then 65 else 69)
      simpa only [Bool.eq_false_iff.mpr found, Bool.false_or] using pcRest

def connectionAddress (s : State) : Word := reg s 0 + s.mem.read64 (reg s 1)
def selectedMode (s : State) : Word := s.mem.read64 (reg s 2)
def streamTable (s : State) : Word := reg s 0 + s.mem.read64 (reg s 0 + 928)
def firstSlot (s : State) : Word := s.mem.read64 (connectionAddress s + 2184)

def entryPending (s : State) (slots : List Word) : Bool :=
  let c := connection s.mem (connectionAddress s)
  let mode := selectedMode s
  (mode == 0 || (c.state == 2 && c.keys &&& 6 == 2)) &&
    (c.flags &&& 0x61c0 != 0 || c.retire != -1 ||
      slots.any (fun i => slotPending s.mem (connectionAddress s) mode (slotAddress (streamTable s) i)))

structure EntryReadable (s : State) : Prop where
  offset : s.mem.canRead (reg s 1) 8 = true
  mode : s.mem.canRead (reg s 2) 8 = true
  connState : s.mem.canRead (connectionAddress s + 8) 8 = true
  sendFlags : s.mem.canRead (connectionAddress s + 1336) 8 = true
  flags : s.mem.canRead (connectionAddress s + 72) 8 = true
  retire : s.mem.canRead (connectionAddress s + 224) 8 = true
  table : s.mem.canRead (reg s 0 + 928) 8 = true
  head : s.mem.canRead (connectionAddress s + 2184) 8 = true
  credit : ConnectionCreditReadable s.mem (connectionAddress s)

def PrefixFrame (s t : State) : Prop :=
  t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
    reg t 3 = reg s 3 ∧ ∀ r : BitVec 5, r ≥ 18 → reg t r = reg s r

theorem PrefixFrame.trans {s t u : State} (a : PrefixFrame s t) (b : PrefixFrame t u) :
    PrefixFrame s u :=
  ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.1.trans a.2.2.2.1,
    b.2.2.2.2.1.trans a.2.2.2.2.1, fun r hr => (b.2.2.2.2.2 r hr).trans (a.2.2.2.2.2 r hr)⟩

private theorem fetched_tail (base stop : Word) (s q : State) (slots : List Word)
    (inside : ∀ i < words.length, site base i ≠ stop) (loaded : Loaded base s.mem)
    (run : s.status = .Running) (perms : EntryReadable s)
    (linked : ReadableSlots s.mem (streamTable s) (firstSlot s) slots)
    (entry : q.pc = site base 11) (frame : PrefixFrame s q)
    (stateReg : reg q 0 = reg s 0) (connReg : reg q 1 = connectionAddress s)
    (modeReg : reg q 2 = selectedMode s)
    (allowed : (selectedMode s == 0 || (((connection s.mem (connectionAddress s)).state == 2) &&
      (connection s.mem (connectionAddress s)).keys &&& 6 == 2)) = true) :
    ∃ pcs t, Path base stop pcs q t ∧ pcs.length ≤ 29 * slots.length + 13 ∧
      t.pc = site base (if entryPending s slots then 65 else 69) ∧ PrefixFrame s t := by
  have memQ := frame.2.1
  have readQ (off : Word) (ok : s.mem.canRead (connectionAddress s + off) 8 = true) :
      q.mem.canRead (reg q 1 + off) 8 = true := by rwa [memQ, connReg]
  have tableQ : q.mem.canRead (reg q 0 + 928) 8 = true := by rw [memQ, stateReg]; exact perms.table
  obtain ⟨u, path, pc, live, memU, spU, vecU, scan, keep⟩ :=
    fetched_controls base stop q (memQ.symm ▸ loaded) (frame.1.trans run) entry inside
      (readQ 72 perms.flags) (readQ 224 perms.retire) tableQ (readQ 2184 perms.head)
  let ctrl := (s.mem.read64 (connectionAddress s + 72) &&& 0x61c0 != 0) ||
    s.mem.read64 (connectionAddress s + 224) != -1
  have small : ([11, 12, 13, 14] ++ (if (q.mem.read64 (q.readReg64 .x1 + 72) &&& 0x61c0 != 0) then []
      else [15, 16, 17] ++ if q.mem.read64 (q.readReg64 .x1 + 224) != -1 then [] else [18, 19, 20, 21])).length ≤ 11 := by
    split <;> simp
    split <;> decide
  rw [show q.readReg64 .x1 = connectionAddress s from connReg, memQ] at pc scan
  have frameU : PrefixFrame s u := frame.trans
    ⟨live.trans (frame.1.trans run).symm, memU, spU, vecU,
      keep 3 (by decide) (by decide) (by decide) (by decide),
      fun r h => keep r (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)⟩
  have outcome : entryPending s slots = (ctrl || slots.any (fun i =>
      slotPending s.mem (connectionAddress s) (selectedMode s) (slotAddress (streamTable s) i))) := by
    dsimp only [entryPending]
    rw [allowed]
    simp only [Bool.true_and, ctrl, connection, Bool.or_assoc]
  change u.pc = site base (if ctrl then 65 else 22) at pc
  by_cases hit : ctrl = true
  · refine ⟨_, u, path, ?_, ?_, frameU⟩
    · rw [List.length_map]; omega
    · simpa only [outcome, hit, Bool.true_or, if_true] using pc
  have miss := Bool.eq_false_iff.mpr hit
  have atU : u.pc = site base 22 := pc.trans (by change site base (if ctrl then 65 else 22) = _; simp [miss])
  obtain ⟨tblU, idxU, strideU⟩ := scan miss
  have tbl : reg u 0 = streamTable s := by
    rw [show q.readReg64 .x0 = reg s 0 from stateReg] at tblU
    exact tblU
  obtain ⟨pcs, t, rest, bound, pcT, fm⟩ := fetched_walk base stop s.mem (streamTable s)
    (connectionAddress s) (selectedMode s) linked inside perms.credit u
    (frameU.2.1.symm ▸ loaded) live atU strideU frameU.2.1 tbl
    ((keep 1 (by decide) (by decide) (by decide) (by decide)).trans connReg)
    ((keep 2 (by decide) (by decide) (by decide) (by decide)).trans modeReg) idxU
  refine ⟨_, t, path.append rest, ?_, ?_, frameU.trans ⟨fm.1, fm.2.1, fm.2.2.1, fm.2.2.2.1,
    fm.2.2.2.2 3 (by decide) (by decide) (by decide) (by decide) (by decide),
    fun r h => fm.2.2.2.2 r (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)⟩⟩
  · rw [List.length_append, List.length_map]; omega
  · simpa only [outcome, miss, Bool.false_or] using pcT

theorem fetched_prefix (base stop : Word) (s : State) (slots : List Word)
    (inside : ∀ i < words.length, site base i ≠ stop) (loaded : Loaded base s.mem)
    (run : s.status = .Running) (entry : s.pc = site base 0) (perms : EntryReadable s)
    (linked : ReadableSlots s.mem (streamTable s) (firstSlot s) slots) :
    ∃ pcs t, Path base stop pcs s t ∧ pcs.length ≤ 29 * slots.length + 24 ∧
      t.pc = site base (if entryPending s slots then 65 else 69) ∧ PrefixFrame s t := by
  obtain ⟨q, prologue, pcQ, liveQ, memQ, spQ, vecQ, stateQ, connQ, modeQ, outQ, keepQ⟩ :=
    fetched_prologue base stop s loaded run entry inside perms.offset perms.mode
  change q.pc = site base (if selectedMode s = 0 then 11 else 4) at pcQ
  change reg q 1 = connectionAddress s at connQ
  change reg q 2 = selectedMode s at modeQ
  have frameQ : PrefixFrame s q :=
    ⟨liveQ.trans run.symm, memQ, spQ, vecQ, outQ, fun r h => keepQ r (by bv_omega)⟩
  by_cases zero : selectedMode s = 0
  · obtain ⟨pcs, t, tail, bound, pc, frame⟩ := fetched_tail base stop s q slots inside loaded run
      perms linked (by simpa only [zero, if_true] using pcQ) frameQ stateQ connQ modeQ
      (by simp [zero])
    refine ⟨_, t, prologue.append tail, ?_, pc, frame⟩
    rw [List.length_append]
    change 4 + pcs.length ≤ _
    omega
  have readQ (off : Word) (ok : s.mem.canRead (connectionAddress s + off) 8 = true) :
      q.mem.canRead (reg q 1 + off) 8 = true := by rwa [memQ, connQ]
  obtain ⟨u, gate, pcU, liveU, memU, spU, vecU, keepU⟩ :=
    fetched_gate base stop q (memQ.symm ▸ loaded) liveQ
      (by simpa only [zero, if_false] using pcQ) inside (readQ 8 perms.connState)
      (readQ 1336 perms.sendFlags)
  have boundGate : (List.map (site base) ([4, 5, 6] ++
      if q.mem.read64 (q.readReg64 .x1 + 8) == 2 then [7, 8, 9, 10] else [])).length ≤ 7 := by
    rw [List.length_map]
    split <;> decide
  let c := connection s.mem (connectionAddress s)
  let passes := (c.state == 2 && c.keys &&& 6 == 2)
  rw [show q.readReg64 .x1 = connectionAddress s from connQ, memQ] at pcU
  change u.pc = site base (if passes then 11 else 69) at pcU
  have frameU : PrefixFrame s u := frameQ.trans
    ⟨liveU.trans liveQ.symm, memU, spU, vecU, keepU 3 (by decide),
      fun r h => keepU r (by bv_omega)⟩
  have modeZero : (selectedMode s == 0) = false := by simpa using zero
  by_cases hit : passes = true
  · obtain ⟨pcs, t, tail, bound, pc, frame⟩ := fetched_tail base stop s u slots inside loaded run
      perms linked (by simpa only [hit, if_true] using pcU) frameU
      ((keepU 0 (by decide)).trans stateQ) ((keepU 1 (by decide)).trans connQ)
      ((keepU 2 (by decide)).trans modeQ)
      (by change (selectedMode s == 0 || passes) = true; simp [hit])
    refine ⟨_, t, (prologue.append gate).append tail, ?_, pc, frame⟩
    simp only [List.length_append]
    change 4 + _ + pcs.length ≤ _
    omega
  have miss := Bool.eq_false_iff.mpr hit
  have outcome : entryPending s slots = false := by
    dsimp only [entryPending]
    change ((selectedMode s == 0 || passes) && _) = false
    simp only [modeZero, miss, Bool.false_or, Bool.false_and]
  refine ⟨_, u, prologue.append gate, ?_, ?_, frameU⟩
  · rw [List.length_append]
    change 4 + _ ≤ _
    omega
  · simpa only [outcome, miss, Bool.false_eq_true, if_false] using pcU

theorem fetched_invocation (base : Word) (s : State) (slots : List Word)
    (inside : ∀ i < words.length, site base i ≠ s.readReg64 .lr)
    (loaded : Loaded base s.mem) (run : s.status = .Running) (entry : s.pc = site base 0)
    (perms : EntryReadable s) (linked : ReadableSlots s.mem (streamTable s) (firstSlot s) slots)
    (out : s.mem.canWrite (reg s 3) 8 = true)
    (separate : ∀ i j, i < 4 * words.length → j < 8 →
      base + BitVec.ofNat 64 i ≠ reg s 3 + BitVec.ofNat 64 j) :
    ∃ pcs t, Path base (s.readReg64 .lr) pcs s t ∧ pcs.length ≤ 29 * slots.length + 28 ∧
      t.status = .Running ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.readReg64 .x0 = 0 ∧
      (∀ i : BitVec 5, i ≥ 18 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      t.vregs = s.vregs ∧ t.mem = s.mem.write64 (reg s 3) (if entryPending s slots then 1 else 0) := by
  obtain ⟨pcs, q, beforeExit, bound, pcQ, frame⟩ :=
    fetched_prefix base (s.readReg64 .lr) s slots inside loaded run entry perms linked
  let pending := entryPending s slots
  have memQ := frame.2.1
  have outQ : q.readReg64 .x3 = reg s 3 := frame.2.2.2.2.1
  have keepQ := frame.2.2.2.2.2
  have limits : start pending + (suffix pending).length ≤ words.length := by
    cases pending <;> decide +kernel
  have addr (i : Nat) : exitBase base pending + BitVec.ofNat 64 (4 * i) =
      site base (start pending + i) := by
    simp only [exitBase, site, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
  have startQ : q.pc = exitBase base pending := by
    change q.pc = site base (if pending then 65 else 69) at pcQ
    split at pcQ <;> rename_i h
    · have yes : pending = true := h
      simpa only [yes, exitBase, start, site] using pcQ
    · have no := Bool.eq_false_iff.mpr h
      simpa only [no, exitBase, start, site] using pcQ
  have prepared : ExitLoaded base pending q := by
    refine ⟨frame.1.trans run, startQ, ?_, ?_, ?_, ?_⟩
    · rwa [outQ, memQ]
    · intro i
      rw [addr, memQ]
      have h : start pending + i.val < words.length := by have := i.isLt; omega
      have fact := loaded ⟨start pending + i.val, h⟩
      simpa only [getElem!_pos words (start pending + i.val) h] using fact
    · intro i hi
      have same : q.readReg64 .lr = s.readReg64 .lr := keepQ 30 (by decide)
      rw [addr, same]
      exact inside _ (by omega)
    · intro i j hi hj
      rw [exitBase, BitVec.add_assoc, ← BitVec.ofNat_add, outQ]
      exact separate _ _ (by omega) hj
  obtain ⟨n, t, exit, limit, live, ret, sp, status, regs, vec, memory⟩ :=
    fetched_exit_effect base pending q prepared
  have sameLink : q.readReg64 .lr = s.readReg64 .lr := keepQ 30 (by decide)
  rw [sameLink] at exit
  exact ⟨pcs ++ n, t, beforeExit.append exit, by rw [List.length_append]; omega, live.trans (frame.1.trans run),
    ret.trans (keepQ 30 (by decide)), sp.trans frame.2.2.1, status,
    fun i hi => (regs i hi).trans (keepQ i hi), vec.trans frame.2.2.2.1,
    by rw [memory, memQ, outQ]⟩

#print axioms fetched_invocation

theorem read64_bytes (m : Memory) (address : Word) :
    m.read64 address = Quic.Expected.AppPending.read64 m.read8 address := by
  unfold Memory.read64 Quic.Expected.AppPending.read64
  rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
  simp only [List.foldl_cons, List.foldl_nil, Nat.reduceMul]
  generalize m.read8 (address + 0#64) = b0
  generalize m.read8 (address + 1#64) = b1
  generalize m.read8 (address + 2#64) = b2
  generalize m.read8 (address + 3#64) = b3
  generalize m.read8 (address + 4#64) = b4
  generalize m.read8 (address + 5#64) = b5
  generalize m.read8 (address + 6#64) = b6
  generalize m.read8 (address + 7#64) = b7
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  have positions : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨
    j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨
    j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j = 23 ∨
    j = 24 ∨ j = 25 ∨ j = 26 ∨ j = 27 ∨ j = 28 ∨ j = 29 ∨ j = 30 ∨ j = 31 ∨
    j = 32 ∨ j = 33 ∨ j = 34 ∨ j = 35 ∨ j = 36 ∨ j = 37 ∨ j = 38 ∨ j = 39 ∨
    j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 43 ∨ j = 44 ∨ j = 45 ∨ j = 46 ∨ j = 47 ∨
    j = 48 ∨ j = 49 ∨ j = 50 ∨ j = 51 ∨ j = 52 ∨ j = 53 ∨ j = 54 ∨ j = 55 ∨
    j = 56 ∨ j = 57 ∨ j = 58 ∨ j = 59 ∨ j = 60 ∨ j = 61 ∨ j = 62 ∨ j = 63 := by omega
  rcases positions with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [BitVec.getLsbD_append, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.getLsbD_zero,
      BitVec.getLsbD_of_ge, BitVec.zeroExtend, Nat.testBit_zero,
      Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, if_true, if_false, Bool.true_and, Bool.false_and,
      Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false, decide_true, decide_false] <;>
    (repeat first | rw [BitVec.getLsbD_append] | simp (config := {decide := true}))

private theorem read64_low_byte (m : Memory) (address : Word) :
    (m.read64 address).truncate 8 = m.read8 address := by
  unfold Memory.read64
  simp only [BitVec.add_zero]
  rw [BitVec.truncate, BitVec.setWidth_append]
  simp

set_option maxHeartbeats 800000 in
private theorem stream_fields
    (mode : Word) (c : Quic.Reference.AppPending.Connection)
    (s : Quic.Reference.AppPending.Stream) :
    (s.id != -1 && (s.flags &&& 0x600 != 0 ||
      if mode = 0 then heuristicBody s else sendableBody c s)) =
      if mode = 0 then Quic.Reference.AppPending.piggyback s
        else Quic.Reference.AppPending.ready c s := by
  simp only [Quic.Reference.AppPending.piggyback, Quic.Reference.AppPending.ready,
    Quic.Reference.AppPending.retransmit, Quic.Reference.AppPending.streamControl,
    Quic.Reference.AppPending.finWanted, Quic.Reference.AppPending.newBytes,
    Quic.Reference.AppPending.flag, Quic.Reference.AppPending.noSlot,
    heuristicBody, sendableBody, ← BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64),
    BitVec.truncate]
  generalize s.flags = flags
  generalize s.sent = sent
  generalize s.written = written
  generalize s.limit = limit
  generalize c.sent = connSent
  generalize c.limit = connLimit
  have finBits : (flags &&& 0x30 == 0x10) = (flags.getLsbD 4 && !flags.getLsbD 5) := by
    rw [Quic.AppPending.mask_bits flags 0x30 0x10 [(4,true),(5,false)] (by decide +kernel)]
    simp <;> rfl
  have diag : (flags &&& 0x1080 != 0) = (flags.getLsbD 12 || flags.getLsbD 7) := by
    rw [bne, Quic.AppPending.mask_bits flags 0x1080 0 [(12,false),(7,false)] (by decide +kernel)]
    simp <;> rfl
  have ctl : (flags &&& 0x600 != 0) = (flags.getLsbD 9 || flags.getLsbD 10) := by
    rw [bne, Quic.AppPending.mask_bits flags 0x600 0 [(9,false),(10,false)] (by decide +kernel)]
    simp <;> rfl
  rw [finBits, diag, ctl]
  by_cases selector : mode = 0
  · rw [if_pos selector, if_pos selector]
    simp only [Bool.or_assoc]
  · rw [if_neg selector, if_neg selector]
    by_cases same : sent = written
    · simp [same, Bool.or_assoc]
    · have unequal : (sent == written) = false := by simpa using same
      simp only [same, if_false, unequal, Bool.false_and, Bool.or_false]
      rw [show decide (sent < written ∧ sent < limit ∧ connSent < connLimit) =
        (decide (sent < written) && decide (sent < limit) && decide (connSent < connLimit)) by
          simp [Bool.and_assoc]]
      simp only [Bool.or_assoc]

private theorem streamDecision_matches (m : Memory) (conn mode ptr : Word) :
    slotPending m conn mode ptr =
      if mode = 0 then Quic.Reference.AppPending.piggyback
        (Quic.Expected.AppPending.stream m.read8 ptr)
      else Quic.Reference.AppPending.ready (Quic.Expected.AppPending.connection m.read8 conn)
        (Quic.Expected.AppPending.stream m.read8 ptr) := by
  let c := Quic.Expected.AppPending.connection m.read8 conn
  let s := Quic.Expected.AppPending.stream m.read8 ptr
  change _ = if mode = 0 then Quic.Reference.AppPending.piggyback s else Quic.Reference.AppPending.ready c s
  rw [← stream_fields]
  simp only [slotPending, s, c, Quic.Expected.AppPending.stream,
    Quic.Expected.AppPending.connection, ← read64_bytes, stream, connection,
    heuristicBody, sendableBody, low_byte, read64_low_byte]
  rfl

theorem entryPending_agrees (s : State) (slots : List Word) :
    (if entryPending s slots then 1 else 0 : Word) =
      Quic.Expected.AppPending.expected s.mem.read8 (reg s 0) (reg s 1) (reg s 2) slots := by
  unfold Quic.Expected.AppPending.expected Quic.Expected.AppPending.connectionAddress
    Quic.Expected.AppPending.tableAddress
  simp only [← read64_bytes]
  change _ = (if Quic.Reference.AppPending.pending
    (Quic.Expected.AppPending.connection s.mem.read8 (connectionAddress s))
    (slots.map (Quic.Expected.AppPending.stream s.mem.read8 ∘
      Quic.Expected.AppPending.slotAddress (streamTable s))) (selectedMode s) then 1 else 0)
  let c := Quic.Expected.AppPending.connection s.mem.read8 (connectionAddress s)
  have conn : connection s.mem (connectionAddress s) = c := by
    simp only [c, connection, Quic.Expected.AppPending.connection, ← read64_bytes]
  have gate : (c.state == 2 && c.keys &&& 6 == 2) = Quic.Reference.AppPending.established c := by
    have gate := Quic.AppPending.key_gate_agrees c
    rw [bne, bne, ← Bool.not_and] at gate
    simpa only [Bool.not_not] using congrArg Bool.not gate
  have ctl : (c.flags &&& 0x61c0 != 0 || c.retire != -1) = Quic.Reference.AppPending.control c :=
    Quic.AppPending.control_agrees c
  have any :
      (slots.any (fun i => slotPending s.mem (connectionAddress s) (selectedMode s)
        (slotAddress (streamTable s) i))) =
      (slots.map (Quic.Expected.AppPending.stream s.mem.read8 ∘
        Quic.Expected.AppPending.slotAddress (streamTable s))).any
        (if selectedMode s = 0 then Quic.Reference.AppPending.piggyback else
          Quic.Reference.AppPending.ready c) := by
    rw [List.any_map]
    apply congrArg (fun f => List.any slots f)
    funext i
    rw [streamDecision_matches]
    split <;> rfl
  simp only [entryPending, conn, gate, ← Bool.or_assoc, ctl, any]
  unfold Quic.Reference.AppPending.pending
  by_cases h : selectedMode s = 0
  · have mode : (selectedMode s == 0) = true := beq_iff_eq.mpr h
    simp only [mode, h, if_true, beq_self_eq_true, Bool.true_or, Bool.true_and, c]
  · have mode : (selectedMode s == 0) = false := by simpa using h
    simp only [mode, h, if_false, Bool.false_eq_true, Bool.false_or, c]

private theorem write64_at (m : Memory) (output value : Word) (i : Nat) (hi : i < 8) :
    (m.write64 output value).read8 (output + BitVec.ofNat 64 i) =
      (value >>> (i * 8)).truncate 8 := by
  have position : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases position with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, Memory.write8, Memory.read8, BitVec.extractLsb'] <;> rfl

private theorem write64_away (m : Memory) (output value address : Word)
    (apart : ∀ i, i < 8 → address ≠ output + BitVec.ofNat 64 i) :
    (m.write64 output value).read8 address = m.read8 address := by
  have away (i : Nat) (hi : i < 8) (current : Memory) (b : BitVec 8) :
      (current.write8 (output + BitVec.ofNat 64 i) b).read8 address = current.read8 address := by
    simp [Memory.write8, Memory.read8, apart i hi]
  simp only [Memory.write64]
  rw [away 7 (by decide),
    away 6 (by decide),
    away 5 (by decide),
    away 4 (by decide),
    away 3 (by decide),
    away 2 (by decide),
    away 1 (by decide),
    away 0 (by decide)]

theorem write64_bytes (m : Memory) (output value : Word) :
    (m.write64 output value).read8 = Quic.Expected.AppPending.write64 m.read8 output value := by
  funext address
  unfold Quic.Expected.AppPending.write64
  by_cases inside : (address - output).toNat < 8
  · rw [if_pos inside]
    have atByte : output + BitVec.ofNat 64 (address - output).toNat = address := by
      rw [BitVec.ofNat_toNat]
      bv_omega
    exact (congrArg (m.write64 output value).read8 atByte).symm.trans (write64_at m output value _ inside)
  · rw [if_neg inside]
    apply write64_away
    intro i hi eq
    apply inside
    rw [eq]
    have sub : output + BitVec.ofNat 64 i - output = BitVec.ofNat 64 i := by bv_omega
    rw [sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    · exact hi
    · omega

theorem readable_slots_expected (m : Memory) (table : Word) {index : Word} {slots : List Word}
    (chain : ReadableSlots m table index slots) :
    Quic.Expected.AppPending.Slots m.read8 table index slots := by
  induction chain with
  | «end» => exact .end
  | @next slot tail valid _ linked ih =>
    apply Quic.Expected.AppPending.Slots.next valid
    rwa [← read64_bytes]

theorem fetched_expected (base : Word) (s : State) (slots : List Word)
    (inside : ∀ i < words.length, site base i ≠ s.readReg64 .lr)
    (loaded : Loaded base s.mem) (run : s.status = .Running) (entry : s.pc = site base 0)
    (perms : EntryReadable s) (linked : ReadableSlots s.mem (streamTable s) (firstSlot s) slots)
    (out : s.mem.canWrite (reg s 3) 8 = true)
    (separate : ∀ i j, i < 4 * words.length → j < 8 →
      base + BitVec.ofNat 64 i ≠ reg s 3 + BitVec.ofNat 64 j) :
    ∃ count t, ExactSteps (program base) count s t ∧ count ≤ 29 * slots.length + 28 ∧
      t.status = .Running ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧
      (∀ i : BitVec 5, i ≥ 18 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) ∧
      t.vregs = s.vregs ∧ Quic.Expected.AppPending.Outcome s.mem.read8 t.mem.read8
        (reg s 0) (reg s 1) (reg s 2) (reg s 3) (t.readReg64 .x0) slots := by
  obtain ⟨n, t, steps, bound, live, pc, sp, status, regs, vec, mem⟩ :=
    fetched_invocation base s slots inside loaded run entry perms linked out separate
  refine ⟨n.length, t, steps.exact, bound, live, pc, sp, regs, vec, status, ?_⟩
  rw [mem, write64_bytes, entryPending_agrees]

#print axioms fetched_expected

end Quic.AppPending.ARM64
