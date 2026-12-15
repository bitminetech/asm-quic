import Expected.QuicSetLossTimerRFCARM64LossScan
import Proofs.QuicSetLossTimerRFCARM64LossIteration
import Proofs.QuicSetLossTimerRFCARM64FirstSpace

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event observe)
open Quic.PTOPeriod (apart connectionSize)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (frameImage frameRead statePerm subApart write64_readOutside word_roundtrip)

set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

def InsideFrame (s : State) (writes : List (Word × Word)) : Prop :=
  ∀ p ∈ writes, ∃ n : Nat, n+8 ≤ 80 ∧ p.1 = frame s + BitVec.ofNat 64 n

theorem firstInside (s : State) : InsideFrame s (initialSpaceWords s) := by
  intro p member
  simp only [initialSpaceWords, prefixStores, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by decide, by simp⟩
  · exact ⟨8, by decide, rfl⟩
  · exact ⟨16, by decide, rfl⟩
  · exact ⟨24, by decide, rfl⟩
  · exact ⟨32, by decide, rfl⟩
  · exact ⟨40, by decide, rfl⟩
  · exact ⟨64, by decide, rfl⟩
  · exact ⟨48, by decide, rfl⟩
  · exact ⟨56, by decide, rfl⟩

theorem addInside (s : State) (writes : List (Word × Word)) (i : Word)
    (inside : InsideFrame s writes) : InsideFrame s (writes ++ stackWords s i) := by
  intro p member
  rcases List.mem_append.mp member with first | second
  · exact inside p first
  · simp only [stackWords, List.mem_cons, List.not_mem_nil, or_false] at second
    rcases second with rfl | rfl
    · exact ⟨48, by decide, rfl⟩
    · exact ⟨56, by decide, rfl⟩

theorem slotSeparate {s : State} {p : Word} {n : Nat} (sep : apart p n (frame s) 80)
    {j : Nat} (bound : j + 8 ≤ 80) : apart p n (frame s + BitVec.ofNat 64 j) 8 := by
  simpa only [BitVec.add_zero] using subApart sep (i := 0) (j := j) (m := n) (n := 8) (by omega) bound

theorem intactImage {s : State} {base : Word} {ws : List (BitVec 32)} {writes : List (Word × Word)}
    (inside : InsideFrame s writes)
    (code : ∀ i : Fin ws.length, let a := addr base i; a.toNat % 4 = 0 ∧
      s.mem.canExec a 4 = true ∧ s.mem.read32 a = ws[i.val])
    (sep : apart base (4*ws.length) (frame s) 80) :
    ∀ i : Fin ws.length, let a := addr base i; a.toNat % 4 = 0 ∧
      (applyStackWords s writes).canExec a 4 = true ∧
      (applyStackWords s writes).read32 a = ws[i.val] := by
  apply frameImage _ _ code
  intro slot member
  obtain ⟨n, bound, eq⟩ := inside slot member
  rw [eq]
  exact slotSeparate sep bound

theorem originalRead {s : State} (writes : List (Word × Word)) (address : Word)
    (inside : InsideFrame s writes) (sep : apart address 8 (frame s) 80) :
    (applyStackWords s writes).read64 address = s.mem.read64 address := by
  unfold applyStackWords
  suffices ok : ∀ m : Memory, (writes.foldl (fun m (p, v) => m.write64 p v) m).read64 address =
      m.read64 address from ok s.mem
  induction writes with
  | nil => intro m; rfl
  | cons head tail step =>
    intro m
    obtain ⟨j, bound, eq⟩ := inside head (by simp)
    change (tail.foldl _ (m.write64 head.1 head.2)).read64 address = _
    rw [step (fun q member => inside q (by simp [member]))]
    exact write64_readOutside _ _ _ _ (eq ▸ slotSeparate sep bound)

private theorem connectionSlot (s : State) (index : Fin 3)
    (sep : apart (ptr s 0) connectionSize (frame s) 80) :
    apart (packetLossAddress (ptr s 0) (BitVec.ofNat 64 index)) 8 (frame s) 80 := by
  have n : (Quic.Space.Registered.result (BitVec.ofNat 64 index) + spaceLossOffset).toNat + 8 ≤
      connectionSize := by
    have h := index.isLt
    have cases : index.val = 0 ∨ index.val = 1 ∨ index.val = 2 := by omega
    obtain ⟨k, hk⟩ := index
    dsimp at cases ⊢
    rcases cases with rfl | rfl | rfl <;> decide +kernel
  simpa only [packetLossAddress, BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.add_zero] using
    subApart sep (i := (Quic.Space.Registered.result (BitVec.ofNat 64 index) + spaceLossOffset).toNat)
      (j := 0) (m := 8) (n := 80) n (by decide)

theorem frameAligned (s : State) (align : s.sp.toNat % 16 = 0) :
    (frame s).toNat % 16 = 0 := by
  unfold frame
  rw [BitVec.toNat_sub]
  have h := s.sp.isLt
  change (2 ^ 64 - 80 + s.sp.toNat) % 2 ^ 64 % 16 = 0
  omega

private theorem oneIteration (base : Word) (s u : State) (entry : LossScanEntry base s)
    (writes : List (Word × Word)) (inside : InsideFrame s writes) (index : Fin 3)
    (atLookup : u.pc = addr base 8) (running : u.status = .Running)
    (stack : u.sp = frame s) (conn : ptr u 19 = ptr s 0) (counter : ptr u 20 = BitVec.ofNat 64 index)
    (mem : u.mem = applyStackWords s writes) :
    ∃ t, LinkedFetched base u (laterLossTrace base (frame s) (ptr s 0) (BitVec.ofNat 64 index)) t ∧
      t.pc = addr base (if index.val < 2 then 8 else 21) ∧ t.status = .Running ∧
      t.sp = frame s ∧ ptr t 19 = ptr s 0 ∧ ptr t 20 = BitVec.ofNat 64 (index.val + 1) ∧
      ptr t 21 = earlier (s.mem.read64 (packetLossAddress (ptr s 0) (BitVec.ofNat 64 index))) (ptr u 21) ∧
      t.mem = applyStackWords s (writes ++ stackWords s (BitVec.ofNat 64 index)) := by
  let ix := BitVec.ofNat 64 index
  have field : lossAt u = packetLossAddress (ptr s 0) ix := by
    unfold lossAt packetLossAddress
    rw [conn, counter]
  let fieldAddr := packetLossAddress (ptr s 0) ix
  have sep : apart fieldAddr 8 (frame s) 80 := connectionSlot s index entry.connectionSeparate
  have timerImage : HasImage base u.mem := by
    rw [mem]
    exact intactImage inside entry.image entry.codeSeparation
  have calleeImage : Quic.Space.ARM64.HasImage (spaceBase base) u.mem := by
    rw [mem]
    exact intactImage inside entry.calleeImage entry.calleeSeparate
  have ok : Quic.Space.Registered.validIndex (ptr u 20) := by
    rw [counter]
    unfold Quic.Space.Registered.validIndex
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := index.isLt; omega)]
    exact index.isLt
  have aligned : u.sp.toNat % 16 = 0 := by rw [stack]; exact frameAligned s entry.stackAlignment
  have readable (addr : Word) (h : s.mem.canRead addr 8 = true) : u.mem.canRead addr 8 = true := by
    rw [mem]
    exact frameRead _ _ _ _ h
  have writable (addr : Word) (h : s.mem.canWrite addr 8 = true) : u.mem.canWrite addr 8 = true := by
    rw [mem, applyStackWords, statePerm]
    exact h
  have lookup : LookupEntry .loss base u := by
    refine ⟨timerImage, calleeImage, atLookup, running, ok, aligned, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stack]; exact readable _ entry.slotRead
    · rw [stack]; exact writable _ (entry.frameWritable 6)
    · rw [stack]; exact writable _ (entry.frameWritable 7)
    · rw [stack]; exact slotSeparate entry.codeSeparation (j := 48) (by decide)
    · rw [stack]; exact slotSeparate entry.calleeSeparate (j := 48) (by decide)
    · rw [stack]; exact slotSeparate entry.calleeSeparate (j := 56) (by decide)
  have e : LossIterationEntry base u := by
    refine ⟨lookup, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stack]; exact slotSeparate entry.codeSeparation (j := 56) (by decide)
    · rw [stack]; exact readable _ entry.slotOutputRead
    · rw [field]; exact readable _ (entry.lossRead index)
    · rw [field, stack]; exact slotSeparate sep (j := 48) (by decide)
    · rw [field, stack]; exact slotSeparate sep (j := 56) (by decide)
  obtain ⟨t, ran, dest, alive, tsp, memOut, tconn, tindex, min⟩ :=
    loss_iteration_schedule_equal base u e
  have word := originalRead writes fieldAddr inside sep
  rw [field, mem, word] at min
  rw [counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := index.isLt; omega)] at dest
  rw [counter] at tindex
  change ptr t 20 = BitVec.ofNat 64 index + BitVec.ofNat 64 1 at tindex
  rw [← BitVec.ofNat_add] at tindex
  rw [lookupMemory, stack, counter, mem] at memOut
  rw [stack, conn, counter] at ran
  refine ⟨t, ran, dest, alive, tsp.trans stack, tconn.trans conn, tindex, min, ?_⟩
  rw [memOut]
  unfold applyStackWords
  rw [List.foldl_append]
  rfl

private theorem firstMemoryOutput (s : State) :
    (applyStackWords s (initialSpaceWords s)).read64 (frame s + 56) = 344 := by
  rw [applyStackWords, initialSpaceWords, List.foldl_append]
  exact word_roundtrip _ _ _

private theorem packetLossAddressReference (s : State) (space : Space) :
    packetLossAddress (ptr s 0) space.id =
      Quic.SetLossTimer.spaceBase (ptr s 0) space + spaceLossOffset := by
  unfold packetLossAddress Quic.SetLossTimer.spaceBase
  have exactOffset : Quic.Space.Registered.result space.id =
      BitVec.ofNat 64 (Quic.Space.offset space.layout) := by
    cases space <;> decide +kernel
  rw [exactOffset]

private theorem foldUnset (w : Word) : earlier w unset = w := by
  unfold earlier
  have bound := w.isLt
  have max : unset.toNat = 2^64-1 := by decide
  by_cases h : w.toNat < unset.toNat
  · exact if_pos h
  · rw [if_neg h]
    apply BitVec.eq_of_toNat_eq
    omega

theorem loss_scan_schedule_equal : LossScanScheduleExpected := by
  intro base s entry
  obtain ⟨start, ret, prologue, leaf, pc, running, stack, _, conn, index, incumbent, memory, inArg, outArg⟩ :=
    first_space_pointers_equal base s entry.toFirstSpaceEntry
  let writes := initialSpaceWords s
  have inside := firstInside s
  have frameMem : ret.mem = applyStackWords s writes := by
    rw [memory]
    unfold writes applyStackWords initialSpaceWords
    rw [List.foldl_append]
    rfl
  have readable : ret.mem.canRead (ret.sp+56) 8 = true := by
    rw [stack, frameMem]
    exact frameRead _ _ _ _ entry.slotOutputRead
  have m : ret.mem.read64 (ret.sp+56) = 344 := by
    rw [stack, frameMem]
    exact firstMemoryOutput s
  have addrEq : lossReadAddress ret = packetLossAddress (ptr s 0) 0 := by
    unfold lossReadAddress packetLossAddress
    rw [conn, m]
    rfl
  let initialLoss := packetLossAddress (ptr s 0) 0
  have value : ret.mem.read64 (lossReadAddress ret) = s.mem.read64 initialLoss := by
    rw [addrEq, frameMem]
    exact originalRead writes initialLoss inside (connectionSlot s 0 entry.connectionSeparate)
  have firstEntry : LossStepEntry base ret := by
    refine ⟨?_, pc, running, ?_, ?_, readable, ?_⟩
    · rw [frameMem]; exact intactImage inside entry.image entry.codeSeparation
    · rw [stack]; exact frameAligned s entry.stackAlignment
    · rw [index]; decide
    · rw [addrEq, frameMem]
      exact frameRead _ _ _ _ (entry.lossRead 0)
  obtain ⟨u, first, uPC, uRunning, uStack, uMem, uConn, uIndex, uMin⟩ :=
    loss_step_equal base ret firstEntry
  rw [index] at uPC uIndex
  rw [value, incumbent, foldUnset] at uMin
  have uFrame := uStack.trans stack
  have uConn' := uConn.trans conn
  have uMem' := uMem.trans frameMem
  obtain ⟨a, ranA, aPC, aRunning, aStack, aConn, aIndex, aMinimum, aMemory⟩ :=
    oneIteration base s u entry writes inside 1 uPC uRunning uFrame uConn' uIndex uMem'
  obtain ⟨t, ranB, tPC, tRunning, tStack, tConn, tIndex, tMin, tMem⟩ :=
    oneIteration base s a entry (writes ++ stackWords s 1) (addInside s writes 1 inside) 2
      aPC aRunning aStack aConn aIndex aMemory
  have execution : LinkedFetched base s (lossScanTrace base s) t := by
    have initial := LinkedFetched.timer prologue
      (LinkedFetched.space leaf (LinkedFetched.timer first (LinkedFetched.done u)))
    simpa only [List.append_nil, List.append_assoc, lossScanTrace, stack_space_trace base (frame s) start inArg outArg,
      lossStepTrace, stack, addrEq, publicLossRead] using (initial.append ranA).append ranB
  refine ⟨t, execution, tPC, tRunning, tStack, tConn, tIndex, ?_, tMem⟩
  rw [tMin, aMinimum, uMin]
  change earlier (s.mem.read64 (packetLossAddress (ptr s 0) Space.application.id))
    (earlier (s.mem.read64 (packetLossAddress (ptr s 0) Space.handshake.id))
      (s.mem.read64 (packetLossAddress (ptr s 0) Space.initial.id))) = _
  rw [packetLossAddressReference, packetLossAddressReference, packetLossAddressReference]
  rfl

theorem loss_scan_equal : LossScanExpected := by
  intro base s e
  obtain ⟨t, executed, ok⟩ := loss_scan_schedule_equal base s e
  exact ⟨_, t, executed, rfl, ok⟩

end Quic.SetLossTimer.RFC9002.ARM64
