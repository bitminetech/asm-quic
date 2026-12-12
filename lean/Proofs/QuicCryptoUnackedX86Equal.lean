import Expected.QuicCryptoUnackedX86_64Baseline
import Proofs.QuicCryptoUnackedX86Safety
import Proofs.QuicCryptoUnackedEqual

namespace Quic.CryptoUnacked.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem frameWork (base : Address) (b : Layout) (j i : Nat) (refs : List Bool) :
    (framesTrace base b j i refs).length ≤ 2 + 12 * refs.length := by
  induction refs generalizing i with
  | nil => simp [framesTrace, frameHeadTrace]
  | cons crypto rest ih =>
    have tail := ih (i+1)
    cases crypto <;> simp [framesTrace, frameTrace, frameHeadTrace, offsetTrace, frameTailTrace] <;> omega

theorem recordWork (base : Address) (b : Layout) {slots : Nat → Record}
    (well : WellFormed b slots) {j : Nat} (inside : j < b.count) :
    (recordTrace base b j (recordShape b.space (b.record slots j))).length +
      (recordAdvanceTrace base).length ≤ 85 := by
  let packet := b.record slots j
  change (recordTrace base b j (recordShape b.space packet)).length + _ ≤ _
  cases live : packet.live
  · simp [recordTrace, recordShape, recordAdvanceTrace, liveTrace, spaceTrace, selectedTrace, live]
  · by_cases space : packet.space = b.space
    · have limit := well.frameLimit j inside live space
      have bound := frameWork base b j 0 (packet.frames.map fun f => f.kind == 1)
      simp [List.length_map] at bound
      change packet.frames.length ≤ 6 at limit
      simp [recordTrace, recordShape, recordAdvanceTrace, liveTrace, spaceTrace, selectedTrace, live, space]
      omega
    · simp [recordTrace, recordShape, recordAdvanceTrace, liveTrace, spaceTrace, selectedTrace, live, space]

theorem recordsWork (base : Address) (b : Layout) {slots : Nat → Record}
    (well : WellFormed b slots) (rest : List Record) {j : Nat}
    (atIndex : (occupied b.head b.count b.capacity slots).drop j = rest) :
    (recordsTrace base b j (rest.map (recordShape b.space))).length ≤ 85 * rest.length := by
  induction rest generalizing j with
  | nil => simp [recordsTrace]
  | cons packet rest ih =>
    have len := congrArg List.length atIndex
    rw [List.length_drop, occupied_length, List.length_cons] at len
    have row : j < b.count := by omega
    have hn : j < (occupied b.head b.count b.capacity slots).length := by rwa [occupied_length]
    rw [List.drop_eq_getElem_cons hn, occupied_get] at atIndex
    obtain ⟨rfl, remaining⟩ := List.cons.inj atIndex
    have first := recordWork base b well row
    have tail := ih remaining
    simp only [List.map_cons, recordsTrace, List.length_append, List.length_cons]
    unfold Layout.record at first
    omega

theorem workFits {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s) :
    (entireTrace (key (os := os) l s)).length ≤ workBound s.layout.count := by
  let b := s.layout
  let all := occupied b.head b.count b.capacity s.slots
  have work := recordsWork l.actualEntry b h.wellFormed all List.drop_zero
  rw [occupied_length] at work
  simp [entireTrace, entryTrace, finishTrace, bodyTrace, key, publicKey, workBound]
  split
  · simp
    omega
  · simp [ringTrace]
    dsimp [b, all] at work
    omega

theorem allResults (os : OS) (l : Load os.profile) (s : Guest) (es : List Access) (t : Guest)
    (h : Loaded os l s) (r : (registered os).run l s es t) :
    es = entireTrace (key (os := os) l s) ∧
    t.machine.rip = returnPC l ∧ t.machine.ms = none ∧ t.machine.regs.rax = 0 ∧
    t.machine.regs.rsp = s.machine.regs.rsp + 8 ∧ preserved s.machine t.machine ∧
    t.machine.mem = (savedMemory s.machine).writeSize .q s.layout.result
      (expected s.layout s.sent s.slots).toBitVec := by
  obtain ⟨m, rfl, actual⟩ := r
  obtain ⟨w, run, pc, live, status, sp, keep, mem⟩ := replay h
  obtain ⟨rfl, rfl⟩ := deterministic actual run
  exact ⟨rfl, pc, live, status, sp, keep, mem⟩

private theorem writeByte (m : Mem) (a val : Address) (i : Fin 8) :
    (m.writeSize .q a val).read (address a i.val) =
      (EthLib.Base.ByteOrder.toLE 8 val.toNat)[i].toBitVec := by
  have hi : i.val < 8 := i.isLt
  change (m.writeN a val 8).read (a + BitVec.ofNat 64 i.val) =
    ((EthLib.Base.ByteOrder.toLE 8 val.toNat)[i.val]'hi).toBitVec
  rw [roundtrip_writeN_in _ _ _ _ _ hi (by decide)]
  simp only [EthLib.Base.ByteOrder.toLE, Vector.getElem_ofFn]
  rw [← BitVec.toNat_ushiftRight]
  rfl

theorem x86_equal (os : OS) : Baseline.Equal (requirements (registered os)) := by
  apply baseline (registered os)
  · intro l s es t h r
    obtain ⟨_, _, _, status, _, _, memory⟩ := allResults os l s es t h r
    refine ⟨status, ?_, trivial, ?_⟩
    · intro i
      change t.machine.mem.read (address s.layout.result i.val) = _
      rw [memory]
      exact writeByte _ _ _ i
    · intro addr outside stack
      change t.machine.mem.read addr = s.machine.mem.read addr
      rw [memory]
      let v := (expected s.layout s.sent s.slots).toBitVec
      change ((savedMemory s.machine).writeN s.layout.result v 8).read addr = _
      rw [writeN_other (savedMemory s.machine) s.layout.result addr v 8 (by
        intro j hj eq
        apply outside
        change s.layout.resultRegion.Contains addr
        rw [eq]
        exact byteInside h.wellFormed.resultValid hj)]
      apply writeN_other s.machine.mem (s.machine.regs.rsp - 8) addr s.machine.regs.rbx 8
      intro j hj eq
      apply stack
      change (stackRegion os.profile (key (os := os) l s)).Contains addr
      rw [stackFull, eq]
      exact byteInside (stackExtent h) (show j < 16 by omega)
  · intro l s es t h r
    have trace := (allResults os l s es t h r).1
    refine ⟨h.borrowed, ?_⟩
    rw [trace]
    exact fun _ inside => allowedTrace h inside
  · intro l s es t h r
    obtain ⟨_, pc, live, _, sp, kept, _⟩ := allResults os l s es t h r
    exact ⟨pc, live, sp, kept⟩
  · intro l s h
    obtain ⟨t, run, _⟩ := replay h
    exact ⟨entireTrace (key (os := os) l s), {s with machine := t}, t, rfl, run⟩
  · intro l s es t h r
    rw [(allResults os l s es t h r).1]
    exact workFits h
  · intro l l' s s' es es' t t' h h' r r' same
    rw [(allResults os l s es t h r).1, (allResults os l' s' es' t' h' r').1]
    exact congrArg entireTrace same
  · intro l s es t h r
    obtain ⟨_, _, _, _, _, kept, _⟩ := allResults os l s es t h r
    exact kept.2.2.1.symm

theorem linux_equal : LinuxExpected := x86_equal .linux
theorem macos_equal : MacosExpected := x86_equal .macos
theorem windows_equal : WindowsExpected := x86_equal .windows

end Quic.CryptoUnacked.X86_64
