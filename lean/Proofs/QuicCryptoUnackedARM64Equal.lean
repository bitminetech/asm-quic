import Proofs.QuicCryptoUnackedARM64Safety
import Proofs.QuicCryptoUnackedEqual

namespace Quic.CryptoUnacked.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem frameWork (base : Address) (b : Layout) (j i : Nat) (refs : List Bool) :
    (framesTrace base b j i refs).length ≤ 1 + 11 * refs.length := by
  induction refs generalizing i with
  | nil => simp [framesTrace]
  | cons crypto rest ih =>
    have tail := ih (i+1)
    cases crypto <;> simp [framesTrace, frameTrace] <;> omega

theorem recordWork (base : Address) (b : Layout) {slots : Nat → Record}
    (well : WellFormed b slots) {j : Nat} (inside : j < b.count) :
    (recordTrace base b j (recordShape b.space (b.record slots j))).length +
      (recordAdvanceTrace base).length ≤ 79 := by
  let packet := b.record slots j
  change (recordTrace base b j (recordShape b.space packet)).length + _ ≤ _
  cases live : packet.live
  · simp [recordTrace, recordShape, recordAdvanceTrace, live]
  · by_cases space : packet.space = b.space
    · have limit := well.frameLimit j inside live space
      have bound := frameWork base b j 0 (packet.frames.map fun f => f.kind == 1)
      simp [List.length_map] at bound
      change packet.frames.length ≤ 6 at limit
      simp [recordTrace, recordShape, recordAdvanceTrace, live, space]
      omega
    · simp [recordTrace, recordShape, recordAdvanceTrace, live, space]

theorem recordsWork (base : Address) (b : Layout) {slots : Nat → Record}
    (well : WellFormed b slots) (rest : List Record) {j : Nat}
    (atIndex : (occupied b.head b.count b.capacity slots).drop j = rest) :
    (recordsTrace base b j (rest.map (recordShape b.space))).length ≤ 79 * rest.length := by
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
  simp [entireTrace, key, publicKey, setupTrace, finishTrace, workBound]
  split
  · simp
    omega
  · simp [ringStartTrace]
    dsimp [b, all] at work
    omega

private theorem writeByte (m : Memory) (a val : Address) (i : Fin 8) :
    (m.write64 a val).read8 (address a i.val) =
      (EthLib.Base.ByteOrder.toLE 8 val.toNat)[i].toBitVec := by
  have hi : i.val < 8 := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 := by omega
  change (m.write64 a val).read8 (address a i.val) =
    ((EthLib.Base.ByteOrder.toLE 8 val.toNat)[i.val]'hi).toBitVec
  simp only [EthLib.Base.ByteOrder.toLE, Vector.getElem_ofFn]
  rw [← BitVec.toNat_ushiftRight]
  change (m.write64 a val).read8 (a + BitVec.ofNat 64 i.val) =
    (val >>> (8 * i.val)).setWidth 8
  rw [BitVec.setWidth_ushiftRight_eq_extractLsb]
  rcases cases with h | h | h | h | h | h | h | h <;> simp [h, Memory.read8, Memory.write64, Memory.write8] <;> bv_omega

theorem arm64_equal (os : OS) : Baseline.Equal (requirements (registered os)) := by
  apply baseline (registered os)
  · intro l s es t h r
    obtain ⟨_, _, _, status, _, memory⟩ := allResults os l s es t h r
    refine ⟨status, ?_, ?_, ?_⟩
    · intro i
      change t.machine.mem.read8 (address s.layout.result i.val) = _
      rw [memory]
      simpa using writeByte s.machine.mem s.layout.result (expected s.layout s.sent s.slots).toBitVec i
    · intro addr
      change t.machine.mem.perm addr = s.machine.mem.perm addr
      rw [memory]
      exact perm_write64 _ _ _ _
    · intro addr outside _
      change t.machine.mem.read8 addr = s.machine.mem.read8 addr
      rw [memory]
      apply read8_write64_other
      intro i hi eq
      exact outside (eq.symm ▸ byteInside h.wellFormed.resultValid hi)
  · intro l s es t h r
    have trace := (allResults os l s es t h r).1
    refine ⟨h.borrowed, ?_⟩
    rw [trace]
    exact fun _ inside => allowedTrace h inside
  · intro l s es t h r
    obtain ⟨_, pc, live, _, kept, _⟩ := allResults os l s es t h r
    exact ⟨pc, live, kept⟩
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
    obtain ⟨_, _, _, _, kept, _⟩ := allResults os l s es t h r
    change t.machine.trace = s.machine.trace
    have equal := congrArg (fun q : Machine => q.trace) kept.2
    exact equal

theorem linux_equal : LinuxExpected := arm64_equal .linux
theorem macos_equal : MacosExpected := arm64_equal .macos
theorem windows_equal : WindowsExpected := arm64_equal .windows

end Quic.CryptoUnacked.ARM64
