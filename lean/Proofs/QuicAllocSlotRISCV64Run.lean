import Proofs.QuicAllocSlotRISCV64Clear

namespace Quic.AllocSlot.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

def successMemory (a : Invocation) (p : Public) (offset : Nat) : RAMMachine :=
  let slot := p.table + BitVec.ofNat 64 offset
  patch (zeroWords a slot (p.stride / 8 - 1) (header a a.initial slot))
    (a.physical p.output) 8 (BitVec.ofNat 64 offset)

def finalMemory (a : Invocation) (p : Public) : RAMMachine :=
  match p.selected with
  | none => a.initial
  | some offset => successMemory a p offset

set_option maxHeartbeats 3000000 in
theorem performSuccess {a : Invocation} {load : Load .linuxRV} {s : RAMMachine} {i : Nat}
    (e : LoadedEntry load a) (head : ScanHead a load s i) (hi : i < (key load.actualEntry a).count)
    (free : let p := key load.actualEntry a
      available (tableBytes (bytes a a.initial) p.table.toNat) p.stride i = true) :
    let p := key load.actualEntry a
    ∃ t, Steps p.entry (successTrace p (i * p.stride)) s t ∧
      t.regs.get? .PC = some (returnPC load) ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (successMemory a p (i * p.stride)).mem ∧ ResidentFrame a.footprint a.initial t := by
  let p := key load.actualEntry a
  let b := load.actualEntry
  let slot := slotAt p i
  let n := p.stride / 8 - 1
  have support : supportedStride p.stride := e.leases.stride
  have words := supportedStride_words support
  have npos : 0 < n := by dsimp [n]; omega
  have width : n < p.stride / 8 := by dsimp [n]; omega
  have span : 8 * (n + 1) = p.stride := by dsimp [n]; omega
  obtain ⟨u, hdr, loc, rs, wide, hm⟩ := write_header e head hi free
  have start : At (a := a) load u (BodyEnd n) := by simpa [BodyEnd, Nat.ne_of_gt npos] using loc
  obtain ⟨c, clear, atC, regs, cm⟩ := clear_body e hi n width start rs (by rwa [span])
  let off := BitVec.ofNat 64 (i * p.stride)
  let d := regStep b 76 c 5 off
  have diff : slot - p.table = off := by
    unfold slot slotAt off
    rw [BitVec.add_comm]
    exact BitVec.add_sub_cancel _ _
  have r0 : Steps b [event p 76] c d ∧ At (a := a) load d 80 := by
    have h := one_sub e atC (by decide) (lhs := 5) (rhs := 10) (dst := 5)
      (by decide) (by decide) (by decide) _ _ regs.slot regs.base rfl
    rw [diff] at h
    exact h
  have dout : HasWord d 13 p.output := regStep_keeps regs.out (by decide) (by decide) (by decide)
  have scope : siteWrite p p.output 8 := Or.inl ⟨rfl, rfl⟩
  have align : p.output.toNat % 8 = 0 := e.leases.aligned p.output (by change p.output ∈ [p.table, p.countPtr, p.stridePtr, p.output]; simp)
  have r1 := one_store8 e r0.2 (by decide) (base := 13) (src := 5) (by decide) (by decide)
    p.output off p.output dout (word_set (by decide) _) 0 rfl (by change p.output + 0#64 = p.output; simp) scope align
  have seen : observe (address b 80) 80 d = event p 80 (some (.write, p.output, 8)) := by
    have out : d.regs.get? .x13 = some p.output := word_seen dout (by decide)
    simp only [observe, event, address, reg, out, Option.getD_some]
    rfl
  rw [seen] at r1
  let u := storeStep b 80 d (a.physical p.output) 8 off
  let v := regStep b 84 u 10 (0 + sign_extend (m := 64) (0 : BitVec 12))
  let t := jumpStep b 88 v (returnPC load)
  have r2 := one_addi e r1.2 (by decide) (src := 0) (dst := 10) (by decide) (by decide) 0 rfl 0 rfl
  have r3 := one_return e r2.2 (by decide) rfl
  refine ⟨t, ?_, r3.2.1, ?_, ?_, r3.2.2⟩
  · simpa only [successTrace, headerTrace, slot, slotAt, n, List.cons_append, List.nil_append,
      List.append_assoc] using steps_append hdr (steps_append clear
        (steps_append r0.1 (steps_append r1.1 (steps_append r2.1 r3.1))))
  · have word : HasWord t 10 ((0 : Address) + sign_extend (m := 64) (0 : BitVec 12)) :=
      jump_keeps (word_set (by decide) _) (by decide) (by decide)
    have got : t.regs.get? .x10 = some _ := word_seen word (by decide)
    exact got
  · change (patch c (a.physical p.output) 8 off).mem = _
    exact patch_mem_congr (cm.trans (zeroWords_congr hm slot n)) _ 8 _

set_option maxHeartbeats 3000000 in
theorem performFailure {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}
    (e : LoadedEntry load a) (head : ScanHead a load s (key load.actualEntry a).count) :
    let p := key load.actualEntry a
    ∃ t, Steps p.entry [event p 12, event p 92, event p 96] s t ∧
      t.regs.get? .PC = some (returnPC load) ∧ t.regs.get? .x10 = some 1 ∧
      t.mem = a.initial.mem ∧ ResidentFrame a.footprint a.initial t := by
  let p := key load.actualEntry a
  let b := load.actualEntry
  have zero : HasWord s 11 0 := by simpa only [Nat.sub_self] using head.count
  have target : address b 12 + sign_extend (m := 64) (80 : BitVec 13) = address b 92 := by
    change b + 12#64 + 80#64 = b + 92#64
    bv_omega
  have r0 : Steps b [event p 12] s (jumpStep b 12 s (address b 92)) ∧
      At (a := a) load (jumpStep b 12 s (address b 92)) 92 :=
    one_branch e (dest := 92) head.live (by decide) (src := 11) (by decide) 0 zero 80 true rfl target (by decide)
  let v := regStep b 92 (jumpStep b 12 s (address b 92)) 10 (0 + sign_extend (m := 64) (1 : BitVec 12))
  let t := jumpStep b 96 v (returnPC load)
  have r1 := one_addi e r0.2 (by decide) (src := 0) (dst := 10) (by decide) (by decide) 0 rfl 1 rfl
  have r2 := one_return e r1.2 (by decide) rfl
  refine ⟨t, steps_append r0.1 (steps_append r1.1 r2.1), r2.2.1, ?_, head.mem, r2.2.2⟩
  have word : HasWord t 10 ((0 : Address) + sign_extend (m := 64) (1 : BitVec 12)) :=
    jump_keeps (word_set (by decide) _) (by decide) (by decide)
  have got : t.regs.get? .x10 = some _ := word_seen word (by decide)
  exact got

set_option maxHeartbeats 3000000 in
theorem callPresent {a : Invocation} {load : Load .linuxRV} (e : LoadedEntry load a) :
    let p := key load.actualEntry a
    ∃ t, Steps p.entry (trace p) a.initial t ∧ t.regs.get? .PC = some (returnPC load) ∧
      t.regs.get? .x10 = some (status p.selected).toBitVec ∧ t.mem = (finalMemory a p).mem ∧
      ResidentFrame a.footprint a.initial t := by
  let p := key load.actualEntry a
  have sel : p.selected = select (tableBytes (bytes a a.initial) p.table.toNat) p.count p.stride := by
    simp only [p, key, publicKey]
  obtain ⟨s, pre, head⟩ := preload e
  cases hsel : p.selected with
  | none =>
    have full := (select_none_iff (tableBytes (bytes a a.initial) p.table.toNat) p.count p.stride).mp
      (sel.symm.trans hsel)
    obtain ⟨u, scan, next⟩ := scan_prefix e p.count head (by change 0 + p.count ≤ p.count; omega) (fun i _ hi => full i (by simpa using hi))
    obtain ⟨t, run, pc, result, mem, frame⟩ := performFailure e (by simpa only [Nat.zero_add] using next)
    refine ⟨t, ?_, pc, ?_, ?_, frame⟩
    · change Steps p.entry (trace p) a.initial t
      unfold trace
      rw [hsel]
      simpa only [Option.map_none, Option.getD_none, List.append_assoc] using
        steps_append pre (steps_append scan run)
    · rw [hsel, result]
      rfl
    · rwa [finalMemory, hsel]
  | some offset =>
    obtain ⟨i, loc, bound, free, prior⟩ := select_spec _ _ _ _ (sel.symm.trans hsel)
    have iEq : (p.selected.map (· / p.stride)).getD p.count = i := by
      rw [hsel, loc]
      change i * p.stride / p.stride = i
      rw [Nat.mul_comm, Nat.mul_div_cancel_left _ (supportedStride_pos e.leases.stride)]
    obtain ⟨u, scan, next⟩ := scan_prefix e i head (by change 0 + i ≤ p.count; omega) (fun j _ hj => prior j (by simpa using hj))
    obtain ⟨t, run, pc, result, mem, frame⟩ := performSuccess e
      (by simpa only [Nat.zero_add] using next) bound free
    refine ⟨t, ?_, pc, ?_, ?_, frame⟩
    · change Steps p.entry (trace p) a.initial t
      unfold trace
      rw [iEq, hsel, loc]
      simpa only [List.append_assoc] using steps_append pre (steps_append scan run)
    · rw [hsel, result]
      rfl
    · rw [mem, finalMemory, hsel, loc]

theorem callExists {a : Invocation} {load : Load .linuxRV} (e : LoadedEntry load a) :
    let p := key load.actualEntry a
    ∃ t, Steps p.entry (trace p) a.initial t ∧ t.regs.get? .PC = some (returnPC load) ∧
      reg t .x10 = (status p.selected).toBitVec ∧ t.mem = (finalMemory a p).mem ∧
      ResidentFrame a.footprint a.initial t := by
  obtain ⟨t,path,pc,written,mem,frame⟩ := callPresent e
  exact ⟨t,path,pc,by simp only [reg,written,Option.getD_some],mem,frame⟩

end Quic.AllocSlot.RISCV64
