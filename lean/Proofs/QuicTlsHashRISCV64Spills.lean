import Proofs.QuicTlsHashRISCV64Effects

/-! Stack allocation and indexed spills adapted from asm-discv5
Discv5BucketRISCV64Prologue and Discv5BucketRISCV64Spills. -/
noncomputable section
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
variable {profile : LinkProfile}

def saveIndex (i : Nat) : BitVec 5 :=
  ([1, 8, 9, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27] : List (BitVec 5))[i]!

def snapshot (s : RAMMachine) (i : Nat) : Address := (savedGpr s i).getD 0

theorem stack_nat {p : Placement} {s : RAMMachine} {base : Address} (e : EntryConditions p profile base s) :
    (frameBase s).toNat = (stackPointer s).toNat - 112 := by
  have lower := e.stackLower
  exact BitVec.toNat_sub_of_le (by change 112 ≤ (stackPointer s).toNat; omega)

theorem slot_aligned {p : Placement} {s : RAMMachine} {base : Address}
    (e : EntryConditions p profile base s) (i : Nat) (fit : i < 13) : (slotAddress s i).toNat % 8 = 0 := by
  have lower := e.stackLower
  have upper := (stackPointer s).isLt
  have aligned := e.stackAligned
  unfold slotAddress
  rw [offset_nat _ _ (by rw [stack_nat e]; omega), stack_nat e]
  omega

theorem slot_owned {p : Placement} {s : RAMMachine} {base : Address}
    (e : EntryConditions p profile base s) {i j : Nat} (fit : i < 13) (byte : j < 8) :
    callerWrites p s (p.physical (slotAddress s i) + BitVec.ofNat 64 j).toNat := by
  refine ⟨8 * i + j, by omega, ?_⟩
  rw [← e.platform.contiguous i fit j byte]
  unfold slotAddress
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem word_kept (s : RAMMachine) (addr v : Address) : Kept s (patchWord s addr v) := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s with
  | nil => exact Kept.refl s
  | cons i tail ih => exact (show Kept s (patchRAM s (addr + BitVec.ofNat 64 i)
      ((v >>> (8 * i)).setWidth 8)) from ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl,RetainsRAM.patchByte _ _ _⟩).trans (ih _)

theorem patch_frame {p : Placement} {s t : RAMMachine} {base : Address}
    (e : EntryConditions p profile base s) (h : Frame s t (callerWrites p s)) (i : Nat) (fit : i < 13) (v : Address) :
    Frame s (patchWord t (p.physical (slotAddress s i)) v) (callerWrites p s) := by
  refine ⟨h.1.trans (word_kept _ _ _), ?_⟩
  intro x apart
  have distinct : ∀ j < 8, x ≠ (p.physical (slotAddress s i) + BitVec.ofNat 64 j).toNat := by
    intro j hj eq
    exact apart (eq.symm ▸ slot_owned e fit hj)
  rw [patchWord_outside _ _ _ _ distinct]
  exact h.2 x apart

def spillMemory (place : Placement) (s : RAMMachine) : Nat → RAMMachine
  | 0 => s
  | n + 1 => patchWord (spillMemory place s n) (place.physical (slotAddress s n)) (snapshot s n)

def allocation (s : RAMMachine) (base : Address) : RAMMachine :=
  put (put (put s .nextPC (base + 2#64)) .x2 (frameBase s)) .PC (base + 2#64)

def slotPC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (2 + 2 * n)

def pushState (place : Placement) (s : RAMMachine) (base : Address) : Nat → RAMMachine
  | 0 => allocation s base
  | n + 1 =>
    let following := slotPC base (n + 1)
    let before := put (pushState place s base n) .nextPC following
    let stored := patchWord before (place.physical (slotAddress s n)) (snapshot s n)
    put stored .PC following

theorem prologue_frame {p : Placement} {s : RAMMachine} {base : Address}
    (e : EntryConditions p profile base s) (n : Nat) (fit : n ≤ 13) :
    Frame s (pushState p s base n) (callerWrites p s) := by
  induction n with
  | zero => exact frame_put (frame_put (frame_put (frame_refl s _) .nextPC _ (by decide))
      .x2 _ (by decide)) .PC _ (by decide)
  | succ n ih =>
    exact frame_put (patch_frame e (frame_put (ih (by omega)) .nextPC _ (by decide)) n (by omega) _)
      .PC _ (by decide)

def siteAt (profile : LinkProfile) (i : Fin 32) : Site := (sites profile)[i.val]'(by exact i.isLt)

theorem site_mem (profile : LinkProfile) (i : Fin 32) : siteAt profile i ∈ sites profile := List.getElem_mem i.isLt

theorem allocate_observed {place : Placement} {s : RAMMachine} {base : Address} (entry : EntryConditions place profile base s) :
    ObservedReplay profile base s (stackSaveTrace base (frameBase s) 0) (allocation s base) := by
  let next := put s .nextPC (base + 2#64)
  have sr : next.regs.get? .x2 = some (stackPointer s) :=
    (read_put_other _ _ _ _ (by decide)).trans entry.stackReg
  have readSP : (rX_bits (.Regidx 2#5)).run next = .ok (stackPointer s) next := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 (stackPointer s) sr]
  have effect : (scalar (.ITYPE (-112, .Regidx 2, .Regidx 2, .ADDI))).run next =
      .ok (.Retire_Success ()) (put next .x2 (frameBase s)) := by
    apply add_immediate _ _ _ _ readSP
    change (wX_bits (.Regidx 2) (stackPointer s + (-112#64))).run next = _
    rw [← BitVec.sub_eq_add_neg]
    rfl
  have nextPC : (put next .x2 (frameBase s)).regs.get? .nextPC = some (base + 2#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt profile 0).offset) := by
    change s.regs.get? .PC = some (base + 0#64)
    rw [BitVec.add_zero]
    exact entry.pc
  have execute : (scalar (siteAt profile 0).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt profile 0).offset +
        BitVec.ofNat 64 (siteAt profile 0).encoding.width)) =
      .ok (.Retire_Success ()) (put next .x2 (frameBase s)) := by
    change (scalar (.ITYPE (-112, .Regidx 2, .Regidx 2, .ADDI))).run
      (put s .nextPC (base + 0#64 + 2#64)) = _
    rw [BitVec.add_zero]
    exact effect
  apply retire_with_observation entry (frame_refl s _) (site_mem profile 0) pc execute nextPC
  change (⟨(s.regs.get? .PC).getD 0, ((allocation s base).regs.get? .PC).getD 0, 2, none⟩ : Observation) = _
  rw [entry.pc, show (allocation s base).regs.get? .PC = some (base + 2) from read_put _ _ _]
  rfl

theorem word_regs (s : RAMMachine) (addr v : Address) : (patchWord s addr v).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih _

theorem spill_regs (p : Placement) (s : RAMMachine) (n : Nat) : (spillMemory p s n).regs = s.regs := by
  induction n with
  | zero => rfl
  | succ n ih => exact (word_regs _ _ _).trans ih

theorem saved_put {s : RAMMachine} (r : Register) (val : RegisterType r) (i : Nat)
    (notSaved : r = .PC ∨ r = .nextPC ∨ r = .x2) : savedGpr (put s r val) i = savedGpr s i := by
  rcases notSaved with rfl | rfl | rfl <;>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
      exact read_put_other _ _ _ _ (by decide)
    | _ + 13 => rfl

private theorem run_saved_reg (s : RAMMachine) (i : Nat) (fit : i < 13) (v : Address)
    (known : savedGpr s i = some v) :
    (rX_bits (.Regidx (saveIndex i))).run s = .ok v s := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [savedGpr] at known <;>
    simp [saveIndex, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]
  · exact run_read s .x1 v known
  · exact run_read s .x8 v known
  · exact run_read s .x9 v known
  · exact run_read s .x18 v known
  · exact run_read s .x19 v known
  · exact run_read s .x20 v known
  · exact run_read s .x21 v known
  · exact run_read s .x22 v known
  · exact run_read s .x23 v known
  · exact run_read s .x24 v known
  · exact run_read s .x25 v known
  · exact run_read s .x26 v known
  · exact run_read s .x27 v known

private theorem saved_word_unchanged (s : RAMMachine) (addr value : Address) (i : Nat) :
    savedGpr (patchWord s addr value) i = savedGpr s i := by
  have same := word_regs s addr value
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    simp only [savedGpr, same]
  | _ + 13 => rfl

theorem saved_values_equal (p : Placement) (s : RAMMachine) (base : Address) (n i : Nat) :
    savedGpr (pushState p s base n) i = savedGpr s i := by
  induction n with
  | zero => simp only [pushState, allocation, saved_put .PC _ _ (.inl rfl),
      saved_put .x2 _ _ (.inr (.inr rfl)), saved_put .nextPC _ _ (.inr (.inl rfl))]
  | succ n ih => simp only [pushState, saved_put .PC _ _ (.inl rfl),
      saved_word_unchanged, saved_put .nextPC _ _ (.inr (.inl rfl)), ih]

theorem snapshot_ready {p : Placement} {s : RAMMachine} {base : Address} (entry : EntryConditions p profile base s)
    (current : RAMMachine) (i : Nat) (fit : i < 13)
    (agrees : savedGpr current i = savedGpr s i) :
    (rX_bits (.Regidx (saveIndex i))).run current = .ok (snapshot s i) current := by
  obtain ⟨value, known⟩ := entry.saved i fit
  have valueEq : snapshot s i = value := by simp [snapshot, known]
  rw [valueEq]
  exact run_saved_reg current i fit value (agrees.trans known)

theorem spill_opcode (i : Nat) (fit : i < 13) :
    ∀ j : Fin 32, j.val = i + 1 →
      (siteAt profile j).offset = 2 + 2 * i ∧ (siteAt profile j).encoding.width = 2 ∧
      (siteAt profile j).scalar = .STORE (BitVec.ofNat 12 (8 * i), .Regidx (saveIndex i), .Regidx 2, 8) := by
  intro j index
  have same : j = (⟨i + 1, by omega⟩ : Fin 32) := Fin.ext index
  rw [same]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

theorem push_pc (place : Placement) (s : RAMMachine) (base : Address) (n : Nat) :
    (pushState place s base n).regs.get? .PC = some (slotPC base n) := by
  cases n <;> exact read_put _ _ _

theorem push_sp (place : Placement) (s : RAMMachine) (base : Address) (n : Nat) :
    (pushState place s base n).regs.get? .x2 = some (frameBase s) := by
  induction n with
  | zero =>
    unfold pushState allocation
    rw [read_put_other _ _ _ _ (by decide), read_put]
  | succ n ih =>
    unfold pushState
    rw [read_put_other _ _ _ _ (by decide), word_regs, read_put_other _ _ _ _ (by decide)]
    exact ih

private theorem word_mem (s t : RAMMachine) (addr value : Address) (same : s.mem = t.mem) :
    (patchWord s addr value).mem = (patchWord t addr value).mem := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s t with
  | nil => exact same
  | cons i rest ih =>
    apply ih _ _
    change s.mem.insert _ _ = t.mem.insert _ _
    rw [same]

theorem push_mem (place : Placement) (s : RAMMachine) (base : Address) (n : Nat) :
    (pushState place s base n).mem = (spillMemory place s n).mem := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (patchWord (put (pushState place s base n) .nextPC _) _ _).mem =
      (patchWord (spillMemory place s n) _ _).mem
    exact word_mem _ _ _ _ ih

theorem spill_observed {p : Placement} {s : RAMMachine} {base : Address}
    (entry : EntryConditions p profile base s) (n : Nat) (fit : n < 13) :
    ObservedReplay profile base (pushState p s base n)
      [⟨slotPC base n, slotPC base (n+1), 2, some (.write (slotAddress s n))⟩]
      (pushState p s base (n + 1)) := by
  let index : Fin 32 := ⟨n + 1, by omega⟩
  let here := pushState p s base n
  let advanced := put here .nextPC (slotPC base (n + 1))
  have ⟨offset, width, op⟩ := spill_opcode (profile := profile) n fit index rfl
  have sitePC : base + BitVec.ofNat 64 (siteAt profile index).offset = slotPC base n := by
    rw [offset]
    rfl
  have pc : here.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt profile index).offset) := by
    rw [sitePC]
    exact push_pc p s base n
  have next : slotPC base n + 2#64 = slotPC base (n + 1) := by
    unfold slotPC
    rw [BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (2 + 2 * n) + BitVec.ofNat 64 2) = _
    rw [← BitVec.ofNat_add, show 2 + 2 * n + 2 = 2 + 2 * (n + 1) by omega]
  have advancedFrame : Frame s advanced (allowedWrites p s) :=
    prefix_allowed (frame_put (prologue_frame entry n (by omega)) .nextPC _ (by decide))
  have pointer : advanced.regs.get? .x2 = some (frameBase s) := by
    change (put here .nextPC _).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact push_sp p s base n
  have snapshotRead : (rX_bits (.Regidx (saveIndex n))).run advanced = .ok (snapshot s n) advanced := by
    apply snapshot_ready entry advanced n fit
    change savedGpr (put here .nextPC _) n = _
    rw [saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact saved_values_equal p s base n n
  have imm (number : Nat) (small : number < 2048) :
      sign_extend (m := 64) (BitVec.ofNat 12 number) = BitVec.ofNat 64 number := by
    change (BitVec.ofNat 12 number).signExtend 64 = BitVec.ofNat 64 number
    have lb : (BitVec.ofNat 12 number).msb = false := by
      have reduced : (BitVec.ofNat 12 number).toNat = number := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      apply Bool.eq_false_iff.mpr
      intro high
      have ge := BitVec.msb_eq_true_iff_two_mul_ge.mp high
      rw [reduced] at ge
      omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false lb]
    exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  have aligned := slot_aligned entry n fit
  have wordEffect : (scalar (siteAt profile index).scalar).run advanced =
      .ok (.Retire_Success ()) (patchWord advanced (p.physical (slotAddress s n)) (snapshot s n)) := by
    rw [op]
    apply run_store_word _ _ (entry.platform.stackWrite advanced advancedFrame n fit) aligned pointer _ snapshotRead
    rw [imm (8 * n) (by omega)]
    rfl
  have effect : (scalar (siteAt profile index).scalar).run
      (put here .nextPC (base + BitVec.ofNat 64 (siteAt profile index).offset +
        BitVec.ofNat 64 (siteAt profile index).encoding.width)) =
      .ok (.Retire_Success ()) (patchWord advanced (p.physical (slotAddress s n)) (snapshot s n)) := by
    rw [sitePC, width]
    change (scalar (siteAt profile index).scalar).run (put here .nextPC (slotPC base n + 2#64)) = _
    rw [next]
    exact wordEffect
  have nextPC : (patchWord advanced (p.physical (slotAddress s n)) (snapshot s n)).regs.get? .nextPC =
      some (slotPC base (n + 1)) := by
    rw [word_regs]
    exact read_put _ _ _
  apply retire_with_observation entry (prefix_allowed (prologue_frame entry n (by omega)))
    (site_mem profile index) pc effect nextPC
  unfold observe
  rw [op, width, pc, sitePC, read_put]
  change (⟨some (slotPC base n) |>.getD 0, slotPC base (n+1), 2,
    some (.write (stackPointer here + (BitVec.ofNat 12 (8 * n)).signExtend 64))⟩ : Observation) = _
  unfold stackPointer
  rw [push_sp, show (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) from imm (8 * n) (by omega)]
  rfl

theorem pushes_observed {p : Placement} {s : RAMMachine} {base : Address}
    (e : EntryConditions p profile base s) (n : Nat) (fit : n ≤ 13) :
    ObservedReplay profile base s (stackSaveTrace base (frameBase s) n) (pushState p s base n) := by
  induction n with
  | zero => exact allocate_observed e
  | succ n ih => exact (ih (by omega)).trans (spill_observed e n (by omega))

end Quic.TlsHash.RISCV64
