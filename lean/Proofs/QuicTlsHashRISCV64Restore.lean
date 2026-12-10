import Proofs.QuicTlsHashRISCV64Readback

/-! Indexed stack-slot reloads adapted from asm-discv5
Discv5BucketRISCV64Restore. -/
noncomputable section
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
variable {profile : LinkProfile}

def destination (i : Nat) : Register :=
  ([.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Register)[i]?.getD .x1

theorem destination_type (i : Nat) : RegisterType (destination i) = Address := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl

def restoreValue (s : RAMMachine) (i : Nat) (v : Address) : RAMMachine :=
  put s (destination i) (cast (destination_type i).symm v)

private theorem destination_allowed (i : Nat) : volatile (destination i) = true := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl

private theorem destination_other (i : Nat) (r : Register)
    (other : r = .PC ∨ r = .nextPC ∨ r = .x2 ∨ r = .x10) : r ≠ destination i := by
  rcases other with rfl | rfl | rfl | rfl <;>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
    | _ + 13 => simp [destination]

private theorem restore_other (s : RAMMachine) (i : Nat) (v : Address) (r : Register)
    (other : r = .PC ∨ r = .nextPC ∨ r = .x2 ∨ r = .x10) :
    (restoreValue s i v).regs.get? r = s.regs.get? r :=
  read_put_other _ _ _ _ (destination_other i r other)

private theorem restore_write (s : RAMMachine) (i : Nat) (v : Address) (fit : i < 13) :
    (wX_bits (.Regidx (saveIndex i)) v).run s = .ok () (restoreValue s i v) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => omega

private theorem saved_read (s : RAMMachine) (i : Nat) (fit : i < 13) :
    savedGpr s i = (s.regs.get? (destination i)).map (cast (destination_type i)) := by
  have identity (h : Address = Address) (x : Option Address) : x = x.map (cast h) := by
    cases x <;> rfl
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact identity _ _
  | _ + 13 => omega

private theorem destination_inj {i j : Nat} (a : i < 13) (b : j < 13) (same : destination i = destination j) : i = j := by
  have finite : ∀ i j : Fin 13, destination i = destination j → i = j := by decide
  exact congrArg Fin.val (finite ⟨i, a⟩ ⟨j, b⟩ same)

private theorem restore_saved (s : RAMMachine) (i j : Nat) (value : Address) (fi : i < 13) (fj : j < 13) :
    savedGpr (restoreValue s i value) j = (if j = i then some value else savedGpr s j) := by
  by_cases hit : j = i
  · subst j
    rw [if_pos rfl, saved_read _ i fi, restoreValue, read_put]
    simp
  · rw [if_neg hit, saved_read _ j fj, saved_read _ j fj, restoreValue, read_put_other]
    exact fun eq => hit (destination_inj fj fi eq)

def restorePC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (40 + 2 * n)

def restored (initial start : RAMMachine) (base : Address) : Nat → RAMMachine
  | 0 => start
  | n + 1 => put (restoreValue (put (restored initial start base n) .nextPC (restorePC base (n + 1))) n
      (snapshot initial n)) .PC (restorePC base (n + 1))

theorem restore_opcode (i : Nat) (fit : i < 13) :
    ∀ j : Fin 32, j.val = 17 + i →
      (siteAt profile j).offset = 40 + 2 * i ∧ (siteAt profile j).encoding.width = 2 ∧
        (siteAt profile j).scalar = .LOAD (BitVec.ofNat 12 (8 * i), .Regidx 2, .Regidx (saveIndex i), false, 8) := by
  intro j index
  have same : j = (⟨17 + i, by omega⟩ : Fin 32) := Fin.ext index
  rw [same]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact ⟨rfl, rfl, rfl⟩
  | _ + 13 => omega

theorem restored_frame {p : Placement} {s start : RAMMachine} {base : Address} (frame : Frame s start (allowedWrites p s))
    (n : Nat) : Frame s (restored s start base n) (allowedWrites p s) := by
  induction n with
  | zero => exact frame
  | succ n ih =>
    exact frame_put (frame_put (frame_put ih .nextPC _ (by decide)) (destination n) _
      (destination_allowed n)) .PC _ (by decide)

theorem restored_mem (s start : RAMMachine) (base : Address) (n : Nat) : (restored s start base n).mem = start.mem := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem restored_pc {s start : RAMMachine} {base : Address} (known : start.regs.get? .PC = some (restorePC base 0))
    (n : Nat) : (restored s start base n).regs.get? .PC = some (restorePC base n) := by
  cases n
  · exact known
  · exact read_put _ _ _

theorem restored_keep (s start : RAMMachine) (base : Address) (n : Nat) (r : Register)
    (other : r = .x2 ∨ r = .x10) : (restored s start base n).regs.get? r = start.regs.get? r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold restored
    rcases other with rfl | rfl
    · rw [read_put_other _ _ _ _ (by decide), restore_other _ _ _ _ (.inr (.inr (.inl rfl))),
        read_put_other _ _ _ _ (by decide), ih]
    · rw [read_put_other _ _ _ _ (by decide), restore_other _ _ _ _ (.inr (.inr (.inr rfl))),
        read_put_other _ _ _ _ (by decide), ih]

theorem restored_saved {p : Placement} {s start : RAMMachine} {base : Address} (entry : EntryConditions p profile base s)
    (n i : Nat) (limit : n ≤ 13) (hit : i < n) : savedGpr (restored s start base n) i = savedGpr s i := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold restored
    rw [saved_put .PC _ _ (.inl rfl), restore_saved _ _ _ _ (by omega) (by omega)]
    by_cases atEnd : i = n
    · rw [if_pos atEnd, ← atEnd]
      obtain ⟨v, known⟩ := entry.saved i (by omega)
      simp [snapshot, known]
    · rw [if_neg atEnd, saved_put .nextPC _ _ (.inr (.inl rfl))]
      exact ih (by omega) (by omega)

theorem restore_observed {p : Placement} {s start : RAMMachine} {base : Address}
    (entry : EntryConditions p profile base s) (frame : Frame s start (allowedWrites p s)) (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (frameBase s)) (spilled : ∀ i < 112, start.mem[(p.physical (frameBase s + BitVec.ofNat 64 i)).toNat]? =
      (spillMemory p s 13).mem[(p.physical (frameBase s + BitVec.ofNat 64 i)).toNat]?)
    (n : Nat) (fit : n < 13) :
    ObservedReplay profile base (restored s start base n)
      [⟨restorePC base n, restorePC base (n+1), 2, some (.read (slotAddress s n))⟩]
      (restored s start base (n + 1)) := by
  let si : Fin 32 := ⟨17 + n, by omega⟩
  let here := restored s start base n
  let after := put here .nextPC (restorePC base (n + 1))
  obtain ⟨offset, width, op⟩ := restore_opcode (profile := profile) n fit si rfl
  have nextEq : restorePC base n + 2#64 = restorePC base (n + 1) := by
    unfold restorePC
    rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add,
      show 40 + 2 * n + 2 = 40 + 2 * (n + 1) by omega]
  have addressAt : (frameBase s) + (BitVec.ofNat 12 (8 * n)).signExtend 64 = slotAddress s n := by
    have imm : (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
      | _ + 13 => omega
    rw [imm]
    rfl
  have afterSP : after.regs.get? .x2 = some (frameBase s) :=
    (read_put_other _ _ _ _ (by decide)).trans ((restored_keep s start base n .x2 (.inl rfl)).trans stackReg)
  have afterFrame := frame_put (restored_frame (base := base) frame n)
    .nextPC (restorePC base (n + 1)) (by decide)
  have read := load_stack_word entry afterFrame n fit ((BitVec.ofNat 12 (8 * n)).signExtend 64) afterSP addressAt
  have mem : after.mem = start.mem := restored_mem s start base n
  have stored := saved_word (t := after) entry n fit (by rw [mem]; exact spilled)
  rw [stored] at read
  have effect := execute_stack_load _ _ _ read (restore_write after n (snapshot s n) fit)
  have effectExact : (scalar (siteAt profile si).scalar).run
      (put here .nextPC (base + BitVec.ofNat 64 (siteAt profile si).offset + BitVec.ofNat 64 (siteAt profile si).encoding.width)) =
      .ok (.Retire_Success ()) (restoreValue after n (snapshot s n)) := by
    rw [op, offset, width]
    change (scalar _).run (put here .nextPC (restorePC base n + 2#64)) = _
    rw [nextEq]
    exact effect
  have pc : here.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt profile si).offset) := by
    rw [offset]
    exact restored_pc atPC n
  have nextPC : (restoreValue after n (snapshot s n)).regs.get? .nextPC = some (restorePC base (n + 1)) :=
    (restore_other _ _ _ _ (.inr (.inl rfl))).trans (read_put _ _ _)
  apply retire_with_observation entry (restored_frame (base := base) frame n)
    (site_mem profile si) pc effectExact nextPC
  unfold observe
  rw [op, width, restored_pc atPC n, read_put]
  change (⟨(some (restorePC base n)).getD 0, restorePC base (n+1), 2,
    some (.read (stackPointer here + (BitVec.ofNat 12 (8 * n)).signExtend 64))⟩ : Observation) = _
  unfold stackPointer
  rw [(restored_keep s start base n .x2 (.inl rfl)).trans stackReg]
  change (⟨restorePC base n, restorePC base (n+1), 2,
    some (.read (frameBase s + (BitVec.ofNat 12 (8 * n)).signExtend 64))⟩ : Observation) = _
  rw [addressAt]

theorem restores_observed {p : Placement} {s start : RAMMachine} {base : Address}
    (entry : EntryConditions p profile base s) (frame : Frame s start (allowedWrites p s))
    (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (frameBase s))
    (spilled : ∀ i < 112, start.mem[(p.physical (frameBase s + BitVec.ofNat 64 i)).toNat]? =
      (spillMemory p s 13).mem[(p.physical (frameBase s + BitVec.ofNat 64 i)).toNat]?)
    (n : Nat) (fit : n ≤ 13) : ObservedReplay profile base start (stackRestoreTrace base (frameBase s) n) (restored s start base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    exact (ih (by omega)).trans (restore_observed entry frame atPC stackReg spilled n (by omega))

end Quic.TlsHash.RISCV64
