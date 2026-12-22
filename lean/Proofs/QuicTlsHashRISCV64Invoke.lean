import Proofs.QuicTlsHashRISCV64Spills

noncomputable section
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
variable {profile : LinkProfile}

def withOutput (p : Placement) (s : RAMMachine) (base : Address) : RAMMachine :=
  let u := pushState p s base 13
  put (put (put u .nextPC (base + 32)) .x11 (tlsPointer s + 616)) .PC (base + 32)

def prepared (p : Placement) (s : RAMMachine) (base : Address) : RAMMachine :=
  put (put (put (withOutput p s base) .nextPC (base + 36)) .x10 (tlsPointer s + 704)) .PC (base + 36)

def entered (p : Placement) (s : RAMMachine) (base : Address) : RAMMachine :=
  let u := put (prepared p s base) .nextPC (base + 40)
  put (put (put u .nextPC (target profile base)) .x1 (base + 40)) .PC (target profile base)

private theorem push_x10 (p : Placement) (s : RAMMachine) (base : Address) (n : Nat) :
    (pushState p s base n).regs.get? .x10 = s.regs.get? .x10 := by
  induction n with
  | zero =>
    simp only [pushState, allocation, read_put_other _ _ .x10 _ (by decide : Register.x10 ≠ .PC),
      read_put_other _ _ .x10 _ (by decide : Register.x10 ≠ .x2),
      read_put_other _ _ .x10 _ (by decide : Register.x10 ≠ .nextPC)]
  | succ n ih =>
    simp only [pushState, read_put_other _ _ .x10 _ (by decide : Register.x10 ≠ .PC),
      word_regs, read_put_other _ _ .x10 _ (by decide : Register.x10 ≠ .nextPC), ih]

private theorem put_read10 (s : RAMMachine) (v : Address) (h : s.regs.get? .x10 = some v) :
    (rX_bits (.Regidx 10)).run s = .ok v s := by
  simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read s .x10 v h

theorem output_frame {p : Placement} {base : Address} {s : RAMMachine} (e : EntryConditions p profile base s) :
    Frame s (withOutput p s base) (callerWrites p s) :=
  frame_put (frame_put (frame_put (prologue_frame e 13 (by decide)) .nextPC _ (by decide))
    .x11 _ (by decide)) .PC _ (by decide)

theorem prepared_frame {p : Placement} {base : Address} {s : RAMMachine} (e : EntryConditions p profile base s) :
    Frame s (prepared p s base) (callerWrites p s) :=
  frame_put (frame_put (frame_put (output_frame e) .nextPC _ (by decide))
    .x10 _ (by decide)) .PC _ (by decide)

theorem entered_frame {p : Placement} {base : Address} {s : RAMMachine} (e : EntryConditions p profile base s) :
    Frame s (entered (profile := profile) p s base) (callerWrites p s) :=
  frame_put (frame_put (frame_put (frame_put (prepared_frame e) .nextPC _ (by decide))
    .nextPC _ (by decide)) .x1 _ (by decide)) .PC _ (by decide)

private theorem stage_output {p : Placement} {base : Address} {s : RAMMachine} (e : EntryConditions p profile base s) :
    ObservedReplay profile base (pushState p s base 13) [⟨base + 28, base + 32, 4, none⟩] (withOutput p s base) := by
  let u := pushState p s base 13
  let a := put u .nextPC (base + 32)
  have h : a.regs.get? .x10 = some (tlsPointer s) := by
    rw [read_put_other _ _ _ _ (by decide)]
    exact (push_x10 _ _ _ _).trans e.inputReg
  have effect : (scalar (.ITYPE (616, .Regidx 10, .Regidx 11, .ADDI))).run a =
      .ok (.Retire_Success ()) (put a .x11 (tlsPointer s + 616)) :=
    add_immediate _ _ _ _ (put_read10 a _ h) rfl
  have next : (put a .x11 (tlsPointer s + 616)).regs.get? .nextPC = some (base + 32) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  apply retire_with_observation e (prefix_allowed (prologue_frame e 13 (by decide)))
    (site_mem profile 14) (push_pc _ _ _ _) _ next
  · change (⟨(u.regs.get? .PC).getD 0, ((withOutput p s base).regs.get? .PC).getD 0, 4, none⟩ : Observation) = _
    rw [show u.regs.get? .PC = some (base + 28) from push_pc _ _ _ _,
      show (withOutput p s base).regs.get? .PC = some (base + 32) from read_put _ _ _]
    rfl
  · change (scalar (.ITYPE (616, .Regidx 10, .Regidx 11, .ADDI))).run
      (put u .nextPC (base + 28#64 + 4#64)) = _
    rw [BitVec.add_assoc]
    exact effect

private theorem stage_input {p : Placement} {base : Address} {s : RAMMachine} (e : EntryConditions p profile base s) :
    ObservedReplay profile base (withOutput p s base) [⟨base + 32, base + 36, 4, none⟩] (prepared p s base) := by
  let u := withOutput p s base
  let a := put u .nextPC (base + 36)
  have h : a.regs.get? .x10 = some (tlsPointer s) := by
    unfold a u withOutput
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide), push_x10]
    exact e.inputReg
  have effect : (scalar (.ITYPE (704, .Regidx 10, .Regidx 10, .ADDI))).run a =
      .ok (.Retire_Success ()) (put a .x10 (tlsPointer s + 704)) :=
    add_immediate _ _ _ _ (put_read10 a _ h) rfl
  have next : (put a .x10 (tlsPointer s + 704)).regs.get? .nextPC = some (base + 36) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  apply retire_with_observation e (prefix_allowed (output_frame e)) (site_mem profile 15) (read_put _ _ _) _ next
  · change (⟨(u.regs.get? .PC).getD 0, ((prepared p s base).regs.get? .PC).getD 0, 4, none⟩ : Observation) = _
    rw [show u.regs.get? .PC = some (base + 32) from read_put _ _ _,
      show (prepared p s base).regs.get? .PC = some (base + 36) from read_put _ _ _]
    rfl
  · change (scalar (.ITYPE (704, .Regidx 10, .Regidx 10, .ADDI))).run
      (put u .nextPC (base + 32#64 + 4#64)) = _
    rw [BitVec.add_assoc]
    exact effect

private theorem stage_jal {p : Placement} {base : Address} {s : RAMMachine} (e : EntryConditions p profile base s) :
    ObservedReplay profile base (prepared p s base) [⟨base + 36, target profile base, 4, none⟩] (entered (profile := profile) p s base) := by
  let u := prepared p s base
  let a := put u .nextPC (base + 40)
  let b := put (put a .nextPC (target profile base)) .x1 (base + 40)
  have pc : a.regs.get? .PC = some (base + 36) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have fall : a.regs.get? .nextPC = some (base + 40) := read_put _ _ _
  have targetEven : Sail.BitVec.access (target profile base) 0 = 0#1 := by
    have extent := e.codeExtent
    have aligned := e.baseAligned
    apply halfword_aligned_of_toNat
    cases profile
    · rw [show target .priorLinux base = base + BitVec.ofNat 64 0x7b80 from by
          unfold target; rw [BitVec.add_assoc]; rfl, offset_nat _ _ (by
          change base.toNat + 36 + 0x7b5c < 2^64 at extent; omega)]
      omega
    · rw [show target .linux base = base + BitVec.ofNat 64 0x7ba0 from by
          unfold target; rw [BitVec.add_assoc]; rfl, offset_nat _ _ (by
          change base.toNat + 36 + 0x7b7c < 2^64 at extent; omega)]
      omega
    · rw [show target .current base = base + BitVec.ofNat 64 0xb990 from by
          unfold target; rw [BitVec.add_assoc]; rfl, offset_nat _ _ (by
          change base.toNat + 36 + 0xb96c < 2^64 at extent; omega)]
      omega
  have compressed := (e.platform.cpuProfile a
    (prefix_allowed (frame_put (prepared_frame e) .nextPC _ (by decide)))).1
  have effect : (scalar (.JAL (jalOffset profile, .Regidx 1))).run a =
      .ok (.Retire_Success ()) b :=
    jump_link (jalOffset profile) (base + 36) (base + 40) pc fall targetEven compressed
  have next : b.regs.get? .nextPC = some (target profile base) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  apply retire_with_observation e (prefix_allowed (prepared_frame e)) (site_mem profile 16)
    (show u.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt profile 16).offset) from read_put _ _ _)
    (by
      change (scalar (.JAL (jalOffset profile, .Regidx 1))).run
        (put u .nextPC (base + 36#64 + 4#64)) = .ok (.Retire_Success ()) b
      rw [BitVec.add_assoc]
      exact effect) next
  change (⟨(u.regs.get? .PC).getD 0, ((put b .PC (target profile base)).regs.get? .PC).getD 0, 4, none⟩ : Observation) = _
  rw [show u.regs.get? .PC = some (base + 36) from read_put _ _ _, read_put]
  rfl

theorem observed_to_callee {p : Placement} {base : Address} {s : RAMMachine} (e : EntryConditions p profile base s) :
    ObservedReplay profile base s (stackSaveTrace base (frameBase s) 13 ++ callTrace profile base)
      (entered (profile := profile) p s base) := by
  have suffix := ((stage_output e).trans (stage_input e)).trans (stage_jal e)
  exact (pushes_observed e 13 (by decide)).trans suffix

theorem replay_to_callee {p : Placement} {base : Address} {s : RAMMachine} (e : EntryConditions p profile base s) :
    Replay profile base s 17 (entered (profile := profile) p s base) :=
  (observed_to_callee e).replay

end Quic.TlsHash.RISCV64
