import Proofs.QuicTlsHashRISCV64Restore

/-! Stack release and return adapted from asm-discv5
Discv5BucketRISCV64Return. -/
noncomputable section
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
variable {profile : LinkProfile}

def deallocated (initial s : RAMMachine) (base : Address) : RAMMachine :=
  put (put (put s .nextPC (base + 68#64)) .x2 (stackPointer initial)) .PC (base + 68#64)

def finished (initial s : RAMMachine) (base : Address) : RAMMachine :=
  put (put (put s .nextPC (base + 70#64)) .nextPC (link initial)) .PC (link initial)

private theorem deallocate {p : Placement} {initial s : RAMMachine} {base : Address}
    (entry : EntryConditions p profile base initial) (frame : Frame initial s (allowedWrites p initial))
    (atPC : s.regs.get? .PC = some (base + 66#64)) (sp : s.regs.get? .x2 = some (frameBase initial)) :
    ObservedReplay profile base s [⟨base + 66, base + 68, 2, none⟩] (deallocated initial s base) := by
  let next := put s .nextPC (base + 68#64)
  have read : (rX_bits (.Regidx 2)).run next = .ok (frameBase initial) next := by
    have sr : next.regs.get? .x2 = some (frameBase initial) := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 _ sr]
  have total : (frameBase initial) + 112#64 = stackPointer initial := by
    change stackPointer initial - 112#64 + 112#64 = stackPointer initial
    exact BitVec.sub_add_cancel _ _
  have updated : (wX_bits (.Regidx 2) ((frameBase initial) + (112 : BitVec 12).signExtend 64)).run next =
      .ok () (put next .x2 (stackPointer initial)) := by
    erw [show (112 : BitVec 12).signExtend 64 = 112#64 from rfl, total]
    rfl
  have effect : (scalar (siteAt profile 30).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt profile 30).offset + BitVec.ofNat 64 (siteAt profile 30).encoding.width)) =
      .ok (.Retire_Success ()) (put next .x2 (stackPointer initial)) := by
    change (scalar (.ITYPE (112, .Regidx 2, .Regidx 2, .ADDI))).run (put s .nextPC (base + 66#64 + 2#64)) = _
    have fall : base + 66#64 + 2#64 = base + 68#64 := by rw [BitVec.add_assoc]; rfl
    rw [fall]
    exact add_immediate 112 (.Regidx 2) (.Regidx 2) (frameBase initial) read updated
  apply retire_with_observation entry frame (site_mem profile 30) atPC effect
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
  change (⟨(s.regs.get? .PC).getD 0, ((deallocated initial s base).regs.get? .PC).getD 0, 2, none⟩ : Observation) = _
  rw [atPC, show (deallocated initial s base).regs.get? .PC = some (base + 68) from read_put _ _ _]
  rfl

private theorem return_link {p : Placement} {initial s : RAMMachine} {base : Address}
    (entry : EntryConditions p profile base initial) (frame : Frame initial s (allowedWrites p initial))
    (atPC : s.regs.get? .PC = some (base + 68#64)) (ra : s.regs.get? .x1 = some (link initial)) :
    ObservedReplay profile base s [⟨base + 68, link initial, 2, none⟩] (finished initial s base) := by
  let next := put s .nextPC (base + 70#64)
  have nextFrame := frame_put frame .nextPC (base + 70#64) rfl
  obtain ⟨compressed, noLandingPad⟩ := entry.platform.cpuProfile next nextFrame
  have aligned := halfword_aligned_of_toNat _ entry.returnAligned
  have native := run_link_return next (link initial) (base + 70#64)
    ((read_put_other _ _ _ _ (by decide)).trans ra) (read_put _ _ _) aligned compressed noLandingPad
  have effect : (scalar (siteAt profile 31).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt profile 31).offset + BitVec.ofNat 64 (siteAt profile 31).encoding.width)) =
      .ok (.Retire_Success ()) (put next .nextPC (link initial)) := by
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run (put s .nextPC (base + 68#64 + 2#64)) = _
    have fall : base + 68#64 + 2#64 = base + 70#64 := by rw [BitVec.add_assoc]; rfl
    rw [fall]
    exact native
  apply retire_with_observation entry frame (site_mem profile 31) atPC effect (read_put _ _ _)
  change (⟨(s.regs.get? .PC).getD 0, ((finished initial s base).regs.get? .PC).getD 0, 2, none⟩ : Observation) = _
  rw [atPC, show (finished initial s base).regs.get? .PC = some (link initial) from read_put _ _ _]
  rfl

private theorem finish_reloaded {p : Placement} {base : Address} {s t : RAMMachine}
    (e : EntryConditions p profile base s) (frame : Frame s t (allowedWrites p s))
    (pc : t.regs.get? .PC = some (base + 66#64)) (sp : t.regs.get? .x2 = some (frameBase s))
    (saved : ∀ i < 13, savedGpr t i = savedGpr s i) :
    ∃ out, ObservedReplay profile base t (returnTrace base (link s)) out ∧ out.regs.get? .PC = some (link s) ∧
      out.regs.get? .x2 = s.regs.get? .x2 ∧ out.regs.get? .x10 = t.regs.get? .x10 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.mem = t.mem ∧ Frame s out (allowedWrites p s) := by
  let popped := deallocated s t base
  let out := finished s popped base
  have release := deallocate e frame pc sp
  have poppedFrame : Frame s popped (allowedWrites p s) :=
    frame_put (frame_put (frame_put frame .nextPC _ rfl) .x2 _ rfl) .PC _ rfl
  have poppedSaved (i : Nat) (fit : i < 13) : savedGpr popped i = savedGpr s i := by
    unfold popped deallocated
    rw [saved_put .PC _ _ (.inl rfl), saved_put .x2 _ _ (.inr (.inr rfl)),
      saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact saved i fit
  have ra : popped.regs.get? .x1 = some (link s) := by
    have h := poppedSaved 0 (by decide)
    change popped.regs.get? .x1 = s.regs.get? .x1 at h
    obtain ⟨v, hv⟩ := e.saved 0 (by decide)
    change s.regs.get? .x1 = some v at hv
    have lv : link s = v := by simp [link, hv]
    exact h.trans (hv.trans (congrArg some lv.symm))
  have last := return_link e poppedFrame (read_put _ _ _) ra
  refine ⟨out, release.trans last, read_put _ _ _, ?_, ?_, ?_, rfl,
    frame_put (frame_put (frame_put poppedFrame .nextPC _ rfl) .nextPC _ rfl) .PC _ rfl⟩
  · unfold out finished popped deallocated
    iterate 4 rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
    exact e.stackReg.symm
  · unfold out finished popped deallocated
    iterate 6 rw [read_put_other _ _ _ _ (by decide)]
  · intro i hi
    unfold out finished
    rw [saved_put .PC _ _ (.inl rfl), saved_put .nextPC _ _ (.inr (.inl rfl)),
      saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact poppedSaved i hi

theorem observed_from_callee {p : Placement} {base : Address} {s t : RAMMachine}
    (e : EntryConditions p profile base s) (post : ShaReturn p (entered (profile := profile) p s base) t) :
    ∃ out, ObservedReplay profile base t
      (stackRestoreTrace base (frameBase s) 13 ++ returnTrace base (link s)) out ∧ out.regs.get? .PC = some (link s) ∧
      out.regs.get? .x2 = s.regs.get? .x2 ∧ out.regs.get? .x10 = some 0 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.mem = t.mem ∧ Frame s out (allowedWrites p s) := by
  have frame := resumed_frame e post
  have pc : t.regs.get? .PC = some (restorePC base 0) := post.1.trans (entered_link _ _ _)
  have sp : t.regs.get? .x2 = some (frameBase s) := post.2.1.trans (entered_sp _ _ _)
  have native := restores_observed e frame pc sp (saved_byte_after_callee e post) 13 (by decide)
  have regs := restored_saved (start := t) e 13
  have advancePC : (restored s t base 13).regs.get? .PC = some (base + 66#64) := restored_pc pc 13
  have advanceSP := (restored_keep s t base 13 .x2 (.inl rfl)).trans sp
  obtain ⟨out, path, ret, osp, status, saved, mem, oframe⟩ :=
    finish_reloaded e (restored_frame frame 13) advancePC advanceSP (fun i hi => regs i (by decide) hi)
  exact ⟨out, native.trans path, ret, osp,
    status.trans ((restored_keep s t base 13 .x10 (.inr rfl)).trans post.2.2.1),
    saved, mem.trans (restored_mem s t base 13), oframe⟩

private theorem resumed_digest {p : Placement} {base : Address} {s t out : RAMMachine}
    (e : EntryConditions p profile base s) (post : ShaReturn p (entered (profile := profile) p s base) t) (mem : out.mem = t.mem) :
    dataBytes p out (tlsPointer s + 616) 32 = (digest p s (tlsPointer s + 704)).toList := by
  have info := post.2.2.2.2.1
  unfold tlsPointer at info
  rw [entered_output, entered_input] at info
  change dataBytes p t (tlsPointer s + 616) 32 =
    (digest p (entered (profile := profile) p s base) (tlsPointer s + 704)).toList at info
  rw [digest_before_callee e] at info
  have same : dataBytes p out (tlsPointer s + 616) 32 = dataBytes p t (tlsPointer s + 616) 32 := by
    apply bytes_agree
    intro i hi
    unfold view
    rw [mem]
  exact same.trans info

theorem outcome_from_post {p : Placement} (run : RAMMachine → RAMMachine → Prop)
    {base : Address} {s : RAMMachine} (e : EntryConditions p profile base s)
    (resume : ∃ t, run (entered (profile := profile) p s base) t ∧
      ShaReturn p (entered (profile := profile) p s base) t) :
    CallerOutcome p profile base run s := by
  obtain ⟨t, call, post⟩ := resume
  obtain ⟨out, path, pc, sp, status, saved, mem, frame⟩ := observed_from_callee e post
  exact ⟨entered (profile := profile) p s base, t, out, replay_to_callee e, call, path.replay, pc, sp, status, saved,
    resumed_digest e post mem, frame⟩

theorem equal : EqualExpected := by
  intro p run profile base s e contract
  exact outcome_from_post run e (contract (entered (profile := profile) p s base)
    (read_put _ _ _) (entered_layout e))

#print axioms equal
end Quic.TlsHash.RISCV64
