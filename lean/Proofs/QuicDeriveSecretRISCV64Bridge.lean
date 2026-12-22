import Proofs.QuicTlsHashRISCV64Registered
import Expected.QuicMessageHashRISCV64Outcome

noncomputable section
namespace Quic.TlsHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
variable {profile : LinkProfile}
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem restoredInitialized (s t : RAMMachine) (base : Address) (ht : Native.Initialized t)
    (n : Nat) : Native.Initialized (restored s t base n) := by
  induction n with
  | zero => exact ht
  | succ n ih =>
    rw [restored]
    unfold restoreValue
    repeat apply Native.initialized_put
    exact ih

private theorem releaseDerive {p : Placement} {initial s : RAMMachine} {base : Address}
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

private theorem returnDerive {p : Placement} {initial s : RAMMachine} {base : Address}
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

private theorem finishDerive {p : Placement} {base : Address} {s t : RAMMachine}
    (e : EntryConditions p profile base s) (frame : Frame s t (allowedWrites p s))
    (pc : t.regs.get? .PC = some (base + 66#64)) (sp : t.regs.get? .x2 = some (frameBase s))
    (saved : ∀ i < 13, savedGpr t i = savedGpr s i) :
    Native.Initialized t → ∃ out, Native.Initialized out ∧ ObservedReplay profile base t (returnTrace base (link s)) out ∧ out.regs.get? .PC = some (link s) ∧
      out.regs.get? .x2 = s.regs.get? .x2 ∧ out.regs.get? .x10 = t.regs.get? .x10 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.mem = t.mem ∧ Frame s out (allowedWrites p s) := by
  intro init
  let popped := deallocated s t base
  let out := finished s popped base
  have release := releaseDerive e frame pc sp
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
  have last := returnDerive e poppedFrame (read_put _ _ _) ra
  have initOut : Native.Initialized out := by
    unfold out finished popped deallocated
    repeat apply Native.initialized_put
    exact init
  refine ⟨out, initOut, release.trans last, read_put _ _ _, ?_, ?_, ?_, rfl,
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

theorem observedInitialized {p : Placement} {base : Address} {s t : RAMMachine}
    (e : EntryConditions p profile base s) (post : ShaReturn p (entered (profile := profile) p s base) t) :
    Native.Initialized t → ∃ out, Native.Initialized out ∧ ObservedReplay profile base t
      (stackRestoreTrace base (frameBase s) 13 ++ returnTrace base (link s)) out ∧ out.regs.get? .PC = some (link s) ∧
      out.regs.get? .x2 = s.regs.get? .x2 ∧ out.regs.get? .x10 = some 0 ∧
      (∀ i < 13, savedGpr out i = savedGpr s i) ∧
      out.mem = t.mem ∧ Frame s out (allowedWrites p s) := by
  intro init
  have frame := resumed_frame e post
  have pc : t.regs.get? .PC = some (restorePC base 0) := post.1.trans (entered_link _ _ _)
  have sp : t.regs.get? .x2 = some (frameBase s) := post.2.1.trans (entered_sp _ _ _)
  have native := restores_observed e frame pc sp (saved_byte_after_callee e post) 13 (by decide)
  have regs := restored_saved (start := t) e 13
  have advancePC : (restored s t base 13).regs.get? .PC = some (base + 66#64) := restored_pc pc 13
  have advanceSP := (restored_keep s t base 13 .x2 (.inl rfl)).trans sp
  obtain ⟨out, ok, path, ret, osp, status, saved, mem, oframe⟩ :=
    finishDerive e (restored_frame frame 13) advancePC advanceSP (fun i hi => regs i (by decide) hi)
      (restoredInitialized _ _ _ init _)
  exact ⟨out, ok, native.trans path, ret, osp,
    status.trans ((restored_keep s t base 13 .x10 (.inr rfl)).trans post.2.2.1),
    saved, mem.trans (restored_mem s t base 13), oframe⟩

end Quic.TlsHash.RISCV64

namespace Quic.TlsHash.RISCV64.Native
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Quic.MessageHash.RISCV64 (RunTo)

set_option maxHeartbeats 4500000
set_option maxRecDepth 40000
variable {p : Placement} {m : Machine} {s : CPU} {base : Addr} {perm : Rights}
attribute [local irreducible] Crypto.RISCV64.image callCode

theorem registerFile (h : RegistersAgree m s) : Initialized m := by
  intro r pc next sys
  cases r <;> first | exact (pc rfl).elim | exact (next rfl).elim | exact (sys (by decide)).elim | skip
  case x1 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x1) = some (s.reg 1) := h.gprs 1
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x2 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x2) = some (s.reg 2) := h.gprs 2
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x3 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x3) = some (s.reg 3) := h.gprs 3
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x4 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x4) = some (s.reg 4) := h.gprs 4
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x5 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x5) = some (s.reg 5) := h.gprs 5
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x6 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x6) = some (s.reg 6) := h.gprs 6
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x7 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x7) = some (s.reg 7) := h.gprs 7
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x8 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x8) = some (s.reg 8) := h.gprs 8
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x9 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x9) = some (s.reg 9) := h.gprs 9
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x10 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x10) = some (s.reg 10) := h.gprs 10
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x11 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x11) = some (s.reg 11) := h.gprs 11
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x12 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x12) = some (s.reg 12) := h.gprs 12
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x13 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x13) = some (s.reg 13) := h.gprs 13
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x14 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x14) = some (s.reg 14) := h.gprs 14
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x15 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x15) = some (s.reg 15) := h.gprs 15
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x16 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x16) = some (s.reg 16) := h.gprs 16
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x17 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x17) = some (s.reg 17) := h.gprs 17
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x18 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x18) = some (s.reg 18) := h.gprs 18
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x19 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x19) = some (s.reg 19) := h.gprs 19
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x20 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x20) = some (s.reg 20) := h.gprs 20
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x21 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x21) = some (s.reg 21) := h.gprs 21
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x22 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x22) = some (s.reg 22) := h.gprs 22
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x23 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x23) = some (s.reg 23) := h.gprs 23
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x24 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x24) = some (s.reg 24) := h.gprs 24
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x25 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x25) = some (s.reg 25) := h.gprs 25
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x26 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x26) = some (s.reg 26) := h.gprs 26
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x27 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x27) = some (s.reg 27) := h.gprs 27
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x28 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x28) = some (s.reg 28) := h.gprs 28
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x29 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x29) = some (s.reg 29) := h.gprs 29
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x30 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x30) = some (s.reg 30) := h.gprs 30
    exact ⟨_,by simpa only [Option.map_id] using g⟩
  case x31 =>
    have g : Option.map (id : Addr → Addr) (m.regs.get? .x31) = some (s.reg 31) := h.gprs 31
    exact ⟨_,by simpa only [Option.map_id] using g⟩

theorem runInitialized (e : Entry p base m perm) :
    ∃ last, Initialized last ∧ RunTo p base m last (stackSaveTrace base (frameBase m) 13 ++ callTrace .current base)
      (trace p base m perm) (stackRestoreTrace base (frameBase m) 13 ++ returnTrace base (link m)) := by
  have entry := caller e
  have before := matched e
  obtain ⟨out,exec,auth,result,_⟩ := sha_call_path entry
  have boundary : ((cpu p base m perm).pc - (scope p base m).code).toNat ∈ shaStarts := by
    change ((target .current base) - target .current base).toNat ∈ shaStarts
    simpa using sha_entry_boundary
  obtain ⟨t,ran,after,frame⟩ := path e.environment exec auth (call_has_return _)
    (grants before entry exec) boundary before
  have post := returned e before after result frame
  obtain ⟨last,ok,steps,pc,sp,status,saves,mem,kept⟩ := observedInitialized e.toEntryConditions post (registerFile after.regs)
  rw [call_instruction_count] at ran
  have stepsEq : budget (countAt p m) = budget (message p m).bytes.size := by rw [count]
  refine ⟨last,ok,_,_,observed_to_callee e.toEntryConditions,rfl,grants before entry exec,?_,steps,rfl,pc,sp,status,saves,
    resumed_digest e.toEntryConditions post mem,kept⟩
  rw [stepsEq]
  exact ran

private theorem publicDerive (s t : CPU) (pc : s.pc = t.pc)
    (a : s.reg 1 = t.reg 1) (b : s.reg 2 = t.reg 2)
    (c : s.reg 10 = t.reg 10) (d : s.reg 11 = t.reg 11) :
    PublicAgreement (publicRegs entryPublicRegs) s t := by
  refine ⟨pc,?_⟩
  intro x hx
  simp [publicRegs,entryPublicRegs] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> first | exact a | exact b | exact c | exact d | rfl

theorem equalInitialized (base : Addr) :
    ∀ p a b ra rb, Entry p base a ra → Entry p base b rb → PublicEquivalent a b →
      countAt p a = countAt p b → ∃ pre body post x y, Initialized x ∧ Initialized y ∧
        RunTo p base a x pre body post ∧ RunTo p base b y pre body post := by
  intro p a b ra rb ea eb publicData counts
  have ha := matched ea
  have hb := matched eb
  have sp : frameBase a = frameBase b := congrArg (fun sp => sp - 112) publicData.2.1
  have l := caller ea
  have r := caller eb
  have same : SamePublicCall (cpu p base a ra) (cpu p base b rb) (message p a) (message p b) := by
    refine ⟨publicDerive _ _ rfl ((reg1 ha).trans (reg1 hb).symm)
      ((reg2 ha).trans (sp.trans (reg2 hb).symm))
      ((reg10 ha).trans ((congrArg (fun x => x + 704) publicData.2.2.1).trans (reg10 hb).symm))
      ((reg11 ha).trans ((congrArg (fun x => x + 616) publicData.2.2.1).trans (reg11 hb).symm)),
      by rw [count,count,counts],?_⟩
    · unfold inputPayload
      rw [l.offsetValue,r.offsetValue,reg10 ha,reg10 hb,publicData.2.2.1]
      rfl
  have sameTrace : trace p base a ra = trace p base b rb := caller_public_trace _ _ _ _ _ _ _ l r same
  obtain ⟨x,i,h⟩ := runInitialized ea
  obtain ⟨y,j,k⟩ := runInitialized eb
  refine ⟨_,_,_,x,y,i,j,h,?_⟩
  rw [sameTrace,sp,publicData.2.2.2]
  exact k

#print axioms equalInitialized
end Quic.TlsHash.RISCV64.Native
