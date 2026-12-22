import Proofs.QuicActionRISCV64Prepare

noncomputable section
namespace Quic.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract Registered
open Quic.Baseline (Region)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {l : Load .linuxRV} {x : Guest} {s : RAMMachine}

theorem success (h : Entry l x) (fit : (key l x).fits) :
    let k := key l x
    ∃ t, Walk (continuation l) (traceAt k) x.machine t ∧ Fr x t ∧ CallFrame x.machine t ∧
      t.regs.get? .PC = some (continuation l) ∧ t.regs.get? .x10 = some 0 ∧
      (view x t).byteAt = published (view x x.machine).byteAt k (kind x) := by
  let k := key l x
  obtain ⟨s, path, prep⟩ := prepare h fit
  have lim : k.actionOffset + k.requested ≤ k.extent := fit
  have min : 16 ≤ k.requested := h.geometry.admitted.2.2.1
  have len : 8 * payloadWords k = k.requested - 16 := payloadLength h.geometry
  have off : 24 ≤ k.actionOffset := offsetGe k
  have bound : (payload k).toNat + 8 * payloadWords k ≤ 2^64 := by
    by_cases hn : payloadWords k = 0
    · have := (payload k).isLt; omega
    exact (subRegion (start := k.actionOffset + 16) (size := 8 * payloadWords k)
      h.geometry.listValid (by change k.actionOffset + 16 + 8 * payloadWords k ≤ k.extent; omega)
      (by omega)).1
  have stores : ∀ j < payloadWords k, (address (payload k) (8*j),8) ∈ expectedWrites k := by
    intro j hj
    unfold payload
    rw [address_assoc,show k.actionOffset + 16 + 8*j = k.actionOffset + 8*(j+2) by omega]
    exact actionGrant (k := k) fit _ (by omega)
  have al : (payload k).toNat % 8 = 0 := aligned h.geometry.listAligned
    (k.actionOffset + 16) (by have : k.actionOffset % 8 = 0 := offAligned h; omega)
  obtain ⟨u, body, fu, pc, mem, r5, r7, r10, r12, frame⟩ :=
    loop h prep.frame (payload k) (payloadWords k) bound al stores prep.pc prep.ptr prep.rem
  have bytes : (view x u).byteAt = withPayload (view x x.machine).byteAt k (kind x) := by
    rw [mem, prep.mem, len]; rfl
  have cnt : (address k.actions 16,8) ∈ expectedWrites k := by
    rw [expectedWrites,if_pos fit]; simp
  have output : (k.output,8) ∈ expectedWrites k := by rw [expectedWrites,if_pos fit]; simp
  have vcnt : (Region.mk (address k.actions 16) 8).Valid :=
    (subRegion (start := 16) (size := 8) h.geometry.listValid
      (by change 16 + 8 ≤ k.extent; omega) (by decide)).1
  let a := stored u (address l.actualEntry 54) (x.physical (address k.actions 16)) (total k)
  let b := stored a (address l.actualEntry 58) (x.physical k.output) (offset k)
  let c := advance b (address l.actualEntry 60) .x10 0
  let d := moved c (continuation l)
  have fa : Fr x a := Fr.stored fu h _ _ _ cnt
  have fb : Fr x b := Fr.stored fa h _ _ _ output
  have fc : Fr x c := Fr.advance fb _ _ _ (by simp [ScratchRegister])
  have s50 := step50 h fu pc (r10.trans prep.listReg) (r5.trans prep.sum) cnt
    (aligned h.geometry.listAligned 16 (by decide))
  have u12 : u.regs.get? .x12 = some k.output := r12.trans prep.outReg
  have u7 : u.regs.get? .x7 = some (offset k) := r7.trans prep.off
  have a12 : a.regs.get? .x12 = some k.output := by
    simp [a,stored,put,regsPatch,Std.ExtDHashMap.get?_insert,u12]
  have a7 : a.regs.get? .x7 = some (offset k) := by
    simp [a,stored,put,regsPatch,Std.ExtDHashMap.get?_insert,u7]
  have s54 := step54 h fa (read_put _ _ _) a12 a7 (by rw [address0]; exact output)
    (by rw [address0]; exact h.geometry.resultAligned)
  rw [address0] at s54
  have s58 := step58 h fb (read_put _ _ _)
  have s60 := step60 h fc (read_put _ _ _)
  have tail : Walk (continuation l) (tailTrace k) u d :=
    ((s50.append s54).append s58).append s60
  refine ⟨d,?_,Fr.moved fc _,CallFrame.trans (CallFrame.trans prep.context frame) ⟨rfl,by
      apply Defined.moved
      apply Defined.advance
      apply Defined.stored
      apply Defined.stored
      exact Defined.refl _⟩,read_put _ _ _,?_,?_⟩
  · have walk := (path.append body).append tail
    simpa only [traceAt, if_pos fit, List.append_assoc, k] using walk
  · simp [d,c,moved,advance,put,Std.ExtDHashMap.get?_insert]
  · have m1 : (view x a).byteAt = writeWord (view x u).byteAt (address k.actions 16) (total k) :=
      writeView h _ _ _ cnt vcnt u
    have m2 : (view x b).byteAt = writeWord (view x a).byteAt k.output (offset k) :=
      writeView h _ _ _ output h.geometry.resultValid a
    change (view x b).byteAt = _
    rw [m2,m1,bytes]; rfl

theorem reachedWithRegisters (h : Entry l x) :
    let k := key l x
    ∃ t, Executes (continuation l) (traceAt k) x.machine t ∧
      t.regs.get? .x10 = some (status (k.commit (kind x))) ∧
      Completed k (kind x) (view x x.machine).byteAt (view x t).byteAt ∧
      t.regs.get? .PC = some (continuation l) ∧ Fr x t ∧ CallFrame x.machine t := by
  let k := key l x
  by_cases fit : k.fits
  · obtain ⟨t, run, f, frame, pc, stat, bytes⟩ := success h fit
    refine ⟨t,run.finish pc,?_,?_,pc,f,frame⟩
    · have eq : k.commit (kind x) = some ⟨k.count+k.requested,k.actionOffset,k.requestValue (kind x)⟩ :=
        append_eq_some fit
      rw [eq]; exact stat
    · change Completed k (kind x) _ (view x t).byteAt
      rw [bytes]; exact publishedMatches h.geometry fit _ _
  · obtain ⟨t, run, f, frame, pc, stat, same⟩ := failure h fit
    refine ⟨t,run.finish pc,?_,?_,pc,f,frame⟩
    · have eq : k.commit (kind x) = none := append_eq_none (Nat.lt_of_not_ge fit)
      rw [eq]; exact stat
    · change Completed k (kind x) _ (view x t).byteAt
      have equal : view x t = view x x.machine := by unfold view; rw [same]
      rw [equal]; exact unchangedCompleted fit _

theorem reachedWithFrame (h : Entry l x) :
    let k := key l x
    ∃ t, Executes (continuation l) (traceAt k) x.machine t ∧
      t.regs.get? .x10 = some (status (k.commit (kind x))) ∧
      Completed k (kind x) (view x x.machine).byteAt (view x t).byteAt ∧
      t.regs.get? .PC = some (continuation l) ∧ Fr x t ∧ ContextFrame x.machine t := by
  obtain ⟨t,run,stat,done,pc,f,context,_⟩ := reachedWithRegisters h
  exact ⟨t,run,stat,done,pc,f,context⟩

#print axioms reachedWithRegisters

theorem reached (h : Entry l x) :
    let k := key l x
    ∃ t, registered.execute l x (traceAt k) [] t ∧
      registered.status t = status (k.commit (kind x)) ∧
      Completed k (kind x) (view x x.machine).byteAt (registered.after t) ∧
      registered.abi l x t := by
  obtain ⟨t,run,stat,out,pc,f,frame⟩ := reachedWithFrame h
  refine ⟨{x with machine := t}, ⟨run,rfl,rfl⟩,?_,out,pc,f.1,frame⟩
  change reg t .x10 = _
  rw [reg,stat];rfl

end Quic.Action.RISCV64
