import Proofs.RISCV64ResidentWord
import Expected.QuicRangesRemoveRISCV64Call
import Proofs.QuicRangesRemoveRISCV64Iteration
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.RangesRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

private theorem straight_partial (c : RunContext) (plat : Platform c) (s : RAMMachine) (p : ScalarInputs)
    (off dest : Nat) (live : Live c s) (known : ScalarReads off p s)
    (atPC : s.regs.get? .PC = some (c.addr off)) (site : off ∈ scalarSites) (even : off % 2 = 0)
    (evenDest : dest % 2 = 0) (target : scalarNext p (c.addr off) off = c.addr dest) :
    retire.run s = .ok true (put (scalarAfter p (c.addr off)
      (put s .nextPC (c.addr off+BitVec.ofNat 64 (expandedAt off).get!.1)) off) .PC (c.addr dest)) := by
  have align := addr_aligned c plat dest evenDest
  rw [← target] at align
  rw [← target]
  exact scalar_partial c plat s p off live known atPC site even align

private theorem straight (c : RunContext) (plat : Platform c) (s : RAMMachine) (p : ScalarInputs)
    (off dest : Nat) (live : Live c s) (known : ScalarRegisters p s)
    (atPC : s.regs.get? .PC = some (c.addr off)) (site : off ∈ scalarSites) (even : off % 2 = 0)
    (evenDest : dest % 2 = 0) (target : scalarNext p (c.addr off) off = c.addr dest) :
    retire.run s = .ok true (put (scalarAfter p (c.addr off)
      (put s .nextPC (c.addr off+BitVec.ofNat 64 (expandedAt off).get!.1)) off) .PC (c.addr dest)) := by
  exact straight_partial c plat s p off dest live (known.reads off) atPC site even evenDest target

private theorem initStage (c : RunContext) (s : RAMMachine) (off width : Nat) :
    put s .nextPC (c.addr off + BitVec.ofNat 64 width) = put s .nextPC (c.addr (off+width)) := by
  rw [addr_add]

private theorem keepRegs (p : ScalarInputs) (s t : RAMMachine)
    (known : ScalarRegisters p s)
    (kept : ∀ r, r = .x1 ∨ r = .x10 ∨ r = .x13 ∨ r = .x12 ∨ r = .x14 ∨ r = .x15 ∨ r = .x16 ∨ r = .x17 →
      t.regs.get? r = s.regs.get? r) :
    ScalarRegisters p t :=
  ⟨(kept _ (by simp)).trans known.link, (kept _ (by simp)).trans known.space,
    (kept _ (by simp)).trans known.cap, (kept _ (by simp)).trans known.cursor, (kept _ (by simp)).trans known.count,
    (kept _ (by simp)).trans known.first, (kept _ (by simp)).trans known.next,
    (kept _ (by simp)).trans known.source⟩

private theorem movePC (p : ScalarInputs) (s : RAMMachine) (dst : Address) (known : ScalarRegisters p s) :
    ScalarRegisters p (put (put s .nextPC dst) .PC dst) := by
  apply keepRegs _ s _ known
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put_other _ _ _ _ (by decide))

private theorem jumpPC (p : ScalarInputs) (s : RAMMachine) (fall dst : Address) (known : ScalarRegisters p s) :
    ScalarRegisters p (put (put (put s .nextPC fall) .nextPC dst) .PC dst) := by
  simpa only using movePC p (put s .nextPC fall) dst (by
    apply keepRegs _ s _ known
    intro r hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact read_put_other _ _ _ _ (by decide))

private theorem returnScalar (c : RunContext) (plat : Platform c) (s : RAMMachine) (p : ScalarInputs)
    (off : Nat) (live : Live c s) (known : ScalarRegisters p s)
    (atPC : s.regs.get? .PC = some (c.addr off)) (site : off = 62 ∨ off = 66)
    (linkAligned : Sail.BitVec.access p.link 0 = 0#1) :
    retire.run s = .ok true (put (put (put s .nextPC (c.addr (off+2))) .nextPC p.link) .PC p.link) := by
  rcases site with rfl | rfl
  · have h := scalar_step c plat s p 62 live known atPC (by decide) (by decide) linkAligned
    rw [show (expandedAt 62).get!.1 = 2 by rfl, initStage] at h
    exact h
  · have h := scalar_step c plat s p 66 live known atPC (by decide) (by decide) linkAligned
    rw [show (expandedAt 66).get!.1 = 2 by rfl, initStage] at h
    exact h

private theorem reject (c : RunContext) (plat : Platform c) (s : RAMMachine) (p : ScalarInputs)
    (atPC : s.regs.get? .PC = some (c.addr 64)) (live : Live c s) (known : ScalarRegisters p s)
    (linkAligned : Sail.BitVec.access p.link 0 = 0#1) :
    ∃ t, Traced c (rejectTrace c) s t ∧ Returned c t p.link 2 ∧ t.mem = s.mem := by
  let s1 := advance s (c.addr 66) .x10 2
  let q := {p with space := 2}
  have l1 : Live c s1 := advanceLive c live _ _ _ (by simp [ScratchRegister])
  have k1 : ScalarRegisters q s1 := by
    obtain ⟨a,_,z,d,e,f,g,h⟩ := known
    constructor <;> simp [q,s1,advance,put,Std.ExtDHashMap.get?_insert,a,z,d,e,f,g,h]
  let t := put (put (put s1 .nextPC (c.addr 68)) .nextPC p.link) .PC p.link
  have k2 : ScalarRegisters q t := jumpPC q s1 _ _ k1
  have r1 : retire.run s = .ok true s1 := by
    have h := straight c plat s p 64 66 live known atPC (by decide) (by decide) (by decide) (addr_add c 64 2)
    rw [show (expandedAt 64).get!.1 = 2 by rfl, initStage] at h
    exact h
  have r2 : retire.run s1 = .ok true t :=
    returnScalar c plat s1 q 66 l1 k1 (read_put _ _ _) (Or.inr rfl) linkAligned
  refine ⟨t, ?_, ⟨read_put _ _ _, k2.space, pcLive c (stagedLive c (stagedLive c l1 _) _) _, k2.link, ⟨q,k2⟩⟩, rfl⟩
  exact trace_cons 64 _ (by decide) r1 atPC rfl
    (trace_cons 66 _ (by decide) r2 (read_put _ _ _) rfl (Traced.nil _))

set_option linter.unusedSimpArgs false in
theorem exit_ready :
    ∀ c p s n, Platform c → LoopReady c p s (n-1) n → 0 < n → n ≤ (capacity c).toNat →
    ∃ t, Traced c (exitTrace c) s t ∧
      t.regs.get? .PC = some p.link ∧ t.regs.get? .x10 = some 0 ∧ Live c t ∧
      (s.regs.get? .x17 = some p.source → Returned c t p.link 0) ∧
      t.mem = (patchRAM s (c.physical c.space) ((BitVec.ofNat 64 n - 1).truncate 8)).mem := by
  intro c p s n plat before positive small
  let nWord := BitVec.ofNat 64 n
  let p1 := {p with next := nWord}
  let p3 := {p1 with count := nWord-1}
  let p5 := {p3 with space := 0}
  have nextWord : p.cursor+1 = nWord := by
    rw [before.cursor]
    change BitVec.ofNat 64 (n-1)+BitVec.ofNat 64 1 = nWord
    rw [← BitVec.ofNat_add, show n-1+1 = n by omega]
  have again : p1.count.toNat ≤ p1.next.toNat := by
    simp [p1, nWord, before.count]
  let s1 := advance s (c.addr 24) .x16 nWord
  let s2 := put (put (put s1 .nextPC (c.addr 28)) .nextPC (c.addr 54)) .PC (c.addr 54)
  let s3 := advance s2 (c.addr 56) .x14 (nWord-1)
  let s4 := put (patchRAM (put s3 .nextPC (c.addr 60)) (c.physical c.space) ((nWord-1).truncate 8)) .PC (c.addr 60)
  let s5 := advance s4 (c.addr 62) .x10 0
  let t := put (put (put s5 .nextPC (c.addr 64)) .nextPC p.link) .PC p.link
  have l1 : Live c s1 := advanceLive c before.live _ _ _ (by simp [ScratchRegister])
  have l2 : Live c s2 := pcLive c (stagedLive c (stagedLive c l1 _) _) _
  have l3 : Live c s3 := advanceLive c l2 _ _ _ (by simp [ScratchRegister])
  have l4 : Live c s4 := pcLive c (resident_trans (stagedLive c l3 _) (resident_patch _ _ _ _ plat.separatedByte)) _
  have l5 : Live c s5 := advanceLive c l4 _ _ _ (by simp [ScratchRegister])
  have lt : Live c t := pcLive c (stagedLive c (stagedLive c l5 _) _) _
  have k1 : NextRegs p1 s1 := by
    obtain ⟨a,b,z,d,e,f⟩ := before.regs
    constructor <;> simp [p1,s1,advance,put,Std.ExtDHashMap.get?_insert,a,b,z,d,e,f]
  have k2 : NextRegs p1 s2 := by
    obtain ⟨a,b,z,d,e,f,g⟩ := k1
    constructor <;> simp [s2,put,Std.ExtDHashMap.get?_insert,a,b,z,d,e,f,g]
  have k3 : NextRegs p3 s3 := by
    obtain ⟨a,b,z,d,e,f,g⟩ := k2
    constructor <;> simp [p3,s3,advance,put,Std.ExtDHashMap.get?_insert,a,b,z,d,e,f,g]
  have k4 : NextRegs p3 s4 := by
    obtain ⟨a,b,z,d,e,f,g⟩ := k3
    constructor <;> simp [s4,patchRAM,put,Std.ExtDHashMap.get?_insert,a,b,z,d,e,f,g]
  have k5 : NextRegs p5 s5 := by
    obtain ⟨a,b,z,d,e,f,g⟩ := k4
    constructor <;> simp [p5,s5,advance,put,Std.ExtDHashMap.get?_insert,a,b,z,d,e,f,g]
  have kt : NextRegs p5 t := by
    obtain ⟨a,b,z,d,e,f,g⟩ := k5
    constructor <;> simp [t,put,Std.ExtDHashMap.get?_insert,a,b,z,d,e,f,g]
  have r1 : retire.run s = .ok true s1 := by
    have h := straight_partial c plat s p 20 24 before.live before.regs.at20 before.pc
      (by decide) (by decide) (by decide) (addr_add c 20 4)
    rw [show (expandedAt 20).get!.1 = 4 by rfl, initStage, scalarAfter, nextWord] at h
    exact h
  have r2 : retire.run s1 = .ok true s2 := by
    have target : scalarNext p1 (c.addr 24) 24 = c.addr 54 := by
      simp only [scalarNext, if_pos again, show c.addr 24+30 = c.addr 54 from addr_add c 24 30]
    have h := straight_partial c plat s1 p1 24 54 l1 (k1.reads (by decide)) (read_put _ _ _) (by decide) (by decide) (by decide) target
    rw [show (expandedAt 24).get!.1 = 4 by rfl, initStage, scalarAfter, if_pos again,
      show c.addr 24+30 = c.addr 54 from addr_add c 24 30] at h
    exact h
  have r3 : retire.run s2 = .ok true s3 := by
    have h := straight_partial c plat s2 p1 54 56 l2 (k2.reads (by decide)) (read_put _ _ _) (by decide) (by decide) (by decide) (addr_add c 54 2)
    rw [show (expandedAt 54).get!.1 = 2 by rfl, initStage, scalarAfter] at h
    have old : p1.count = nWord := before.count
    rw [old] at h
    exact h
  have r4 : retire.run s3 = .ok true s4 := by
    have spaceReg : s3.regs.get? .x10 = some c.space := by rw [k3.space, show p3.space = p.space from rfl, before.space]
    let staged := put s3 .nextPC (c.addr 56+4)
    have h := write_byte (c.map s3) s3 (c.addr 56) c.space (c.physical c.space) (nWord-1)
      (read_put _ _ _) (addr_aligned c plat 56 (by decide)) (zca_of_frame l3.protectedFrame plat.misa)
      (landing_disabled_of_frame l3.protectedFrame plat.misa plat.supervisor plat.machine plat.privilege)
      (plat.fetch s3 56 l3 (by decide))
      ((read_put_other _ _ _ _ (by decide)).trans spaceReg)
      ((read_put_other _ _ _ _ (by decide)).trans k3.count)
      (plat.writeByte staged (stagedLive c l3 _))
    simpa only [show c.addr 56+4 = c.addr 60 from addr_add c 56 4] using h
  have r5 : retire.run s4 = .ok true s5 := by
    have h := straight_partial c plat s4 p3 60 62 l4 (k4.reads (by decide)) (read_put _ _ _) (by decide) (by decide) (by decide) (addr_add c 60 2)
    rw [show (expandedAt 60).get!.1 = 2 by rfl, initStage, scalarAfter] at h
    exact h
  have r6 : retire.run s5 = .ok true t := by
    have h := scalar_partial c plat s5 p5 62 l5 (k5.reads (by decide)) (read_put _ _ _)
      (by decide) (by decide) before.linkAligned
    rw [show (expandedAt 62).get!.1 = 2 by rfl,initStage] at h
    exact h
  have complete (source : s.regs.get? .x17 = some p.source) : Returned c t p.link 0 := by
    refine ⟨read_put _ _ _,kt.space,lt,kt.link,p5,kt.link,kt.space,kt.cap,kt.cursor,kt.count,
      kt.first,kt.next,?_⟩
    simp [t,s5,s4,s3,s2,s1,p5,p3,p1,advance,put,patchRAM,Std.ExtDHashMap.get?_insert,source]
  refine ⟨t,?_,read_put _ _ _,kt.space,lt,complete,rfl⟩
  have selector : s3.regs.get? .x10 = some c.space := by
    rw [k3.space, show p3.space = p.space from rfl, before.space]
  have writeCount : observe c s3 56 = event c 56 (.some (.write c.space 1)) := by
    simp [observe, selector]
  exact trace_cons 20 _ (by decide) r1 before.pc rfl
    (trace_cons 24 _ (by decide) r2 (read_put _ _ _) rfl
    (trace_cons 54 _ (by decide) r3 (read_put _ _ _) rfl
    (trace_cons 56 _ (by decide) r4 (read_put _ _ _) writeCount
    (trace_cons 60 _ (by decide) r5 (read_put _ _ _) rfl
    (trace_cons 62 _ (by decide) r6 (read_put _ _ _) rfl (Traced.nil _))))))

theorem exit_traced : ExitTraceExpected := by
  intro c p s n plat before positive small
  obtain ⟨t,path,_,_,_,done,mem⟩ := exit_ready c p s n plat before.ready positive small
  exact ⟨t,path,done before.regs.source,mem⟩

theorem exit : ExitExpected := by
  intro c p s n plat before active small
  obtain ⟨t, trace, after, mem⟩ := exit_traced c p s n plat before active small
  exact ⟨t, traced_steps trace, after, mem⟩

private theorem entry_loads (c : RunContext) (plat : Platform c)
    (pc : c.initial.regs.get? .PC = some (c.addr 0))
    (space : c.initial.regs.get? .x10 = some c.space)
    (arg : c.initial.regs.get? .x11 = some c.indexPtr) :
    let s1 := advance c.initial (c.addr 4) .x14 (count c)
    let s2 := advance s1 (c.addr 6) .x12 (index c)
    let s3 := advance s2 (c.addr 8) .x13 (capacity c)
    ∀ {t u : RAMMachine} {es : List Event}, retire.run s3 = .ok true t →
      Traced c es t u → Traced c (entryPrefix c ++ es) c.initial u := by
  intro s1 s2 s3
  have live0 : Live c c.initial := resident_refl _ _
  have l1 : Live c s1 := advanceLive c live0 _ _ _ (by simp [ScratchRegister])
  have l2 : Live c s2 := advanceLive c l1 _ _ _ (by simp [ScratchRegister])
  have l3 : Live c s3 := advanceLive c l2 _ _ _ (by simp [ScratchRegister])
  have source1 : s1.regs.get? .x11 = some c.indexPtr :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans arg
  have source2 : s2.regs.get? .x11 = some c.indexPtr :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans source1
  have r1 : retire.run c.initial = .ok true s1 := by
    let staged := put c.initial .nextPC (c.addr 0+4)
    have ls : Live c staged := stagedLive c live0 _
    obtain ⟨status, atStatus, mp⟩ := plat.status
    obtain ⟨mode, tm⟩ := plat.translation staged ls
    have flags : ∃ status mode, staged.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
        staged.regs.get? .cur_privilege = some .User ∧ (translationMode .User).run staged = .ok mode staged :=
      ⟨status, mode, (ls.1 .mstatus (by simp [ScratchRegister])).symm.trans atStatus,
        mp, (ls.1 .cur_privilege (by simp [ScratchRegister])).symm.trans plat.privilege, tm⟩
    have access := plat.readByte staged ls
    have avail : c.initial.regs.get? .x10 = some c.space := space
    have h := read_byte (c.map c.initial) c.initial (c.addr 0) c.space pc
      (addr_aligned c plat 0 (by decide)) (zca_of_frame live0.protectedFrame plat.misa)
      (landing_disabled_of_frame live0.protectedFrame plat.misa plat.supervisor plat.machine plat.privilege)
      (plat.fetch c.initial 0 live0 (by decide))
      ((read_put_other _ _ _ _ (by decide)).trans avail) access.1 flags access.2
    simpa only [show c.addr 0+4 = c.addr 4 from addr_add c 0 4] using h
  have r2 : retire.run s1 = .ok true s2 := by
    have zero : c.indexPtr + (0 : Address) = c.indexPtr := BitVec.add_zero _
    have word : wordAt c s1 (c.indexPtr+0) = index c := by
      unfold s1 advance
      rw [zero, wordAt_put, wordAt_put, wordAt_put]
      rfl
    have h := read_step c plat s1 c.indexPtr 4 2 .x11 .x12 0 rfl rfl l1 (read_put _ _ _)
      rfl (by decide) (by decide) source1 (by decide) (Or.inl (Or.inl zero))
    rw [word] at h
    exact h
  have r3 : retire.run s2 = .ok true s3 := by
    exact read_step c plat s2 c.indexPtr 6 2 .x11 .x13 8 rfl rfl l2 (read_put _ _ _)
      rfl (by decide) (by decide) source2 (by decide) (Or.inl (Or.inr rfl))
  have readCount : observe c c.initial 0 = event c 0 (.some (.read c.space 1)) := by
    simp [observe, space]
  have readIndex : observe c s1 4 = event c 4 (.some (.read c.indexPtr 8)) := by
    simp [observe, source1]
  have readCapacity : observe c s2 6 = event c 6 (.some (.read (c.indexPtr+8) 8)) := by
    simp [observe, source2]
  intro t u es f tail
  exact trace_cons 0 _ (by decide) r1 pc readCount
    (trace_cons 4 _ (by decide) r2 (read_put _ _ _) readIndex
    (trace_cons 6 _ (by decide) r3 (read_put _ _ _) readCapacity
    (trace_cons 8 _ (by decide) f (read_put _ _ _) rfl tail)))

set_option linter.unusedSimpArgs false in
theorem entry_traced : EntryTraceExpected := by
  intro c p before
  let plat := before.live
  let n := (count c).toNat
  let i := (index c).toNat
  let p1 := {p with count := count c}
  let p2 := {p1 with cursor := index c}
  let p3 := {p2 with cap := capacity c}
  let s1 := advance c.initial (c.addr 4) .x14 (count c)
  let s2 := advance s1 (c.addr 6) .x12 (index c)
  let s3 := advance s2 (c.addr 8) .x13 (capacity c)
  have live0 : Live c c.initial := resident_refl _ _
  have l1 : Live c s1 := advanceLive c live0 _ _ _ (by simp [ScratchRegister])
  have l2 : Live c s2 := advanceLive c l1 _ _ _ (by simp [ScratchRegister])
  have l3 : Live c s3 := advanceLive c l2 _ _ _ (by simp [ScratchRegister])
  have k1 : ScalarRegisters p1 s1 := by
    obtain ⟨a,b,z,d,e,f,g,h⟩ := before.regs
    constructor <;> simp [p1,s1,advance,put,Std.ExtDHashMap.get?_insert,a,b,z,d,e,f,g,h]
  have k2 : ScalarRegisters p2 s2 := by
    obtain ⟨a,b,z,d,e,f,g,h⟩ := k1
    constructor <;> simp [p2,s2,advance,put,Std.ExtDHashMap.get?_insert,a,b,z,d,e,f,g,h]
  have k3 : ScalarRegisters p3 s3 := by
    obtain ⟨a,b,z,d,e,f,g,h⟩ := k2
    constructor <;> simp [p3,s3,advance,put,Std.ExtDHashMap.get?_insert,a,b,z,d,e,f,g,h]
  have prefixTrace {t u : RAMMachine} {es : List Event} (f : retire.run s3 = .ok true t)
      (tail : Traced c es t u) : Traced c (entryPrefix c ++ es) c.initial u :=
    entry_loads c plat before.pc (by rw [before.regs.space,before.space]) before.indexPtr f tail
  change (if (capacity c).toNat < n then _ else if n ≤ i then _ else _)
  by_cases oversized : (capacity c).toNat < n
  · rw [if_pos oversized]
    let s4 := put (put (put s3 .nextPC (c.addr 12)) .nextPC (c.addr 64)) .PC (c.addr 64)
    have l4 : Live c s4 := pcLive c (stagedLive c (stagedLive c l3 _) _) _
    have k4 : ScalarRegisters p3 s4 := jumpPC p3 s3 _ _ k3
    have cond : p3.cap.toNat < p3.count.toNat := oversized
    have tgt : scalarNext p3 (c.addr 8) 8 = c.addr 64 := by
      simp only [scalarNext, if_pos cond, show c.addr 8+56 = c.addr 64 from addr_add c 8 56]
    have r4 : retire.run s3 = .ok true s4 := by
      have h := straight c plat s3 p3 8 64 l3 k3 (read_put _ _ _) (by decide) (by decide) (by decide) tgt
      rw [show (expandedAt 8).get!.1 = 4 by rfl, initStage, scalarAfter, if_pos cond,
        show c.addr 8+56 = c.addr 64 from addr_add c 8 56] at h
      exact h
    obtain ⟨t, steps, done, mem⟩ := reject c plat s4 p3 (read_put _ _ _) l4 k4 before.linkAligned
    refine ⟨t, ?_, done, mem⟩
    unfold entryTrace
    rw [if_pos oversized]
    exact prefixTrace r4 steps
  · rw [if_neg oversized]
    let s4 := put (put s3 .nextPC (c.addr 12)) .PC (c.addr 12)
    have l4 : Live c s4 := pcLive c (stagedLive c l3 _) _
    have k4 : ScalarRegisters p3 s4 := movePC p3 s3 _ k3
    have cond : ¬ p3.cap.toNat < p3.count.toNat := oversized
    have tgt : scalarNext p3 (c.addr 8) 8 = c.addr 12 := by
      simp only [scalarNext, if_neg cond, show c.addr 8+4 = c.addr 12 from addr_add c 8 4]
    have r4 : retire.run s3 = .ok true s4 := by
      have h := straight c plat s3 p3 8 12 l3 k3 (read_put _ _ _) (by decide) (by decide) (by decide) tgt
      rw [show (expandedAt 8).get!.1 = 4 by rfl, initStage, scalarAfter, if_neg cond] at h
      exact h
    by_cases past : n ≤ i
    · rw [if_pos past]
      let s5 := put (put (put s4 .nextPC (c.addr 16)) .nextPC (c.addr 64)) .PC (c.addr 64)
      have l5 : Live c s5 := pcLive c (stagedLive c (stagedLive c l4 _) _) _
      have k5 : ScalarRegisters p3 s5 := jumpPC p3 s4 _ _ k4
      have cond2 : p3.count.toNat ≤ p3.cursor.toNat := past
      have tgt5 : scalarNext p3 (c.addr 12) 12 = c.addr 64 := by
        simp only [scalarNext, if_pos cond2, show c.addr 12+52 = c.addr 64 from addr_add c 12 52]
      have r5 : retire.run s4 = .ok true s5 := by
        have h := straight c plat s4 p3 12 64 l4 k4 (read_put _ _ _) (by decide) (by decide) (by decide) tgt5
        rw [show (expandedAt 12).get!.1 = 4 by rfl, initStage, scalarAfter, if_pos cond2,
          show c.addr 12+52 = c.addr 64 from addr_add c 12 52] at h
        exact h
      obtain ⟨t, steps, done, mem⟩ := reject c plat s5 p3 (read_put _ _ _) l5 k5 before.linkAligned
      refine ⟨t, ?_, done, mem⟩
      unfold entryTrace
      rw [if_neg oversized, if_pos past]
      exact prefixTrace r4 (trace_cons 12 _ (by decide) r5 (read_put _ _ _) rfl steps)
    · rw [if_neg past]
      let q := {p3 with first := c.space+8}
      let s5 := put (put s4 .nextPC (c.addr 16)) .PC (c.addr 16)
      let s6 := advance s5 (c.addr 20) .x15 (c.space+8)
      have l5 : Live c s5 := pcLive c (stagedLive c l4 _) _
      have l6 : Live c s6 := advanceLive c l5 _ _ _ (by simp [ScratchRegister])
      have k5 : ScalarRegisters p3 s5 := movePC p3 s4 _ k4
      have k6 : ScalarRegisters q s6 := by
        obtain ⟨a,b,z,d,e,f,g,h⟩ := k5
        constructor <;> simp [q,s6,advance,put,Std.ExtDHashMap.get?_insert,a,b,z,d,e,f,g,h]
      have cond2 : ¬ p3.count.toNat ≤ p3.cursor.toNat := past
      have tgt5 : scalarNext p3 (c.addr 12) 12 = c.addr 16 := by
        simp only [scalarNext, if_neg cond2, show c.addr 12+4 = c.addr 16 from addr_add c 12 4]
      have r5 : retire.run s4 = .ok true s5 := by
        have h := straight c plat s4 p3 12 16 l4 k4 (read_put _ _ _) (by decide) (by decide) (by decide) tgt5
        rw [show (expandedAt 12).get!.1 = 4 by rfl, initStage, scalarAfter, if_neg cond2] at h
        exact h
      have r6 : retire.run s5 = .ok true s6 := by
        have h := straight c plat s5 p3 16 20 l5 k5 (read_put _ _ _) (by decide) (by decide) (by decide) (addr_add c 16 4)
        rw [show (expandedAt 16).get!.1 = 4 by rfl, initStage, scalarAfter,
          show p3.space = c.space from before.space] at h
        exact h
      refine ⟨s6, q, ?_, ⟨read_put _ _ _, l6, k6, before.linkAligned, before.space, ?_, ?_, rfl⟩, rfl, rfl⟩
      · unfold entryTrace
        rw [if_neg oversized, if_neg past]
        exact prefixTrace r4 (trace_cons 12 _ (by decide) r5 (read_put _ _ _) rfl
          (trace_cons 16 _ (by decide) r6 (read_put _ _ _) rfl (Traced.nil _)))
      · exact (BitVec.ofNat_toNat 64 (index c)).symm
      · exact (BitVec.ofNat_toNat 64 (count c)).symm

/-- A successful removal initializes its six scratch words itself. -/
theorem entry_ready (c : RunContext) (link : Address) (plat : Platform c)
    (pc : c.initial.regs.get? .PC = some (c.addr 0))
    (ret : c.initial.regs.get? .x1 = some link)
    (aligned : Sail.BitVec.access link 0 = 0#1)
    (space : c.initial.regs.get? .x10 = some c.space)
    (arg : c.initial.regs.get? .x11 = some c.indexPtr)
    (small : (count c).toNat ≤ (capacity c).toNat) (live : (index c).toNat < (count c).toNat) :
    ∃ s p, Traced c (entryTrace c) c.initial s ∧ LoopReady c p s (index c).toNat (count c).toNat ∧
      p.link = link ∧ s.mem = c.initial.mem := by
  let s1 := advance c.initial (c.addr 4) .x14 (count c)
  let s2 := advance s1 (c.addr 6) .x12 (index c)
  let s3 := advance s2 (c.addr 8) .x13 (capacity c)
  have live0 : Live c c.initial := resident_refl _ _
  have l1 : Live c s1 := advanceLive c live0 _ _ _ (by simp [ScratchRegister])
  have l2 : Live c s2 := advanceLive c l1 _ _ _ (by simp [ScratchRegister])
  have l3 : Live c s3 := advanceLive c l2 _ _ _ (by simp [ScratchRegister])
  let p : ScalarInputs := ⟨link,c.space,capacity c,index c,count c,c.space+8,0,0⟩
  let s4 := put (put s3 .nextPC (c.addr 12)) .PC (c.addr 12)
  let s5 := put (put s4 .nextPC (c.addr 16)) .PC (c.addr 16)
  let s6 := advance s5 (c.addr 20) .x15 (c.space+8)
  have l4 : Live c s4 := pcLive c (stagedLive c l3 _) _
  have l5 : Live c s5 := pcLive c (stagedLive c l4 _) _
  have l6 : Live c s6 := advanceLive c l5 _ _ _ (by simp [ScratchRegister])
  have k3 : ScalarReads 8 p s3 := by
    constructor <;> simp [p,s3,s2,s1,advance,put,Std.ExtDHashMap.get?_insert,ret,space]
  have k4 : ScalarReads 12 p s4 := by
    constructor <;> simp [s4,put,Std.ExtDHashMap.get?_insert,k3.link,k3.space,k3.cap,k3.cursor,k3.count]
  have k5 : ScalarReads 16 p s5 := by
    constructor <;> simp [s5,put,Std.ExtDHashMap.get?_insert,k4.link,k4.space,k4.cap,k4.cursor,k4.count]
  have k6 : LoopRegs p s6 := by
    constructor <;> simp [s6,advance,put,Std.ExtDHashMap.get?_insert,k5.link,k5.space,k5.cap,k5.cursor,k5.count]
    all_goals rfl
  have ok : ¬ p.cap.toNat < p.count.toNat := Nat.not_lt.mpr small
  have good : ¬ p.count.toNat ≤ p.cursor.toNat := Nat.not_le_of_gt live
  have r4 : retire.run s3 = .ok true s4 := by
    have tgt : scalarNext p (c.addr 8) 8 = c.addr 12 := by
      rw [scalarNext,if_neg ok];exact addr_add c 8 4
    have h := straight_partial c plat s3 p 8 12 l3 k3 (read_put _ _ _) (by decide) (by decide) (by decide) tgt
    rw [show (expandedAt 8).get!.1 = 4 by rfl,initStage,scalarAfter,if_neg ok] at h
    exact h
  have r5 : retire.run s4 = .ok true s5 := by
    have tgt : scalarNext p (c.addr 12) 12 = c.addr 16 := by
      rw [scalarNext,if_neg good];exact addr_add c 12 4
    have h := straight_partial c plat s4 p 12 16 l4 k4 (read_put _ _ _) (by decide) (by decide) (by decide) tgt
    rw [show (expandedAt 12).get!.1 = 4 by rfl,initStage,scalarAfter,if_neg good] at h
    exact h
  have r6 : retire.run s5 = .ok true s6 := by
    have h := straight_partial c plat s5 p 16 20 l5 k5 (read_put _ _ _) (by decide) (by decide) (by decide)
      (addr_add c 16 4)
    rw [show (expandedAt 16).get!.1 = 4 by rfl,initStage,scalarAfter] at h
    exact h
  refine ⟨s6,p,?_,⟨read_put _ _ _,l6,k6,aligned,rfl,?_,?_,rfl⟩,rfl,rfl⟩
  · unfold entryTrace
    rw [if_neg (Nat.not_lt.mpr small),if_neg (Nat.not_le_of_gt live)]
    exact entry_loads c plat pc space arg r4 (trace_cons 12 _ (by decide) r5 (read_put _ _ _) rfl
      (trace_cons 16 _ (by decide) r6 (read_put _ _ _) rfl (Traced.nil _)))
  · exact (BitVec.ofNat_toNat 64 (index c)).symm
  · exact (BitVec.ofNat_toNat 64 (count c)).symm

theorem entry : EntryExpected := by
  intro c p before
  have result := entry_traced c p before
  by_cases large : (capacity c).toNat < (count c).toNat
  · simp only [if_pos large] at result ⊢
    obtain ⟨t, trace, done, mem⟩ := result
    have steps := traced_steps trace
    simpa [entryTrace, entryPrefix, rejectTrace, large] using
      (show ∃ t, (retireSteps (entryTrace c).length).run c.initial = .ok true t ∧
        Returned c t p.link 2 ∧ t.mem = c.initial.mem from ⟨t, steps, done, mem⟩)
  · simp only [if_neg large] at result ⊢
    by_cases past : (count c).toNat ≤ (index c).toNat
    · simp only [if_pos past] at result ⊢
      obtain ⟨t, trace, done, mem⟩ := result
      have steps := traced_steps trace
      simpa [entryTrace, entryPrefix, rejectTrace, large, past] using
        (show ∃ t, (retireSteps (entryTrace c).length).run c.initial = .ok true t ∧
          Returned c t p.link 2 ∧ t.mem = c.initial.mem from ⟨t, steps, done, mem⟩)
    · simp only [if_neg past] at result ⊢
      obtain ⟨t, q, trace, done, link, mem⟩ := result
      have steps := traced_steps trace
      simpa [entryTrace, entryPrefix, large, past] using
        (show ∃ t q, (retireSteps (entryTrace c).length).run c.initial = .ok true t ∧
          LoopHead c q t (index c).toNat (count c).toNat ∧ q.link = p.link ∧ t.mem = c.initial.mem from
          ⟨t, q, steps, done, link, mem⟩)

theorem patchWord_mem_eq (s t : RAMMachine) (physical value : Address) (h : s.mem = t.mem) :
    (patchWord s physical value).mem = (patchWord t physical value).mem := by
  simp [patchWord, patchRAM, show List.range 8 = [0,1,2,3,4,5,6,7] by decide, h]

private theorem copyState_mem_eq (c : RunContext) (s t : RAMMachine) (i : Nat) (h : s.mem = t.mem) :
    (copyState c s i).mem = (copyState c t i).mem := by
  unfold copyState
  dsimp only
  rw [wordAt_mem_eq c s t _ h]
  have afterLow := patchWord_mem_eq s t (c.physical (slotAddr c.space i)) (wordAt c t (iterationSource c i)) h
  rw [wordAt_mem_eq c _ _ _ afterLow]
  exact patchWord_mem_eq _ _ _ _ afterLow

private theorem copyLoop_succ (c : RunContext) (s : RAMMachine) (i fuel : Nat) :
    copyLoop c s i (fuel+1) = copyLoop c (copyState c s i) (i+1) fuel := by
  unfold copyLoop
  rfl

private theorem copyLoop_mem_eq (c : RunContext) (s t : RAMMachine) (i fuel : Nat) (h : s.mem = t.mem) :
    (copyLoop c s i fuel).mem = (copyLoop c t i fuel).mem := by
  induction fuel generalizing s t i with
  | zero => exact h
  | succ fuel ih =>
    rw [copyLoop_succ c s i fuel, copyLoop_succ c t i fuel]
    exact ih (copyState c s i) (copyState c t i) (i+1) (copyState_mem_eq c s t i h)

private theorem retireSteps_add {s t : RAMMachine} (before after : Nat)
    (ran : (retireSteps before).run s = .ok true t) :
    (retireSteps (before+after)).run s = (retireSteps after).run t := by
  induction before generalizing s with
  | zero =>
    change EStateM.Result.ok true s = .ok true t at ran
    simp only [EStateM.Result.ok.injEq, true_and] at ran
    simp [ran]
  | succ before ih =>
    cases h : retire.run s with
    | error e u =>
      change (do let yes ← retire; if yes then retireSteps before else pure false).run s = _ at ran
      simp only [run_bind, h] at ran
      contradiction
    | ok flag mid =>
      cases flag
      · change (do let yes ← retire; if yes then retireSteps before else pure false).run s = _ at ran
        simp only [run_bind, h, Bool.false_eq_true, if_false, run_pure] at ran
        simp only [EStateM.Result.ok.injEq, Bool.false_eq_true, false_and] at ran
      · have old := retireSteps_succ before h
        rw [old] at ran
        rw [show before+1+after = (before+after)+1 by omega, retireSteps_succ _ h]
        exact ih ran

private theorem loop (c : RunContext) (plat : Platform c) (fuel i n : Nat)
    (s : RAMMachine) (p : ScalarInputs) (head : LoopHead c p s i n)
    (small : n ≤ (capacity c).toNat) (finish : i+fuel = n-1) :
    ∃ t q, (retireSteps (10*fuel)).run s = .ok true t ∧ LoopHead c q t (n-1) n ∧
      q.link = p.link ∧ t.mem = (copyLoop c s i fuel).mem := by
  induction fuel generalizing i s p with
  | zero =>
    have hi : i = n-1 := by omega
    subst i
    exact ⟨s, p, rfl, head, rfl, rfl⟩
  | succ fuel ih =>
    obtain ⟨u, q, first, next, link, mem⟩ := iteration c s p i n plat head small (by omega)
    obtain ⟨t, r, rest, tail, target, contents⟩ := ih (i+1) u q next (by omega)
    have sequence : (retireSteps (10 * (fuel+1))).run s = .ok true t := by
      rw [show 10*(fuel+1) = 10 + 10*fuel by omega, retireSteps_add 10 (10*fuel) first]
      exact rest
    refine ⟨t, r, sequence, tail, target.trans link, contents.trans ?_⟩
    rw [copyLoop_succ c s i fuel]
    exact copyLoop_mem_eq c u (copyState c s i) (i+1) fuel mem

theorem call : CallExpected := by
  intro c p before
  let n := (count c).toNat
  let i := (index c).toNat
  have capBound : (capacity c).toNat ≤ 6 := by
    rcases before.live.capacitySupported with h | h <;> omega
  have start := entry c p before
  change (if (capacity c).toNat < n then _ else if n ≤ i then _ else _) at start
  by_cases large : (capacity c).toNat < n
  · rw [if_pos large] at start
    obtain ⟨t, steps, returned, mem⟩ := start
    have countSteps : callSteps c = 6 := if_pos large
    have invalid : ¬ (n ≤ (capacity c).toNat ∧ i < n) := by omega
    have status : Quic.RangesRemove.status n i (capacity c).toNat = 2 := by
      simp [Quic.RangesRemove.status, invalid]
    refine ⟨t, countSteps ▸ steps, by omega, ?_, ?_⟩
    · change Returned c t p.link (Quic.RangesRemove.status n i (capacity c).toNat).toBitVec
      rw [status]
      exact returned
    · unfold callRAM
      rw [if_neg invalid]
      exact mem
  · rw [if_neg large] at start
    by_cases past : n ≤ i
    · rw [if_pos past] at start
      obtain ⟨t, steps, returned, mem⟩ := start
      have countSteps : callSteps c = 7 := by
        unfold callSteps
        rw [if_neg large, if_pos past]
      have invalid : ¬ (n ≤ (capacity c).toNat ∧ i < n) := by omega
      have status : Quic.RangesRemove.status n i (capacity c).toNat = 2 := by
        simp [Quic.RangesRemove.status, invalid]
      refine ⟨t, countSteps ▸ steps, by omega, ?_, ?_⟩
      · change Returned c t p.link (Quic.RangesRemove.status n i (capacity c).toNat).toBitVec
        rw [status]
        exact returned
      · unfold callRAM
        rw [if_neg invalid]
        exact mem
    · rw [if_neg past] at start
      obtain ⟨u, q, first, head, link, initialMem⟩ := start
      have wf : n ≤ (capacity c).toNat ∧ i < n := ⟨by omega, by omega⟩
      let fuel := n - 1 - i
      obtain ⟨v, r, middle, loopHead, link2, mem⟩ :=
        loop c before.live fuel i n u q head (by omega) (by dsimp [fuel]; omega)
      obtain ⟨t, last, returned, finalMem⟩ :=
        exit c r v n before.live loopHead (by omega) wf.1
      have countSteps : callSteps c = 6+10*fuel+6 := by
        unfold callSteps
        rw [if_neg large, if_neg past]
        change 12+10*fuel = _
        omega
      have bound : callSteps c ≤ 62 := by
        rw [countSteps]
        dsimp [fuel]
        omega
      have status : Quic.RangesRemove.status n i (capacity c).toNat = 0 := by
        simp [Quic.RangesRemove.status, wf]
      refine ⟨t, ?_, bound, ?_, ?_⟩
      · rw [countSteps, show 6+10*fuel+6 = 6+(10*fuel+6) by omega,
          retireSteps_add 6 _ first, retireSteps_add (10*fuel) 6 middle]
        exact last
      · change Returned c t p.link (Quic.RangesRemove.status n i (capacity c).toNat).toBitVec
        rw [status, ← link, ← link2]
        exact returned
      · unfold callRAM
        rw [if_pos wf]
        refine finalMem.trans ?_
        have nWord : BitVec.ofNat 64 n = count c := BitVec.ofNat_toNat 64 (count c)
        rw [nWord]
        have hm := mem.trans (copyLoop_mem_eq c u c.initial i fuel initialMem)
        simp [patchRAM, hm, fuel, n, i]

private theorem loopTrace_succ (c : RunContext) (i fuel : Nat) :
    loopTrace c i (fuel+1) = iterationTrace c i ++ loopTrace c (i+1) fuel := by
  unfold loopTrace
  rfl

private theorem loopTrace_length (c : RunContext) (i fuel : Nat) : (loopTrace c i fuel).length = 10*fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [loopTrace_succ, List.length_append, ih]
    change 10+10*fuel = _
    omega

theorem callTrace_length (c : RunContext) : (callTrace c).length = callSteps c := by
  let n := (count c).toNat
  let i := (index c).toNat
  by_cases large : (capacity c).toNat < n
  · have bad : ¬ (n ≤ (capacity c).toNat ∧ i < n) := by omega
    simp [callTrace, callSteps, entryTrace, entryPrefix, rejectTrace, large, bad, n, i]
  · by_cases past : n ≤ i
    · have bad : ¬ (n ≤ (capacity c).toNat ∧ i < n) := by omega
      simp [callTrace, callSteps, entryTrace, entryPrefix, rejectTrace, large, bad, past, n, i]
    · have good : n ≤ (capacity c).toNat ∧ i < n := by omega
      simp only [callTrace, callSteps]
      rw [if_neg large, if_neg past, if_pos good, List.length_append, List.length_append, loopTrace_length]
      unfold entryTrace
      rw [if_neg large, if_neg past]
      change 6 + 10*(n - 1 - i) + 6 = _
      omega

private theorem loop_ready (c : RunContext) (plat : Platform c) (fuel i n : Nat)
    (s : RAMMachine) (p : ScalarInputs) (head : LoopReady c p s i n)
    (small : n ≤ (capacity c).toNat) (finish : i+fuel = n-1) :
    ∃ t q, Traced c (loopTrace c i fuel) s t ∧ LoopReady c q t (n-1) n ∧
      q.link = p.link ∧ t.mem = (copyLoop c s i fuel).mem := by
  induction fuel generalizing i s p with
  | zero =>
    have hi : i = n-1 := by omega
    subst i
    exact ⟨s,p,Traced.nil _,head,rfl,rfl⟩
  | succ fuel ih =>
    obtain ⟨u,q,first,next,link,mem⟩ := iteration_ready c s p i n plat head small (by omega)
    obtain ⟨t,r,rest,tail,target,contents⟩ := ih (i+1) u q next.ready (by omega)
    refine ⟨t,r,by rw [loopTrace_succ];exact trace_append first rest,tail,target.trans link,contents.trans ?_⟩
    rw [copyLoop_succ c s i fuel]
    exact copyLoop_mem_eq c u (copyState c s i) (i+1) fuel mem

/-- A caller removing a known active slot needs only the ABI inputs.
    No assumption is made about prior contents of x12 through x17. -/
theorem call_ready (c : RunContext) (link : Address) (plat : Platform c)
    (pc : c.initial.regs.get? .PC = some (c.addr 0))
    (ret : c.initial.regs.get? .x1 = some link)
    (aligned : Sail.BitVec.access link 0 = 0#1)
    (space : c.initial.regs.get? .x10 = some c.space)
    (arg : c.initial.regs.get? .x11 = some c.indexPtr)
    (small : (count c).toNat ≤ (capacity c).toNat) (live : (index c).toNat < (count c).toNat) :
    ∃ t, Traced c (callTrace c) c.initial t ∧ t.regs.get? .PC = some link ∧
      t.regs.get? .x10 = some 0 ∧ Live c t ∧ t.mem = (callRAM c).mem := by
  let n := (count c).toNat
  let i := (index c).toNat
  let fuel : Nat := n - 1 - i
  have ok : n ≤ (capacity c).toNat ∧ i < n := ⟨small,live⟩
  obtain ⟨s,p,first,head,link1,initial⟩ := entry_ready c link plat pc ret aligned space arg small live
  obtain ⟨u,q,middle,next,link2,mem⟩ := loop_ready c plat fuel i n s p head small (by unfold fuel;omega)
  obtain ⟨t,last,done,code,frame,_,finalMem⟩ := exit_ready c q u n plat next (by omega) small
  refine ⟨t,?_,by rw [done,link2,link1],code,frame,?_⟩
  · unfold callTrace
    rw [if_pos ok]
    exact trace_append (trace_append first middle) last
  · unfold callRAM
    rw [if_pos ok]
    refine finalMem.trans ?_
    have nWord : BitVec.ofNat 64 n = count c := BitVec.ofNat_toNat 64 (count c)
    rw [nWord]
    have hm := mem.trans (copyLoop_mem_eq c s c.initial i fuel initial)
    simp [patchRAM,hm,fuel,n,i]

private theorem loop_trace (c : RunContext) (plat : Platform c) (fuel i n : Nat)
    (s : RAMMachine) (p : ScalarInputs) (head : LoopHead c p s i n)
    (small : n ≤ (capacity c).toNat) (finish : i+fuel = n-1) :
    ∃ t q, Traced c (loopTrace c i fuel) s t ∧ LoopHead c q t (n-1) n := by
  induction fuel generalizing i s p with
  | zero =>
    have hi : i = n-1 := by omega
    subst i
    exact ⟨s, p, Traced.nil _, head⟩
  | succ fuel ih =>
    obtain ⟨u, q, first, next, _, _⟩ := iteration_traced c s p i n plat head small (by omega)
    obtain ⟨t, r, rest, tail⟩ := ih (i+1) u q next (by omega)
    exact ⟨t, r, by rw [loopTrace_succ]; exact trace_append first rest, tail⟩

theorem call_traced : CallTraceExpected := by
  intro c p before
  let n := (count c).toNat
  let i := (index c).toNat
  have capBound : (capacity c).toNat ≤ 6 := by
    rcases before.live.capacitySupported with h | h <;> omega
  have start := entry_traced c p before
  change (if (capacity c).toNat < n then _ else if n ≤ i then _ else _) at start
  have full : ∃ t, Traced c (callTrace c) c.initial t := by
    by_cases valid : n ≤ (capacity c).toNat ∧ i < n
    · have small : ¬ (capacity c).toNat < n := by omega
      have inRange : ¬ n ≤ i := by omega
      rw [if_neg small, if_neg inRange] at start
      obtain ⟨s, q, first, head, _, _⟩ := start
      obtain ⟨u, r, mid, next⟩ := loop_trace c before.live (n - 1 - i) i n s q head (by omega) (by omega)
      obtain ⟨t, last, _, _⟩ := exit_traced c r u n before.live next (by omega) valid.1
      refine ⟨t, ?_⟩
      unfold callTrace
      rw [if_pos valid]
      exact trace_append (trace_append first mid) last
    · unfold callTrace
      rw [if_neg valid]
      by_cases large : (capacity c).toNat < n
      · rw [if_pos large] at start
        obtain ⟨t, trace, _, _⟩ := start
        exact ⟨t, trace⟩
      · have past : n ≤ i := by omega
        rw [if_neg large, if_pos past] at start
        obtain ⟨t, trace, _, _⟩ := start
        exact ⟨t, trace⟩
  obtain ⟨t, trace⟩ := full
  obtain ⟨u, ran, _, returned, mem⟩ := call c p before
  have same := traced_steps trace
  rw [callTrace_length, ran] at same
  simp only [EStateM.Result.ok.injEq, true_and] at same
  subst t
  exact ⟨u, trace, returned, mem⟩

theorem callTrace_public (c d : RunContext) (base : c.base = d.base) (space : c.space = d.space)
    (indexPtr : c.indexPtr = d.indexPtr) (nr : count c = count d) (idx : index c = index d) (cap : capacity c = capacity d) :
    callTrace c = callTrace d := by
  have evt (off : Nat) (data : Option Access) : event c off data = event d off data := by
    simp [event, RunContext.addr, base]
  have iter (i : Nat) : iterationTrace c i = iterationTrace d i := by
    simp [iterationTrace, iterationSource, slotAddr, space, evt]
  have loopEq (i fuel : Nat) : loopTrace c i fuel = loopTrace d i fuel := by
    induction fuel generalizing i with
    | zero => rfl
    | succ fuel ih => rw [loopTrace_succ, loopTrace_succ, iter, ih]
  have entryEq : entryTrace c = entryTrace d := by
    simp [entryTrace, entryPrefix, rejectTrace, space, indexPtr, nr, idx, cap, evt]
  have exitEq : exitTrace c = exitTrace d := by simp [exitTrace, space, evt]
  simp only [callTrace, nr, idx, cap, entryEq, loopEq, exitEq]

theorem observed_trace : ObservedTraceExpected := by
  intro c d p q before after base space inputPtr nr idx cap target
  obtain ⟨t, left, ret1, _⟩ := call_traced c p before
  obtain ⟨u, right, ret2, _⟩ := call_traced d q after
  rw [← callTrace_public c d base space inputPtr nr idx cap] at right
  exact ⟨callTrace c, t, u, left, right, ret1.pc.trans (by rw [target, ret2.pc])⟩

end Quic.RangesRemove.RISCV64
