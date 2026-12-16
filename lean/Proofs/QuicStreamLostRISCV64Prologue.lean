import Proofs.QuicStreamLostRISCV64Ready
noncomputable section
namespace Quic.StreamLoss.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Sail.ConcurrencyInterfaceV1.PreSail
open HeapAlloc.RISCV64 (patch)
set_option linter.unusedSimpArgs false

theorem loadWord (c : Call) (st : stable c.g s)
    (imm : BitVec 12) (rs : regidx) (rd : regidx) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (scope : canRead c.g.d.b (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0)
    (dest : (wX_bits rd (mappedBytes (mapping c.g s) (pointer+sign_extend (m := 64) imm) 8)).run s =
      .ok () t) :
    (execute_LOAD imm rs rd false 8).run s = .ok (.Retire_Success ()) t := by
  obtain ⟨translate, data, unmasked, _⟩ := c.loaded.loads s st _ 8 scope
  have ram : OrdinaryRead (mapping c.g s) s (pointer+sign_extend (m := 64) imm) 8 (.Load .Data) :=
    ⟨⟨_, translate, data⟩⟩
  obtain ⟨status, mode, atStatus, mp, translation⟩ := c.loaded.translation s st
  have user := (c.loaded.live s st).1
  have access := registerWordRead rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : Address, extend_value false v = v from
    fun v => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  simp only [run_bind, dest, run_pure, RETIRE_SUCCESS]

theorem virtualWrite (c : Call) (st : stable c.g s)
    (address : Address) (scope : canWrite c.g.d.b address 8)
    (aligned : address.toNat % 8 = 0) (value : BitVec 64) :
    (vmem_write_addr (.Virtaddr address) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (patch s (c.g.physical address) 8 value) := by
  have ram := c.loaded.stores s st address 8 scope
  obtain ⟨status, mode, storedStatus, userPrivilege, selected⟩ := c.loaded.translation s st
  have ms := run_read s .mstatus status storedStatus
  have pl := run_read s .cur_privilege .User (c.loaded.live s st).1
  have priv : (effectivePrivilege (.Store .Data) status .User).run s = .ok .User s := by
    simp [effectivePrivilege, userPrivilege]
  have align := read_word_aligned address aligned
  have storeAddress := ram.trans
  have permit := ram.permit
  have page := ram.page
  have data := ram.data value
  have low : Sail.BitVec.extractLsb value 63 0 = value := by
    change value.extractLsb' 0 64 = value
    exact BitVec.extractLsb'_eq_self
  simp only [EStateM.run] at ms pl priv selected storeAddress permit page data
  simp [vmem_write_addr, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, align, Functions.not, bits_of_virtaddr, page, ms, pl, priv,
    selected, sys_misaligned_order_decreasing, storeAddress, permit, data, low, PreSail.assert,
    is_store_conditional]
  rfl

theorem storeWord (c : Call) (st : stable c.g s)
    (imm : BitVec 12) (base src : regidx) (pointer value : Address)
    (ptr : (rX_bits base).run s = .ok pointer s) (readSrc : (rX_bits src).run s = .ok value s)
    (scope : canWrite c.g.d.b (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0) :
    (execute_STORE imm src base 8).run s =
      .ok (.Retire_Success ()) (patch s (c.g.physical (pointer+sign_extend (m := 64) imm)) 8
        (value.setWidth (8*8))) := by
  have grant := c.loaded.stores s st _ 8 scope
  have unm := grant.unmasked
  have writes := virtualWrite c st _ scope align value
  have access :
      (vmem_write base (sign_extend imm) 8 (value.setWidth (8*8)) (.Store .Data) false false false).run s =
        .ok (.Ok true) (patch s (c.g.physical (pointer+sign_extend (m := 64) imm)) 8 (value.setWidth (8*8))) := by
    simp only [EStateM.run] at ptr unm writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, ptr, unm, writes,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8*8) =
      value.setWidth (8*8) := by
    change (value.extractLsb' 0 64).setWidth 64 = value.setWidth 64
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, width, readSrc]
  erw [low, access]
  rfl

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail

open HeapAlloc.RISCV64 (patch)

structure Saving (c : Call) (j pc : Nat) (s : RAMMachine) : Prop where
  view : View c c.g.d.m j s
  stable : stable c.g s
  frame : Frame c s
  sp : s.regs.get? .x2 = some (RVBody.frame c.g.d.b).base
  pcAt : s.regs.get? .PC = some (Offset c.g.d.b.entry pc)
  keep : ∀ r, r ≠ .x2 → r ≠ .PC → r ≠ .nextPC → s.regs.get? r = c.g.s.regs.get? r

theorem stackWrite (c : Call) {j : Nat} (hj : j < 13) :
    canWrite c.g.d.b (savedAt c.g.d j) 8 := by
  have top : 8*j+8 ≤ stackLimit .linuxRV := by change _ ≤ 144;omega
  exact ⟨rfl, (stackRead c hj).2.1,.inr (slotWithin c.g.d top)⟩

theorem readOrig (c : Call) (r : Register) [Inhabited (RegisterType r)] (hr : r ∈ saved) :
    c.g.s.regs.get? r = some (reg c.g.s r) := by
  have h := c.loaded.registers r hr
  unfold reg
  cases eq : c.g.s.regs.get? r <;> simp [eq] at *

def save (c : Call) (s : RAMMachine) (j n : Nat) :=
  patch (phase c s n) (c.g.physical (savedAt c.g.d j)) 8 (savedValue c.g.s j)

theorem saveOne {j pc : Nat} (h : Saving c j pc s) (hj : j < 13) (n : Nat) :
    Saving c (j+1) n (setReg (save c s j n) .PC (Offset c.g.d.b.entry n)) := by
  have control := patchControl c (phase c s n) (savedAt c.g.d j) (savedValue c.g.s j) (stackWrite c hj)
  have st : stable c.g (phase c s n) := h.stable.set .nextPC _ (by simp [scratch])
  have fr : Frame c (phase c s n) := h.frame
  have stable' : stable c.g (save c s j n) := st.extend (restrictFrame control)
  have fr' : Frame c (save c s j n) := fr.extend control
  refine ⟨?_,stable'.set .PC _ (by simp [scratch]),fr',?_,read_put _ _ _,?_⟩
  · have lt : j < saveCount .linuxRV := hj
    change MemoryView _ _ _ _ (mappedBytesView _ (patch (phase c s n) _ 8 _))
    rw [putView c _ _ _ (savedFits c.g.d lt) (stackWrite c hj)]
    exact h.view.save lt
  · exact (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans h.sp)
  · intro r r2 pc' next
    exact (read_put_other _ _ _ _ pc').trans ((read_put_other _ _ _ _ next).trans (h.keep r r2 pc' next))

theorem writeSaved {j pc : Nat} (h : Saving c j pc s) (hj : j < 13) (n : Nat)
    (imm : BitVec 12) (r : regidx) (eq : sign_extend (m := 64) imm = BitVec.ofNat 64 (8*j))
    (rd : (rX_bits r).run (phase c s n) = .ok (savedValue c.g.s j) (phase c s n)) :
    (execute_STORE imm r (.Regidx 2) 8).run (phase c s n) = .ok (.Retire_Success ()) (save c s j n) := by
  have st : stable c.g (phase c s n) := h.stable.set .nextPC _ (by simp [scratch])
  have get : (phase c s n).regs.get? .x2 = some (frame c.g.d.b).base :=
    (read_put_other _ _ _ _ (by decide)).trans h.sp
  have sp : (rX_bits (.Regidx 2)).run (phase c s n) = .ok (frame c.g.d.b).base (phase c s n) := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
  have addr : (frame c.g.d.b).base + sign_extend (m := 64) imm = savedAt c.g.d j := by rw [eq];rfl
  have scope : canWrite c.g.d.b ((frame c.g.d.b).base + sign_extend (m := 64) imm) 8 := by
    rw [addr];exact stackWrite c hj
  have step := storeWord c st imm _ r _ _ sp rd scope scope.2.1
  rw [addr] at step
  exact step

theorem run2 (h : Saving c 0 2 s) :
    let t := setReg (save c s 0 4) .PC (Offset c.g.d.b.entry 4)
    Tracked c s [cpu c.g.d.key 2 [(.write,(frame c.g.d.b).base,8)]] t ∧ Saving c 1 4 t := by
  let q := phase c s 4
  refine ⟨tick (c := c) (i := 2) (t := save c s 0 4)
    (store_present c s 4 rfl) 1 (by decide) rfl
    (by decide) h.pcAt h.stable 4 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,(frame c.g.d.b).base,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    have a := stackWrite c (j := 0) (by decide)
    rw [saveAddr] at a
    simpa [Offset] using a
  · have get : q.regs.get? .x1 = some (savedValue c.g.s 0) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x1 (by decide) (by decide) (by decide)).trans (readOrig c .x1 (by simp [saved])))
    exact writeSaved h (by decide) 4 0 (.Regidx 1) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run4 (h : Saving c 1 4 s) :
    let t := setReg (save c s 1 6) .PC (Offset c.g.d.b.entry 6)
    Tracked c s [cpu c.g.d.key 4 [(.write,Offset (frame c.g.d.b).base 8,8)]] t ∧ Saving c 2 6 t := by
  let q := phase c s 6
  refine ⟨tick (c := c) (i := 4) (t := save c s 1 6)
    (store_present c s 6 rfl) 2 (by decide) rfl
    (by decide) h.pcAt h.stable 6 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 1) (by decide)
  · have get : q.regs.get? .x8 = some (savedValue c.g.s 1) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x8 (by decide) (by decide) (by decide)).trans (readOrig c .x8 (by simp [saved])))
    exact writeSaved h (by decide) 6 8 (.Regidx 8) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run6 (h : Saving c 2 6 s) :
    let t := setReg (save c s 2 8) .PC (Offset c.g.d.b.entry 8)
    Tracked c s [cpu c.g.d.key 6 [(.write,Offset (frame c.g.d.b).base 16,8)]] t ∧ Saving c 3 8 t := by
  let q := phase c s 8
  refine ⟨tick (c := c) (i := 6) (t := save c s 2 8)
    (store_present c s 8 rfl) 3 (by decide) rfl
    (by decide) h.pcAt h.stable 8 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 16,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 2) (by decide)
  · have get : q.regs.get? .x9 = some (savedValue c.g.s 2) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x9 (by decide) (by decide) (by decide)).trans (readOrig c .x9 (by simp [saved])))
    exact writeSaved h (by decide) 8 16 (.Regidx 9) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run8 (h : Saving c 3 8 s) :
    let t := setReg (save c s 3 10) .PC (Offset c.g.d.b.entry 10)
    Tracked c s [cpu c.g.d.key 8 [(.write,Offset (frame c.g.d.b).base 24,8)]] t ∧ Saving c 4 10 t := by
  let q := phase c s 10
  refine ⟨tick (c := c) (i := 8) (t := save c s 3 10)
    (store_present c s 10 rfl) 4 (by decide) rfl
    (by decide) h.pcAt h.stable 10 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 24,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 3) (by decide)
  · have get : q.regs.get? .x18 = some (savedValue c.g.s 3) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x18 (by decide) (by decide) (by decide)).trans (readOrig c .x18 (by simp [saved])))
    exact writeSaved h (by decide) 10 24 (.Regidx 18) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run10 (h : Saving c 4 10 s) :
    let t := setReg (save c s 4 12) .PC (Offset c.g.d.b.entry 12)
    Tracked c s [cpu c.g.d.key 10 [(.write,Offset (frame c.g.d.b).base 32,8)]] t ∧ Saving c 5 12 t := by
  let q := phase c s 12
  refine ⟨tick (c := c) (i := 10) (t := save c s 4 12)
    (store_present c s 12 rfl) 5 (by decide) rfl
    (by decide) h.pcAt h.stable 12 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 32,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 4) (by decide)
  · have get : q.regs.get? .x19 = some (savedValue c.g.s 4) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x19 (by decide) (by decide) (by decide)).trans (readOrig c .x19 (by simp [saved])))
    exact writeSaved h (by decide) 12 32 (.Regidx 19) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run12 (h : Saving c 5 12 s) :
    let t := setReg (save c s 5 14) .PC (Offset c.g.d.b.entry 14)
    Tracked c s [cpu c.g.d.key 12 [(.write,Offset (frame c.g.d.b).base 40,8)]] t ∧ Saving c 6 14 t := by
  let q := phase c s 14
  refine ⟨tick (c := c) (i := 12) (t := save c s 5 14)
    (store_present c s 14 rfl) 6 (by decide) rfl
    (by decide) h.pcAt h.stable 14 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 40,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 5) (by decide)
  · have get : q.regs.get? .x20 = some (savedValue c.g.s 5) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x20 (by decide) (by decide) (by decide)).trans (readOrig c .x20 (by simp [saved])))
    exact writeSaved h (by decide) 14 40 (.Regidx 20) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run14 (h : Saving c 6 14 s) :
    let t := setReg (save c s 6 16) .PC (Offset c.g.d.b.entry 16)
    Tracked c s [cpu c.g.d.key 14 [(.write,Offset (frame c.g.d.b).base 48,8)]] t ∧ Saving c 7 16 t := by
  let q := phase c s 16
  refine ⟨tick (c := c) (i := 14) (t := save c s 6 16)
    (store_present c s 16 rfl) 7 (by decide) rfl
    (by decide) h.pcAt h.stable 16 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 48,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 6) (by decide)
  · have get : q.regs.get? .x21 = some (savedValue c.g.s 6) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x21 (by decide) (by decide) (by decide)).trans (readOrig c .x21 (by simp [saved])))
    exact writeSaved h (by decide) 16 48 (.Regidx 21) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run16 (h : Saving c 7 16 s) :
    let t := setReg (save c s 7 18) .PC (Offset c.g.d.b.entry 18)
    Tracked c s [cpu c.g.d.key 16 [(.write,Offset (frame c.g.d.b).base 56,8)]] t ∧ Saving c 8 18 t := by
  let q := phase c s 18
  refine ⟨tick (c := c) (i := 16) (t := save c s 7 18)
    (store_present c s 18 rfl) 8 (by decide) rfl
    (by decide) h.pcAt h.stable 18 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 56,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 7) (by decide)
  · have get : q.regs.get? .x22 = some (savedValue c.g.s 7) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x22 (by decide) (by decide) (by decide)).trans (readOrig c .x22 (by simp [saved])))
    exact writeSaved h (by decide) 18 56 (.Regidx 22) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run18 (h : Saving c 8 18 s) :
    let t := setReg (save c s 8 20) .PC (Offset c.g.d.b.entry 20)
    Tracked c s [cpu c.g.d.key 18 [(.write,Offset (frame c.g.d.b).base 64,8)]] t ∧ Saving c 9 20 t := by
  let q := phase c s 20
  refine ⟨tick (c := c) (i := 18) (t := save c s 8 20)
    (store_present c s 20 rfl) 9 (by decide) rfl
    (by decide) h.pcAt h.stable 20 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 64,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 8) (by decide)
  · have get : q.regs.get? .x23 = some (savedValue c.g.s 8) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x23 (by decide) (by decide) (by decide)).trans (readOrig c .x23 (by simp [saved])))
    exact writeSaved h (by decide) 20 64 (.Regidx 23) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run20 (h : Saving c 9 20 s) :
    let t := setReg (save c s 9 22) .PC (Offset c.g.d.b.entry 22)
    Tracked c s [cpu c.g.d.key 20 [(.write,Offset (frame c.g.d.b).base 72,8)]] t ∧ Saving c 10 22 t := by
  let q := phase c s 22
  refine ⟨tick (c := c) (i := 20) (t := save c s 9 22)
    (store_present c s 22 rfl) 10 (by decide) rfl
    (by decide) h.pcAt h.stable 22 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 72,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 9) (by decide)
  · have get : q.regs.get? .x24 = some (savedValue c.g.s 9) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x24 (by decide) (by decide) (by decide)).trans (readOrig c .x24 (by simp [saved])))
    exact writeSaved h (by decide) 22 72 (.Regidx 24) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run22 (h : Saving c 10 22 s) :
    let t := setReg (save c s 10 24) .PC (Offset c.g.d.b.entry 24)
    Tracked c s [cpu c.g.d.key 22 [(.write,Offset (frame c.g.d.b).base 80,8)]] t ∧ Saving c 11 24 t := by
  let q := phase c s 24
  refine ⟨tick (c := c) (i := 22) (t := save c s 10 24)
    (store_present c s 24 rfl) 11 (by decide) rfl
    (by decide) h.pcAt h.stable 24 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 80,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 10) (by decide)
  · have get : q.regs.get? .x25 = some (savedValue c.g.s 10) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x25 (by decide) (by decide) (by decide)).trans (readOrig c .x25 (by simp [saved])))
    exact writeSaved h (by decide) 24 80 (.Regidx 25) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run24 (h : Saving c 11 24 s) :
    let t := setReg (save c s 11 26) .PC (Offset c.g.d.b.entry 26)
    Tracked c s [cpu c.g.d.key 24 [(.write,Offset (frame c.g.d.b).base 88,8)]] t ∧ Saving c 12 26 t := by
  let q := phase c s 26
  refine ⟨tick (c := c) (i := 24) (t := save c s 11 26)
    (store_present c s 26 rfl) 12 (by decide) rfl
    (by decide) h.pcAt h.stable 26 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 88,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 11) (by decide)
  · have get : q.regs.get? .x26 = some (savedValue c.g.s 11) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x26 (by decide) (by decide) (by decide)).trans (readOrig c .x26 (by simp [saved])))
    exact writeSaved h (by decide) 26 88 (.Regidx 26) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run26 (h : Saving c 12 26 s) :
    let t := setReg (save c s 12 28) .PC (Offset c.g.d.b.entry 28)
    Tracked c s [cpu c.g.d.key 26 [(.write,Offset (frame c.g.d.b).base 96,8)]] t ∧ Saving c 13 28 t := by
  let q := phase c s 28
  refine ⟨tick (c := c) (i := 26) (t := save c s 12 28)
    (store_present c s 28 rfl) 13 (by decide) rfl
    (by decide) h.pcAt h.stable 28 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 96,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 12) (by decide)
  · have get : q.regs.get? .x27 = some (savedValue c.g.s 12) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x27 (by decide) (by decide) (by decide)).trans (readOrig c .x27 (by simp [saved])))
    exact writeSaved h (by decide) 28 96 (.Regidx 27) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem reserveFrame (c : Call) :
    let t := setReg (setReg (phase c c.g.s 2) .x2 (frame c.g.d.b).base) .PC (Offset c.g.d.b.entry 2)
    Tracked c c.g.s [cpu c.g.d.key 0 []] t ∧ Saving c 0 2 t := by
  let q := phase c c.g.s 2
  have st : stable c.g c.g.s := ⟨fun _ _ _ => rfl,fun _ _ => rfl,.refl _⟩
  have st' : stable c.g q := st.set .nextPC _ (by simp [scratch])
  have pc : c.g.s.regs.get? .PC = some (Offset c.g.d.b.entry 0) := by simp [Offset,c.loaded.pc]
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.b.sp q := by
    have sp : q.regs.get? .x2 = some c.g.d.b.sp := (read_put_other _ _ _ _ (by decide)).trans c.loaded.sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ sp]
  have base : c.g.d.b.sp + ((-144 : BitVec 12)).signExtend 64 = (frame c.g.d.b).base := by
    change c.g.d.b.sp + (-144#64) = c.g.d.b.sp-144#64
    bv_omega
  refine ⟨tick (c := c) (i := 0) (t := setReg q .x2 (frame c.g.d.b).base)
    ((phase_present c c.g.s 2).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 0 (by decide) rfl
    (by decide) pc st 2 (by decide +kernel) _ rfl ?_ ?_ ?_,MemoryView.init c.loaded.entry,
    (st'.set .x2 _ (by simp [saved])).set .PC _ (by simp [scratch]),fun _ _ => rfl,?_,read_put _ _ _,?_⟩
  · intro op hit;cases hit
  · exact add_immediate (-144) (.Regidx 2) (.Regidx 2) _ rd (by
      change (wX_bits (.Regidx 2) (c.g.d.b.sp + ((-144 : BitVec 12)).signExtend 64)).run q = _
      rw [base];rfl)
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · intro r r2 pc' next
    exact (read_put_other _ _ _ _ pc').trans ((read_put_other _ _ _ _ r2).trans (read_put_other _ _ _ _ next))

theorem prologue (c : Call) :
    ∃ s, At c c.g.d.m 28 s ∧ s.regs.get? .x10 = some c.g.d.b.state ∧
      s.regs.get? .x11 = some c.g.d.b.request ∧ Tracked c c.g.s (pushedEvents c.g.d.key) s := by
  obtain ⟨p0,h0⟩ := reserveFrame c
  obtain ⟨p1,h1⟩ := run2 h0
  obtain ⟨p2,h2⟩ := run4 h1
  obtain ⟨p3,h3⟩ := run6 h2
  obtain ⟨p4,h4⟩ := run8 h3
  obtain ⟨p5,h5⟩ := run10 h4
  obtain ⟨p6,h6⟩ := run12 h5
  obtain ⟨p7,h7⟩ := run14 h6
  obtain ⟨p8,h8⟩ := run16 h7
  obtain ⟨p9,h9⟩ := run18 h8
  obtain ⟨p10,h10⟩ := run20 h9
  obtain ⟨p11,h11⟩ := run22 h10
  obtain ⟨p12,h12⟩ := run24 h11
  obtain ⟨p13,h13⟩ := run26 h12
  have path := p0.cons (p1.cons (p2.cons (p3.cons (p4.cons (p5.cons (p6.cons (p7.cons (p8.cons (p9.cons (p10.cons (p11.cons (p12.cons p13))))))))))))
  exact ⟨_,⟨⟨h13.view,h13.stable,h13.frame,h13.sp⟩,h13.pcAt⟩,
    (h13.keep .x10 (by decide) (by decide) (by decide)).trans c.loaded.state,
    (h13.keep .x11 (by decide) (by decide) (by decide)).trans c.loaded.input,path⟩

end Quic.StreamLoss.RVBody
