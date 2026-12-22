import Proofs.QuicActionRISCV64Start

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

theorem actionGrant {k : Registered.Public} (fit : k.fits) (i : Nat) (bound : i < k.requested / 8) :
    (address k.actions (k.actionOffset + 8 * i), 8) ∈ expectedWrites k := by
  rw [expectedWrites, if_pos fit]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr bound,rfl⟩)

theorem offAligned (h : Entry l x) : (key l x).actionOffset % 8 = 0 := by
  have a := h.geometry.admitted.2.1
  simp [Registered.Public.actionOffset, listHeader, Nat.add_mod, a]

theorem writeView (h : Entry l x) (pc a v : Address)
    (grant : (a,8) ∈ expectedWrites (key l x)) (hv : (Region.mk a 8).Valid)
    (m : RAMMachine) :
    (view x (stored m pc (x.physical a) v)).byteAt = writeWord (view x m).byteAt a v :=
  effects h a v grant hv m

structure Prepared (l : Load .linuxRV) (x : Guest) (s : RAMMachine) : Prop where
  frame : Fr x s
  context : CallFrame x.machine s
  pc : s.regs.get? .PC = some (address l.actualEntry (if payloadWords (key l x) = 0 then 50 else 40))
  ptr : s.regs.get? .x15 = some (payload (key l x))
  rem : s.regs.get? .x13 = some (BitVec.ofNat 64 (8 * payloadWords (key l x)))
  sum : s.regs.get? .x5 = some (total (key l x))
  off : s.regs.get? .x7 = some (offset (key l x))
  listReg : s.regs.get? .x10 = some (key l x).actions
  outReg : s.regs.get? .x12 = some (key l x).output
  mem : (view x s).byteAt = withHeader (view x x.machine).byteAt (key l x) (kind x)

theorem prepare (h : Entry l x) (fit : (key l x).fits) :
    let k := key l x
    ∃ s, Walk (continuation l) (beginTrace k ++ headTrace k) x.machine s ∧ Prepared l x s := by
  let k := key l x
  let base := l.actualEntry
  let ptr := address k.actions k.actionOffset
  let second := address k.actions (k.actionOffset + 8)
  have min : 16 ≤ k.requested := h.geometry.admitted.2.2.1
  have lim : k.actionOffset + k.requested ≤ k.extent := fit
  have valid : k.actions.toNat + k.extent ≤ 2^64 := h.geometry.listValid
  have off : 24 ≤ k.actionOffset := offsetGe k
  have len : 8 * payloadWords k = k.requested - 16 := payloadLength h.geometry
  have offAlign : k.actionOffset % 8 = 0 := offAligned h
  have low : (ptr,8) ∈ expectedWrites k := actionGrant (k := k) fit 0 (by omega)
  have high : (second,8) ∈ expectedWrites k := actionGrant (k := k) fit 1 (by omega)
  have vlo : (Region.mk ptr 8).Valid :=
    (subRegion (start := k.actionOffset) (size := 8) h.geometry.listValid
      (by change k.actionOffset + 8 ≤ k.extent; omega) (by decide)).1
  have vhi : (Region.mk second 8).Valid :=
    (subRegion (start := k.actionOffset+8) (size := 8) h.geometry.listValid
      (by change k.actionOffset + 8 + 8 ≤ k.extent; omega) (by decide)).1
  obtain ⟨s, run, beg⟩ := start h
  have pc := beg.pc
  rw [if_pos fit] at pc
  let a := advance s (address base 24) .x14 (kind x)
  let b := advance a (address base 28) .x15 ptr
  let c := stored b (address base 30) (x.physical ptr) (amount k)
  let d := stored c (address base 32) (x.physical second) (kind x)
  let e := advance d (address base 34) .x5 (total k)
  let f := advance e (address base 36) .x15 (payload k)
  let g := advance f (address base 38) .x13 (BitVec.ofNat 64 (8 * payloadWords k))
  let z := moved g (address base (if payloadWords k = 0 then 50 else 40))
  have fa : Fr x a := Fr.advance beg.frame _ _ _ (by simp [ScratchRegister])
  have fb : Fr x b := Fr.advance fa _ _ _ (by simp [ScratchRegister])
  have fc : Fr x c := Fr.stored fb h _ _ _ low
  have fd : Fr x d := Fr.stored fc h _ _ _ high
  have fe : Fr x e := Fr.advance fd _ _ _ (by simp [ScratchRegister])
  have ff : Fr x f := Fr.advance fe _ _ _ (by simp [ScratchRegister])
  have fg : Fr x g := Fr.advance ff _ _ _ (by simp [ScratchRegister])
  have s22 := step22 h beg.frame pc beg.request beg.same
    (by simp [expectedReads,fit,address0]) (by rw [address0]; exact h.geometry.inputAligned)
  rw [address0] at s22
  have a10 : a.regs.get? .x10 = some k.actions := by
    simp [a,advance,put,Std.ExtDHashMap.get?_insert,beg.listReg,k]
  have a7 : a.regs.get? .x7 = some (offset k) := by
    simp [a,advance,put,Std.ExtDHashMap.get?_insert,beg.off,k]
  have s24 := step24 h fa (read_put _ _ _) a10 a7
  have b15 : b.regs.get? .x15 = some ptr := by simp [b,advance,put,Std.ExtDHashMap.get?_insert]
  have b13 : b.regs.get? .x13 = some (amount k) := by
    simp [b,a,advance,put,Std.ExtDHashMap.get?_insert,beg.size,k]
  have pa : ptr.toNat % 8 = 0 := aligned h.geometry.listAligned _ offAlign
  have s28 := step28 h fb (read_put _ _ _) b15 b13
    (by rw [address0]; exact low) (by rw [address0]; exact pa)
  rw [address0] at s28
  have c15 : c.regs.get? .x15 = some ptr := by
    simp [c,stored,put,regsPatch,Std.ExtDHashMap.get?_insert,b15]
  have c14 : c.regs.get? .x14 = some (kind x) := by
    simp [c,b,a,stored,advance,put,regsPatch,Std.ExtDHashMap.get?_insert]
  have sec : address ptr 8 = second := address_assoc _ _ _
  have s30 := step30 h fc (read_put _ _ _) c15 c14 (by rw [sec]; exact high) (aligned pa 8 (by decide))
  rw [sec] at s30
  have d5 : d.regs.get? .x5 = some (count k) := by
    simp [d,c,b,a,stored,advance,put,regsPatch,Std.ExtDHashMap.get?_insert,beg.cnt,k]
  have d13 : d.regs.get? .x13 = some (amount k) := by
    simp [d,c,stored,put,regsPatch,Std.ExtDHashMap.get?_insert,b13]
  have s32 := step32 h fd (read_put _ _ _) d5 d13
  have add : count k + amount k = total k := by simp [count,amount,total,BitVec.ofNat_add]
  rw [add] at s32
  have e15 : e.regs.get? .x15 = some ptr := by
    simp [e,d,advance,stored,put,regsPatch,Std.ExtDHashMap.get?_insert,c15]
  have s34 := step34 h fe (read_put _ _ _) e15
  have grown : ptr + 16 = payload k := address_assoc _ _ 16
  rw [grown] at s34
  have f13 : f.regs.get? .x13 = some (amount k) := by
    simp [f,e,advance,put,Std.ExtDHashMap.get?_insert,d13]
  have s36 := step36 h ff (read_put _ _ _) f13
  have sub : amount k - 16 = BitVec.ofNat 64 (8 * payloadWords k) := by
    unfold amount
    rw [len]; bv_omega
  rw [sub] at s36
  have g13 : g.regs.get? .x13 = some (BitVec.ofNat 64 (8 * payloadWords k)) := by
    simp [g,advance,put,Std.ExtDHashMap.get?_insert]
  have s38 := step38 h fg (read_put _ _ _) g13
  have eq : BitVec.ofNat 64 (8 * payloadWords k) = 0#64 ↔ payloadWords k = 0 := by
    rw [BitVec.toNat_eq, BitVec.toNat_ofNat]
    change (8 * payloadWords k) % 2^64 = 0 ↔ _
    omega
  simp only [branchCond, beq_iff_eq, show (0 : Address) = 0#64 by rfl, eq] at s38
  have path := ((((((s22.append s24).append s28).append s30).append s32).append s34).append s36).append s38
  have m1 : (view x c).byteAt = writeWord (view x b).byteAt ptr (amount k) :=
    writeView h _ _ _ low vlo b
  have m2 : (view x d).byteAt = writeWord (view x c).byteAt second (kind x) :=
    writeView h _ _ _ high vhi c
  have mem : (view x z).byteAt = withHeader (view x x.machine).byteAt k (kind x) := by
    change (view x d).byteAt = _
    rw [m2,m1]
    have same : view x b = view x x.machine := by
      change view x s = _
      unfold view; rw [beg.same]
    rw [same]; rfl
  refine ⟨z,run.append path,Fr.moved fg _,CallFrame.trans beg.context ⟨rfl,by
      apply Defined.moved
      apply Defined.advance
      apply Defined.advance
      apply Defined.advance
      apply Defined.stored
      apply Defined.stored
      apply Defined.advance
      apply Defined.advance
      exact Defined.refl _⟩,read_put _ _ _,
    ?_,?_,?_,?_,?_,?_,mem⟩
  all_goals simp [z,g,f,e,d,c,b,a,moved,advance,stored,put,regsPatch,Std.ExtDHashMap.get?_insert,
    beg.off,beg.listReg,beg.output,k]

end Quic.Action.RISCV64
