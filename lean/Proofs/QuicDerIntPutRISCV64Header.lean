import Proofs.QuicDerIntPutRISCV64Memory

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def contentSize (p : Public) : Nat := 32 - p.skip + (if p.pad then 1 else 0)

def headerTrace (p : Public) : List Access :=
  let b := p.entry
  let wr := fun off i => writeAt b off (address p.dst i) 1
  [event b 22, wr 24 0] ++ Quic.DerIntPut.sites b [28,30,34] ++
    (if p.pad then [wr 38 2, event b 42, wr 44 1, event b 48, event b 50]
     else [wr 52 1, event b 56]) ++
    [event b 58, writeAt b 60 p.written 8]

def headerMem (p : Public) (s : Guest) : RAMMachine :=
  let tag := patchRAM s.machine (s.physicalAt p.dst) 2
  let pad := if p.pad then patchRAM tag (s.physicalAt (address p.dst 2)) 0 else tag
  let len := patchRAM pad (s.physicalAt (address p.dst 1)) (BitVec.ofNat 8 (contentSize p))
  patchWord len (s.physicalAt p.written) (BitVec.ofNat 64 (contentSize p + 2))

structure CopyState (l : Load .linuxRV) (s : Guest) (t : RAMMachine) (i : Nat) : Prop where
  pc : t.regs.get? .PC = some (address l.actualEntry (if i = 32 - (key l s).skip then 78 else 62))
  source : t.regs.get? .x10 = some (address (key l s).src ((key l s).skip + i))
  count : t.regs.get? .x13 = some (BitVec.ofNat 64 (32 - (key l s).skip - i))
  destination : t.regs.get? .x11 = some (address (key l s).dst ((key l s).prefixSize + i))
  frame : MachineFrame s t

theorem signOfKept (m : Address → BitVec 8) (src : Address) :
    let xs := slice m src 32
    padded xs = decide (128 ≤ (m (address src (skipped xs))).toNat) := by
  dsimp only
  unfold padded
  have hbound : skipped (slice m src 32) < 32 := (reference_split (length_slice m src 32)).1
  rw [slice_take_drop _ _ _ _ (by omega)]
  have hsize : 32 - skipped (slice m src 32) =
      (31 - skipped (slice m src 32)) + 1 := by omega
  rw [hsize, slice]
  rfl


theorem headerRoutine {l s} (h : Loaded l s) {t : RAMMachine} (st : HeaderState l s t) :
    ∃ u, Executes (headerTrace (key l s)) t u ∧ CopyState l s u 0 ∧
      u.mem = (headerMem (key l s) s).mem := by
  let p := key l s
  let b := l.actualEntry
  let lead := liveByte s s.machine (address p.src p.skip)
  let k := 32 - p.skip
  let n := BitVec.ofNat 64 k
  let d := p.dst
  let wr := p.written
  have span : p.skip < 32 := sourceBound l s
  have nonzero : 0 ≠ k := by dsimp [k]; omega
  have wd (j : Nat) (hj : j < 35) : Writable p (address d j) :=
    Or.inl (contains_address h.geometry.destinationValid hj)
  have leadNat : (lead.setWidth 64).toNat = lead.toNat := by
    have hb := lead.isLt
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : lead.toNat < 2^64)]
  have padSign : p.pad = decide (128 ≤ lead.toNat) := signOfKept _ _
  have branchSign : branchTest .BLTU (lead.setWidth 64) 128#64 = !p.pad := by
    simp only [branchTest, leadNat, BitVec.toNat_ofNat]
    rw [padSign]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  let t24 := advance t .x15 2#64 (address b 24)
  have e22 : Executes [event b 22] t t24 := by
    simpa [t24,b] using stepAdd h AddAt.tag rfl st.frame.1 st.pc 0#64 (runZero _ _)
  have f24 : MachineFrame s t24 := st.frame.advance _ _ _ (by simp [ScratchRegister])
  let t28 := byteStore s t24 (address d 0) 2#8 (address b 28)
  have dst24 : t24.regs.get? .x11 = some d := by simp [t24,advance,read_put_other,d,st.destination] <;> rfl
  have tag24 : t24.regs.get? .x15 = some 2#64 := by simp [t24,advance,read_put_other,read_put]
  have e24 : Executes [writeAt b 24 (address d 0) 1] t24 t28 := by
    exact stepStoreByte h StoreAt.tag (by decide) f24.1 (atAdvance _ _ _ _) d 2#64 dst24
      (runX15 tag24) (by simp [address_zero,show sign_extend (m := 64) 0#12 = 0#64 by decide] <;> rfl)
  have f28 := f24.storeByte h _ (wd 0 (by decide)) (2#8) (address b 28)
  have cnt28 : t28.regs.get? .x13 = some n := by
    simp [t28,t24,byteStore_regs,setPCs,advance,read_put_other,st.count]; rfl
  let t30 := advance t28 .x15 n (address b 30)
  have e28 : Executes [event b 28] t28 t30 :=
    stepMoveCount h f28.1 (atSetPCs _ _) n cnt28
  have f30 : MachineFrame s t30 := f28.advance _ _ _ (by simp [ScratchRegister])
  let t34 := advance t30 .x16 128#64 (address b 34)
  have e30 : Executes [event b 30] t30 t34 := by
    simpa [b,t34] using stepAdd h AddAt.high rfl f30.1 (atAdvance _ _ _ _) 0#64 (runZero _ _)
  have f34 : MachineFrame s t34 := f30.advance _ _ _ (by simp [ScratchRegister])
  have lead34 : t34.regs.get? .x14 = some (lead.setWidth 64) := by
    simp [t34,t30,t28,t24,byteStore_regs,setPCs,advance,read_put_other,st.byte]
    rfl
  have limit34 : t34.regs.get? .x16 = some 128#64 := by
    simp [t34,advance,read_put,read_put_other]
  have signStep := stepBranch h BranchAt.sign f34.1 (atAdvance _ _ _ _)
    (lead.setWidth 64) 128#64 (runX14 lead34) (runX16 limit34)
  have len34 : t34.regs.get? .x15 = some n := by simp [t34,t30,advance,read_put,read_put_other]
  have low (count : Nat) : (BitVec.ofNat 64 count).truncate 8 = BitVec.ofNat 8 count := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^64)]
  by_cases sign : p.pad = true
  · let t38 := setPCs t34 (address b 38)
    have e34 : Executes [event b 34] t34 t38 := by
      simpa [t38,b,branchSign,sign] using signStep
    have f38 : MachineFrame s t38 := f34.pcs _
    have dst38 : t38.regs.get? .x11 = some d := by
      simp [t38,t34,t30,t28,t24,byteStore_regs,setPCs,advance,read_put_other,d,st.destination] <;> rfl
    let t42 := byteStore s t38 (address d 2) (0#8) (address b 42)
    have e38 : Executes [writeAt b 38 (address d 2) 1] t38 t42 := by
      have hp : t38.regs.get? .PC = some (address b 38) := by
        simp [t38, byteStore_regs, setPCs, advance, read_put]
      exact stepStoreByte h StoreAt.pad (by decide) f38.1 hp d (0#64) dst38 (runZero _) rfl
    have f42 : MachineFrame s t42 := f38.storeByte h _ (wd 2 (by decide)) _ _
    have c42 : t42.regs.get? .x15 = some n := by
      simp [t42,t38,byteStore_regs,setPCs,read_put_other,len34]
    let t44 := advance t42 .x15 (n + 1#64) (address b 44)
    have e42 : Executes [event b 42] t42 t44 := by
      have run := stepAdd h AddAt.pad rfl f42.1 (show t42.regs.get? .PC = some (address b 42) by
        simp [t42, byteStore_regs, setPCs, advance, read_put]) (n) (runX15 c42 _)
      simpa [t44, b] using run
    have f44 : MachineFrame s t44 := f42.advance _ _ _ (by simp [ScratchRegister])
    have c44 : t44.regs.get? .x15 = some (n + 1#64) := by
      simp [t44,advance,read_put,read_put_other]
    have dst44 : t44.regs.get? .x11 = some d := by
      simp [t44,t42,t38,t34,t30,t28,t24,byteStore_regs,setPCs,advance,read_put_other,d,st.destination] <;> rfl
    let t48 := byteStore s t44 (address d 1) ((n + 1#64).truncate 8) (address b 48)
    have e44 : Executes [writeAt b 44 (address d 1) 1] t44 t48 := by
      have hp : t44.regs.get? .PC = some (address b 44) := by
        simp [t44, byteStore_regs, setPCs, advance, read_put]
      exact stepStoreByte h StoreAt.paddedLength (by decide) f44.1 hp d (n + 1#64) dst44 (runX15 c44) rfl
    have f48 : MachineFrame s t48 := f44.storeByte h _ (wd 1 (by decide)) _ _
    have d48 : t48.regs.get? .x11 = some d := by
      simp [t48,byteStore_regs,setPCs,read_put_other,dst44]
    let t50 := advance t48 .x11 (d + 3#64) (address b 50)
    have e48 : Executes [event b 48] t48 t50 := by
      have run := stepAdd h AddAt.offset3 rfl f48.1 (show t48.regs.get? .PC = some (address b 48) by
        simp [t48, byteStore_regs, setPCs, advance, read_put]) (d) (runX11 d48 _)
      simpa [t50, b] using run
    have f50 : MachineFrame s t50 := f48.advance _ _ _ (by simp [ScratchRegister])
    let t58 := setPCs t50 (address b 58)
    have e50 : Executes [event b 50] t50 t58 := stepJumpHeader h f50.1 (atAdvance _ _ _ _)
    have f58 : MachineFrame s t58 := f50.pcs _
    have c58 : t58.regs.get? .x15 = some (n + 1#64) := by
      simp [t58,t50,t48,t44,t42,t38,t34,t30,t28,t24,byteStore_regs,setPCs,advance,read_put_other,read_put]
    let t60 := advance t58 .x15 ((n + 1#64) + 2#64) (address b 60)
    have e58 : Executes [event b 58] t58 t60 := by
      have run := stepAdd h AddAt.total rfl f58.1 (show t58.regs.get? .PC = some (address b 58) by
        simp [t58, byteStore_regs, setPCs, advance, read_put]) (n + 1#64) (runX15 c58 _)
      simpa [t60, b] using run
    have f60 : MachineFrame s t60 := f58.advance _ _ _ (by simp [ScratchRegister])
    let u := wordStore s t60 wr ((n + 1#64) + 2#64) (address b 62)
    have wr60 : t60.regs.get? .x12 = some wr := by
      simp [t60,t58,t50,t48,t44,t42,t38,t34,t30,t28,t24,byteStore_regs,setPCs,advance,read_put_other,wr,st.written] <;> rfl
    have c60 : t60.regs.get? .x15 = some ((n + 1#64) + 2#64) := by
      simp [t60,advance,read_put,read_put_other]
    have e60 : Executes [writeAt b 60 wr 8] t60 u :=
      stepStoreWord h _ f60.1 (atAdvance _ _ _ _) wr60 c60
    have fu : MachineFrame s u := f60.storeWord h _ _
    refine ⟨u, ?_, ?_, ?_⟩
    · change Executes (headerTrace p) t u
      have chain := ((((((((((e22.append e24).append e28).append e30).append e34).append e38).append e42).append e44).append e48).append e50).append e58).append e60
      simpa [headerTrace,sign,Quic.DerIntPut.sites,b,wr] using chain
    · refine ⟨?_, ?_, ?_, ?_, fu⟩
      · have hk : 0 ≠ 32 - (key l s).skip := nonzero
        simpa [hk] using (show u.regs.get? .PC = some (address b 62) by
          simp [u,wordStore_regs,setPCs,read_put])
      · simp [u,t60,t58,t50,t48,t44,t42,t38,t34,t30,t28,t24,wordStore_regs,byteStore_regs,setPCs,advance,read_put_other,st.source]
      · simp [u,t60,t58,t50,t48,t44,t42,t38,t34,t30,t28,t24,wordStore_regs,byteStore_regs,setPCs,advance,read_put_other,st.count]
      · change u.regs.get? .x11 = some (address d (p.prefixSize + 0))
        simp [u,t60,t58,t50,t48,t44,t42,t38,t34,t30,t28,t24,wordStore_regs,byteStore_regs,setPCs,advance,
          read_put,read_put_other,Public.prefixSize,sign,address]
    · change u.mem = (headerMem p s).mem
      rw [show u.mem = (patchWord t60 (s.physicalAt wr) ((n + 1#64) + 2#64)).mem from rfl]
      have cs : contentSize p = k + 1 := by simp [contentSize,k,sign]
      have total : (n + 1#64) + 2#64 = BitVec.ofNat 64 (contentSize p + 2) := by
        simp [n,cs,BitVec.ofNat_add]
      rw [total]
      unfold headerMem
      simp only [sign, if_true, if_false]
      apply patchWord_mem_congr
      simp [t60,t58,t50,t48,t44,t42,t38,t34,t30,t28,t24,byteStore_mem,advance,setPCs,put,patchRAM,st.mem,address_zero,
        d,cs,n,low,← BitVec.ofNat_add]
  · let t52 := setPCs t34 (address b 52)
    have e34 : Executes [event b 34] t34 t52 := by
      simpa [t52,b,branchSign,sign] using signStep
    have f52 : MachineFrame s t52 := f34.pcs _
    have c52 : t52.regs.get? .x15 = some n := by
      simp [t52,setPCs,read_put_other,len34]
    have dst52 : t52.regs.get? .x11 = some d := by
      simp [t52,t34,t30,t28,t24,byteStore_regs,setPCs,advance,read_put_other,d,st.destination] <;> rfl
    let t56 := byteStore s t52 (address d 1) (n.truncate 8) (address b 56)
    have e52 : Executes [writeAt b 52 (address d 1) 1] t52 t56 := by
      have hp : t52.regs.get? .PC = some (address b 52) := by
        simp [t52, byteStore_regs, setPCs, advance, read_put]
      exact stepStoreByte h StoreAt.length (by decide) f52.1 hp d (n) dst52 (runX15 c52) rfl
    have f56 : MachineFrame s t56 := f52.storeByte h _ (wd 1 (by decide)) _ _
    have d56 : t56.regs.get? .x11 = some d := by
      simp [t56,byteStore_regs,setPCs,read_put_other,dst52]
    let t58 := advance t56 .x11 (d + 2#64) (address b 58)
    have e56 : Executes [event b 56] t56 t58 := by
      have run := stepAdd h AddAt.offset2 rfl f56.1 (show t56.regs.get? .PC = some (address b 56) by
        simp [t56, byteStore_regs, setPCs, advance, read_put]) (d) (runX11 d56 _)
      simpa [t58, b] using run
    have f58 : MachineFrame s t58 := f56.advance _ _ _ (by simp [ScratchRegister])
    have c58 : t58.regs.get? .x15 = some (n) := by
      simp [t58,t56,t52,t34,t30,t28,t24,byteStore_regs,setPCs,advance,read_put_other,read_put]
    let t60 := advance t58 .x15 ((n) + 2#64) (address b 60)
    have e58 : Executes [event b 58] t58 t60 := by
      have run := stepAdd h AddAt.total rfl f58.1 (show t58.regs.get? .PC = some (address b 58) by
        simp [t58, byteStore_regs, setPCs, advance, read_put]) (n) (runX15 c58 _)
      simpa [t60, b] using run
    have f60 : MachineFrame s t60 := f58.advance _ _ _ (by simp [ScratchRegister])
    let u := wordStore s t60 wr ((n) + 2#64) (address b 62)
    have wr60 : t60.regs.get? .x12 = some wr := by
      simp [t60,t58,t56,t52,t34,t30,t28,t24,byteStore_regs,setPCs,advance,read_put_other,wr,st.written] <;> rfl
    have c60 : t60.regs.get? .x15 = some ((n) + 2#64) := by
      simp [t60,advance,read_put,read_put_other]
    have e60 : Executes [writeAt b 60 wr 8] t60 u :=
      stepStoreWord h _ f60.1 (atAdvance _ _ _ _) wr60 c60
    have fu : MachineFrame s u := f60.storeWord h _ _
    refine ⟨u, ?_, ?_, ?_⟩
    · change Executes (headerTrace p) t u
      have chain := (((((((e22.append e24).append e28).append e30).append e34).append e52).append e56).append e58).append e60
      simpa [headerTrace,sign,Quic.DerIntPut.sites,b,wr] using chain
    · refine ⟨?_, ?_, ?_, ?_, fu⟩
      · have hk : 0 ≠ 32 - (key l s).skip := nonzero
        simpa [hk] using (show u.regs.get? .PC = some (address b 62) by
          simp [u,wordStore_regs,setPCs,read_put])
      · simp [u,t60,t58,t56,t52,t34,t30,t28,t24,wordStore_regs,byteStore_regs,setPCs,advance,read_put_other,st.source]
      · simp [u,t60,t58,t56,t52,t34,t30,t28,t24,wordStore_regs,byteStore_regs,setPCs,advance,read_put_other,st.count]
      · change u.regs.get? .x11 = some (address d (p.prefixSize + 0))
        simp [u,t60,t58,t56,t52,t34,t30,t28,t24,wordStore_regs,byteStore_regs,setPCs,advance,
          read_put,read_put_other,Public.prefixSize,sign,address]
    · change u.mem = (headerMem p s).mem
      rw [show u.mem = (patchWord t60 (s.physicalAt wr) ((n) + 2#64)).mem from rfl]
      have cs : contentSize p = k := by simp [contentSize,k,sign]
      have total : (n) + 2#64 = BitVec.ofNat 64 (contentSize p + 2) := by
        simp [n,cs,BitVec.ofNat_add]
      rw [total]
      unfold headerMem
      simp only [sign, if_true, if_false]
      apply patchWord_mem_congr
      simp [t60,t58,t56,t52,t34,t30,t28,t24,byteStore_mem,advance,setPCs,put,patchRAM,st.mem,address_zero,
        d,cs,n,low,← BitVec.ofNat_add]

end Quic.DerIntPut.RISCV64
