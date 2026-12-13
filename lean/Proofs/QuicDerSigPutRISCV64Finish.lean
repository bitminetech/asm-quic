import Proofs.QuicDerSigPutRISCV64Middle

set_option maxRecDepth 3500
set_option maxHeartbeats 1000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntPut (Access address address_add address_zero callReturn contains_address event readAt region writeAt)
open Quic.DerIntPut.RISCV64 (Guest r reg view liveByte advance byteStore wordStore setPCs inStage)
open Quic.Put24.Contract (Load)

def finishTrace (b f dst written : Address) : List Access :=
  [readAt b 38 (address f 24) 8, readAt b 40 (address f 32) 8, event b 42,
    readAt b 44 (address f 8) 8, event b 46, writeAt b 50 dst 1,
    writeAt b 54 (address dst 1) 1, event b 58, readAt b 60 (address f 16) 8,
    writeAt b 62 written 8, event b 64, readAt b 66 (address f 40) 8, event b 68, event b 70]

def signatureMemory (g : Guest) (p : Public) (t : RAMMachine) : RAMMachine :=
  patchWord (patchRAM (patchRAM t (g.physicalAt p.dst) 0x30)
    (g.physicalAt (address p.dst 1)) (BitVec.ofNat 8 (p.r.bytes + p.s.bytes)))
    (g.physicalAt p.written) (BitVec.ofNat 64 (p.r.bytes + p.s.bytes + 2))

theorem finish {l c : Load .linuxRV} {g : Guest} {v : RAMMachine} {z : Guest}
    (entry : Loaded l g) (second : Called l c g v z true)
    (saved : SavedWords (key l g) g z.machine)
    (firstCount : mappedBytes (view g z.machine) (address ((key l g).stackBase .linuxRV) 24) 8 =
      BitVec.ofNat 64 (key l g).r.bytes) :
    let p := key l g
    ∃ t : RAMMachine, Executes (finishTrace l.actualEntry (p.stackBase .linuxRV) p.dst p.written)
        z.machine t ∧
      t.regs.get? .PC = some p.returnPC ∧ t.regs.get? .nextPC = some p.returnPC ∧
      reg t .x10 = 0 ∧ Frame g {g with machine := t} ∧
      t.mem = (signatureMemory g p z.machine).mem := by
  dsimp only
  let p := key l g
  let b := l.actualEntry
  let f := p.stackBase .linuxRV
  let nr := BitVec.ofNat 64 p.r.bytes
  let ns := BitVec.ofNat 64 p.s.bytes
  let n := BitVec.ofNat 64 (p.r.bytes + p.s.bytes)
  let total := BitVec.ofNat 64 (p.r.bytes + p.s.bytes + 2)
  let s0 := z.machine
  have p0 : s0.regs.get? .PC = some (address b 38) := second.pcret
  have f0 : Active g s0 := second.active
  have x0_2 : s0.regs.get? .x2 = some f := second.sp
  have byteKeeps (m : RAMMachine) (i : Nat) (hi : i < 72) (val : BitVec 8)
      (j : Nat) (hj : j < 6) :
      mappedBytes (view g (patchRAM m (g.physicalAt (address p.dst i)) val)) (address f (8 * j)) 8 =
        mappedBytes (view g m) (address f (8 * j)) 8 := by
    apply ByteFrame.word (f := fun a => a = address p.dst i)
    · intro a ne
      rw [readByteWrite entry m _ a val (.inl (contains_address entry.geometry.valuesValid.2.1 hi)), if_neg ne]
    · intro k hk eq
      exact entry.geometry.outputDisjoint.2.1 _ (eq ▸ contains_address entry.geometry.valuesValid.2.1 hi)
        (stackWordByte entry j hj k hk)
  have lengthKeeps (m : RAMMachine) (j : Nat) (hj : j < 6) :
      mappedBytes (view g (patchWord m (g.physicalAt p.written) total)) (address f (8 * j)) 8 =
        mappedBytes (view g m) (address f (8 * j)) 8 := by
    apply ByteFrame.word (patchWordFrame entry m p.written total (entry.physicalWord _ (.inl rfl))
      (fun i hi => .inr (.inl (contains_address entry.geometry.valuesValid.2.2 hi))) entry.geometry.valuesValid.2.2)
    intro k hk own
    exact entry.geometry.outputDisjoint.2.2 _ own (stackWordByte entry j hj k hk)
  have keepByte {t : RAMMachine} {q : Register} (a : Address) (v : BitVec 8) (next : Address)
      (h1 : q ≠ .PC) (h2 : q ≠ .nextPC) :
      (byteStore g t a v next).regs.get? q = t.regs.get? q := by
    unfold byteStore
    rw [read_put_other _ _ _ _ h1]
    exact read_put_other _ _ _ _ h2
  let s1 := advance s0 .x10 (nr) (address b 40)
  have f1 : Active g s1 := f0.advance .x10 (nr) (address b 40) (by simp [ScratchRegister])
  have e1 : Executes [readAt b 38 (address f 24) 8] s0 s1 := by
    have ptr : (rX_bits (r 2)).run s0 =
        .ok (f) s0 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ x0_2]
    have ptrStage (next : Address) : (rX_bits (r 2)).run (put s0 .nextPC next) =
        .ok (f) (put s0 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x0_2)]
    have run := stepLoadWord entry f0.frame (by decide : 38 ∈ offsetsRISCV64) rfl p0
      f (address f 24) rfl ptr ptrStage (q := .x10) rfl (by decide) (by intros; rfl)
      (fun u fr => entry.stackRead u fr 3 (by decide))
      (stackWordAligned entry 3 (by decide)) f0.x1 f0.x2
    have value : mappedBytes (view g s0) (address f 24) 8 = nr := firstCount
    change Executes [readAt b 38 (address f 24) 8] s0
      (advance s0 .x10 (mappedBytes (view g s0) (address f 24) 8) (address b 40)) at run
    rwa [value] at run
  have p1 : s1.regs.get? .PC = some (address b 40) := read_put _ _ _
  have x1_2 : s1.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x0_2
  have x1_10 : s1.regs.get? .x10 = some (nr) := afterAdvance _ _ (by decide)
  let s2 := advance s1 .x13 (ns) (address b 42)
  have f2 : Active g s2 := f1.advance .x13 (ns) (address b 42) (by simp [ScratchRegister])
  have e2 : Executes [readAt b 40 (address f 32) 8] s1 s2 := by
    have ptr : (rX_bits (r 2)).run s1 =
        .ok (f) s1 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ x1_2]
    have ptrStage (next : Address) : (rX_bits (r 2)).run (put s1 .nextPC next) =
        .ok (f) (put s1 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x1_2)]
    have run := stepLoadWord entry f1.frame (by decide : 40 ∈ offsetsRISCV64) rfl p1
      f (address f 32) rfl ptr ptrStage (q := .x13) rfl (by decide) (by intros; rfl)
      (fun u fr => entry.stackRead u fr 4 (by decide))
      (stackWordAligned entry 4 (by decide)) f1.x1 f1.x2
    have value : mappedBytes (view g s1) (address f 32) 8 = ns := second.count
    change Executes [readAt b 40 (address f 32) 8] s1
      (advance s1 .x13 (mappedBytes (view g s1) (address f 32) 8) (address b 42)) at run
    rwa [value] at run
  have p2 : s2.regs.get? .PC = some (address b 42) := read_put _ _ _
  have x2_2 : s2.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x1_2
  have x2_10 : s2.regs.get? .x10 = some (nr) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x1_10
  have x2_13 : s2.regs.get? .x13 = some (ns) := afterAdvance _ _ (by decide)
  let s3 := advance s2 .x10 (n) (address b 44)
  have f3 : Active g s3 := f2.advance .x10 (n) (address b 44) (by simp [ScratchRegister])
  have e3 : Executes [event b 42] s2 s3 := by
    have lhs (next : Address) : (rX_bits (r 10)).run (put s2 .nextPC next) =
        .ok (nr) (put s2 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x10 _ (inStage _ _ _ _ (by decide) x2_10)]
    have rhs (next : Address) : (rX_bits (r 13)).run (put s2 .nextPC next) =
        .ok (ns) (put s2 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x13 _ (inStage _ _ _ _ (by decide) x2_13)]
    have run := stepAddRegister entry f2.frame (by decide : 42 ∈ offsetsRISCV64) rfl p2
      nr ns (q := .x10) rfl (by decide) lhs rhs (by intros; rfl)
    have sum : nr + ns = n := by simp [nr, ns, n, BitVec.ofNat_add]
    change Executes [event b 42] s2 (advance s2 .x10 (nr + ns) (address b 44)) at run
    rwa [sum] at run
  have p3 : s3.regs.get? .PC = some (address b 44) := read_put _ _ _
  have x3_2 : s3.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x2_2
  have x3_10 : s3.regs.get? .x10 = some (n) := afterAdvance _ _ (by decide)
  let s4 := advance s3 .x11 (p.dst) (address b 46)
  have f4 : Active g s4 := f3.advance .x11 (p.dst) (address b 46) (by simp [ScratchRegister])
  have e4 : Executes [readAt b 44 (address f 8) 8] s3 s4 := by
    have ptr : (rX_bits (r 2)).run s3 =
        .ok (f) s3 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ x3_2]
    have ptrStage (next : Address) : (rX_bits (r 2)).run (put s3 .nextPC next) =
        .ok (f) (put s3 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x3_2)]
    have run := stepLoadWord entry f3.frame (by decide : 44 ∈ offsetsRISCV64) rfl p3
      f (address f 8) rfl ptr ptrStage (q := .x11) rfl (by decide) (by intros; rfl)
      (fun u fr => entry.stackRead u fr 1 (by decide))
      (stackWordAligned entry 1 (by decide)) f3.x1 f3.x2
    have value : mappedBytes (view g s3) (address f 8) 8 = p.dst := saved.dst
    change Executes [readAt b 44 (address f 8) 8] s3
      (advance s3 .x11 (mappedBytes (view g s3) (address f 8) 8) (address b 46)) at run
    rwa [value] at run
  have p4 : s4.regs.get? .PC = some (address b 46) := read_put _ _ _
  have x4_2 : s4.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x3_2
  have x4_10 : s4.regs.get? .x10 = some (n) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x3_10
  have x4_11 : s4.regs.get? .x11 = some (p.dst) := afterAdvance _ _ (by decide)
  let s5 := advance s4 .x13 (48#64) (address b 50)
  have f5 : Active g s5 := f4.advance .x13 (48#64) (address b 50) (by simp [ScratchRegister])
  have e5 : Executes [event b 46] s4 s5 := by
    have rd (next : Address) : (rX_bits (r 0)).run (put s4 .nextPC next) =
        .ok (0#64) (put s4 .nextPC next) := by
      rfl
    have run := stepAdd entry f4.frame (by decide : 46 ∈ offsetsRISCV64) rfl p4
      (0#64) (q := .x13) rfl (by decide) rd (by intros; rfl)
    have result : (0#64) + sign_extend (m := 64) (48#12) = 48#64 := by rfl
    change Executes [event b 46] s4
      (advance s4 .x13 ((0#64) + sign_extend (m := 64) (48#12)) (address b 50)) at run
    rwa [result] at run
  have p5 : s5.regs.get? .PC = some (address b 50) := read_put _ _ _
  have x5_2 : s5.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x4_2
  have x5_10 : s5.regs.get? .x10 = some (n) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x4_10
  have x5_13 : s5.regs.get? .x13 = some (48#64) := afterAdvance _ _ (by decide)
  have x5_11 : s5.regs.get? .x11 = some (p.dst) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x4_11
  let s6 := byteStore g s5 p.dst (48#8) (address b 54)
  have f6 : Active g s6 := by
    simpa only [address_zero] using Active.outputByte entry f5 0 (by decide) (48#8) (address b 54)
  have e6 : Executes [writeAt b 50 p.dst 1] s5 s6 := by
    have ptr : (rX_bits (r 11)).run s5 =
        .ok (p.dst) s5 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x11 _ x5_11]
    have ptrStage (next : Address) : (rX_bits (r 11)).run (put s5 .nextPC next) =
        .ok (p.dst) (put s5 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x11 _ (inStage _ _ _ _ (by decide) x5_11)]
    have value (next : Address) : (rX_bits (r 13)).run (put s5 .nextPC next) =
        .ok (48#64) (put s5 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x13 _ (inStage _ _ _ _ (by decide) x5_13)]
    exact stepStoreByte entry f5.frame (by decide : 50 ∈ offsetsRISCV64) rfl p5
      p.dst (48#64) p.dst (by change _ + 0#64 = _; exact BitVec.add_zero _)
      ptr ptrStage value (fun u fr => by simpa only [address_zero] using entry.destinationWrite u fr 0 (by decide))
      f5.x1 f5.x2
  have p6 : s6.regs.get? .PC = some (address b 54) := read_put _ _ _
  have x6_2 : s6.regs.get? .x2 = some (f) := (keepByte _ _ _ (by decide) (by decide)).trans x5_2
  have x6_10 : s6.regs.get? .x10 = some (n) := (keepByte _ _ _ (by decide) (by decide)).trans x5_10
  have x6_11 : s6.regs.get? .x11 = some (p.dst) := (keepByte _ _ _ (by decide) (by decide)).trans x5_11
  let s7 := byteStore g s6 (address p.dst 1) (BitVec.ofNat 8 (p.r.bytes + p.s.bytes)) (address b 58)
  have f7 : Active g s7 := Active.outputByte entry f6 1 (by decide) (BitVec.ofNat 8 (p.r.bytes + p.s.bytes)) (address b 58)
  have e7 : Executes [writeAt b 54 (address p.dst 1) 1] s6 s7 := by
    have ptr : (rX_bits (r 11)).run s6 =
        .ok (p.dst) s6 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x11 _ x6_11]
    have ptrStage (next : Address) : (rX_bits (r 11)).run (put s6 .nextPC next) =
        .ok (p.dst) (put s6 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x11 _ (inStage _ _ _ _ (by decide) x6_11)]
    have value (next : Address) : (rX_bits (r 10)).run (put s6 .nextPC next) =
        .ok (n) (put s6 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x10 _ (inStage _ _ _ _ (by decide) x6_10)]
    have run := stepStoreByte entry f6.frame (by decide : 54 ∈ offsetsRISCV64) rfl p6
      p.dst (n) (address p.dst 1) rfl ptr ptrStage value (fun u fr => entry.destinationWrite u fr 1 (by decide)) f6.x1 f6.x2
    have low : n.truncate 8 = BitVec.ofNat 8 (p.r.bytes + p.s.bytes) := by
      apply BitVec.eq_of_toNat_eq
      simp [n, BitVec.truncate]
    change Executes [writeAt b 54 (address p.dst 1) 1] s6
      (byteStore g s6 (address p.dst 1) (n.truncate 8) (address b 58)) at run
    rwa [low] at run
  have p7 : s7.regs.get? .PC = some (address b 58) := read_put _ _ _
  have x7_2 : s7.regs.get? .x2 = some (f) := (keepByte _ _ _ (by decide) (by decide)).trans x6_2
  have x7_10 : s7.regs.get? .x10 = some (n) := (keepByte _ _ _ (by decide) (by decide)).trans x6_10
  let s8 := advance s7 .x10 (total) (address b 60)
  have f8 : Active g s8 := f7.advance .x10 (total) (address b 60) (by simp [ScratchRegister])
  have e8 : Executes [event b 58] s7 s8 := by
    have rd (next : Address) : (rX_bits (r 10)).run (put s7 .nextPC next) =
        .ok (n) (put s7 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x10 _ (inStage _ _ _ _ (by decide) x7_10)]
    have run := stepAdd entry f7.frame (by decide : 58 ∈ offsetsRISCV64) rfl p7
      (n) (q := .x10) rfl (by decide) rd (by intros; rfl)
    have result : (n) + sign_extend (m := 64) (2#12) = total := by
      change n + BitVec.ofNat 64 2 = total
      exact (BitVec.ofNat_add _ _).symm
    change Executes [event b 58] s7
      (advance s7 .x10 ((n) + sign_extend (m := 64) (2#12)) (address b 60)) at run
    rwa [result] at run
  have p8 : s8.regs.get? .PC = some (address b 60) := read_put _ _ _
  have x8_2 : s8.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x7_2
  have x8_10 : s8.regs.get? .x10 = some (total) := afterAdvance _ _ (by decide)
  let s9 := advance s8 .x12 (p.written) (address b 62)
  have f9 : Active g s9 := f8.advance .x12 (p.written) (address b 62) (by simp [ScratchRegister])
  have e9 : Executes [readAt b 60 (address f 16) 8] s8 s9 := by
    have ptr : (rX_bits (r 2)).run s8 =
        .ok (f) s8 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ x8_2]
    have ptrStage (next : Address) : (rX_bits (r 2)).run (put s8 .nextPC next) =
        .ok (f) (put s8 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x8_2)]
    have stackWritten : mappedBytes (view g s8) (address f 16) 8 = p.written := by
      exact (byteKeeps s6 1 (by decide) (BitVec.ofNat 8 (p.r.bytes + p.s.bytes)) 2 (by decide)).trans
        ((show mappedBytes (view g s6) (address f 16) 8 = mappedBytes (view g s5) (address f 16) 8 by
          simpa only [address_zero] using byteKeeps s5 0 (by decide) 48#8 2 (by decide)).trans saved.written)
    have run := stepLoadWord entry f8.frame (by decide : 60 ∈ offsetsRISCV64) rfl p8
      f (address f 16) rfl ptr ptrStage (q := .x12) rfl (by decide) (by intros; rfl)
      (fun u fr => entry.stackRead u fr 2 (by decide))
      (stackWordAligned entry 2 (by decide)) f8.x1 f8.x2
    have value : mappedBytes (view g s8) (address f 16) 8 = p.written := stackWritten
    change Executes [readAt b 60 (address f 16) 8] s8
      (advance s8 .x12 (mappedBytes (view g s8) (address f 16) 8) (address b 62)) at run
    rwa [value] at run
  have p9 : s9.regs.get? .PC = some (address b 62) := read_put _ _ _
  have x9_2 : s9.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x8_2
  have x9_10 : s9.regs.get? .x10 = some (total) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x8_10
  have x9_12 : s9.regs.get? .x12 = some (p.written) := afterAdvance _ _ (by decide)
  let s10 := wordStore g s9 p.written total (address b 64)
  have f10 : Active g s10 := Active.lengthWrite entry f9 total (address b 64)
  have e10 : Executes [writeAt b 62 p.written 8] s9 s10 := by
    have ptr : (rX_bits (r 12)).run s9 =
        .ok (p.written) s9 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x12 _ x9_12]
    have ptrStage (next : Address) : (rX_bits (r 12)).run (put s9 .nextPC next) =
        .ok (p.written) (put s9 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x12 _ (inStage _ _ _ _ (by decide) x9_12)]
    have value (next : Address) : (rX_bits (r 10)).run (put s9 .nextPC next) =
        .ok (total) (put s9 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x10 _ (inStage _ _ _ _ (by decide) x9_10)]
    exact stepStoreWord entry f9.frame (by decide : 62 ∈ offsetsRISCV64) rfl p9
      p.written (total) p.written (by change _ + 0#64 = _; exact BitVec.add_zero _) ptr ptrStage value entry.lengthWrite entry.geometry.valuesAligned.2.2 f9.x1 f9.x2
  have p10 : s10.regs.get? .PC = some (address b 64) := read_put _ _ _
  have x10_2 : s10.regs.get? .x2 = some (f) := (afterWordStore _ _ _ (by decide) (by decide)).trans x9_2
  let s11 := advance s10 .x10 (0#64) (address b 66)
  have f11 : Active g s11 := f10.advance .x10 (0#64) (address b 66) (by simp [ScratchRegister])
  have e11 : Executes [event b 64] s10 s11 := by
    have rd (next : Address) : (rX_bits (r 0)).run (put s10 .nextPC next) =
        .ok (0#64) (put s10 .nextPC next) := by
      rfl
    have run := stepAdd entry f10.frame (by decide : 64 ∈ offsetsRISCV64) rfl p10
      (0#64) (q := .x10) rfl (by decide) rd (by intros; rfl)
    have result : (0#64) + sign_extend (m := 64) (0#12) = 0#64 := by rfl
    change Executes [event b 64] s10
      (advance s10 .x10 ((0#64) + sign_extend (m := 64) (0#12)) (address b 66)) at run
    rwa [result] at run
  have p11 : s11.regs.get? .PC = some (address b 66) := read_put _ _ _
  have x11_2 : s11.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x10_2
  have x11_10 : s11.regs.get? .x10 = some (0#64) := afterAdvance _ _ (by decide)
  let s12 := advance s11 .x1 (p.returnPC) (address b 68)
  have f12 : Active g s12 := f11.advance .x1 (p.returnPC) (address b 68) (by simp [ScratchRegister])
  have e12 : Executes [readAt b 66 (address f 40) 8] s11 s12 := by
    have ptr : (rX_bits (r 2)).run s11 =
        .ok (f) s11 := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ x11_2]
    have ptrStage (next : Address) : (rX_bits (r 2)).run (put s11 .nextPC next) =
        .ok (f) (put s11 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x11_2)]
    have stackLink : mappedBytes (view g s11) (address f 40) 8 = p.returnPC := by
      exact (lengthKeeps s9 5 (by decide)).trans
        ((byteKeeps s6 1 (by decide) (BitVec.ofNat 8 (p.r.bytes + p.s.bytes)) 5 (by decide)).trans
        ((show mappedBytes (view g s6) (address f 40) 8 = mappedBytes (view g s5) (address f 40) 8 by
          simpa only [address_zero] using byteKeeps s5 0 (by decide) 48#8 5 (by decide)).trans saved.returnWord))
    have run := stepLoadWord entry f11.frame (by decide : 66 ∈ offsetsRISCV64) rfl p11
      f (address f 40) rfl ptr ptrStage (q := .x1) rfl (by decide) (by intros; rfl)
      (fun u fr => entry.stackRead u fr 5 (by decide))
      (stackWordAligned entry 5 (by decide)) f11.x1 f11.x2
    have value : mappedBytes (view g s11) (address f 40) 8 = p.returnPC := stackLink
    change Executes [readAt b 66 (address f 40) 8] s11
      (advance s11 .x1 (mappedBytes (view g s11) (address f 40) 8) (address b 68)) at run
    rwa [value] at run
  have p12 : s12.regs.get? .PC = some (address b 68) := read_put _ _ _
  have x12_2 : s12.regs.get? .x2 = some (f) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x11_2
  have x12_10 : s12.regs.get? .x10 = some (0#64) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x11_10
  have x12_1 : s12.regs.get? .x1 = some (p.returnPC) := afterAdvance _ _ (by decide)
  let s13 := advance s12 .x2 (p.sp) (address b 70)
  have f13 : Active g s13 := f12.advance .x2 (p.sp) (address b 70) (by simp [ScratchRegister])
  have e13 : Executes [event b 68] s12 s13 := by
    have rd (next : Address) : (rX_bits (r 2)).run (put s12 .nextPC next) =
        .ok (f) (put s12 .nextPC next) := by
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
        run_read _ .x2 _ (inStage _ _ _ _ (by decide) x12_2)]
    have run := stepAdd entry f12.frame (by decide : 68 ∈ offsetsRISCV64) rfl p12
      (f) (q := .x2) rfl (by decide) rd (by intros; rfl)
    have result : (f) + sign_extend (m := 64) (48#12) = p.sp := by change p.sp - 48#64 + 48#64 = p.sp; bv_omega
    change Executes [event b 68] s12
      (advance s12 .x2 ((f) + sign_extend (m := 64) (48#12)) (address b 70)) at run
    rwa [result] at run
  have p13 : s13.regs.get? .PC = some (address b 70) := read_put _ _ _
  have x13_2 : s13.regs.get? .x2 = some (p.sp) := afterAdvance _ _ (by decide)
  have x13_10 : s13.regs.get? .x10 = some (0#64) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x12_10
  have x13_1 : s13.regs.get? .x1 = some (p.returnPC) := (afterAdvanceKeep _ _ (by decide) (by decide) (by decide)).trans x12_1
  let t := setPCs s13 p.returnPC
  have e14 := stepReturn entry f13.frame p13 x13_1
  have act : Active g t := (f13.update .nextPC p.returnPC (by simp [ScratchRegister])).update
    .PC p.returnPC (by simp [ScratchRegister])
  have keep {q : Register} (h1 : q ≠ .PC) (h2 : q ≠ .nextPC) :
      t.regs.get? q = s13.regs.get? q := by
    unfold t setPCs
    rw [read_put_other _ _ _ _ h1, read_put_other _ _ _ _ h2]
  have frame : Frame g {g with machine := t} :=
    ⟨act.frame.protected
      ((keep (by decide) (by decide)).trans (x13_1.trans entry.link.symm))
      ((keep (by decide) (by decide)).trans (x13_2.trans
        (activeReg .x2 (entry.registers .x2 (by simp))).symm)), act.aux, rfl⟩
  have status : reg t .x10 = 0 := by
    change (t.regs.get? .x10).getD 0 = 0
    rw [keep (by decide) (by decide), x13_10]
    rfl
  refine ⟨t, ?_, read_put _ _ _, ?_, status, frame, ?_⟩
  · exact e1.append (e2.append (e3.append (e4.append (e5.append (e6.append (e7.append
      (e8.append (e9.append (e10.append (e11.append (e12.append (e13.append e14))))))))))))
  · exact (read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .PC)).trans (read_put _ _ _)
  · rfl

end Quic.DerSigPut.RISCV64
