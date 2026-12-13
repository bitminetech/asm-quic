import Proofs.QuicCertMessageRISCV64Body

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.CertMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem addrZero (d : Address) : address d 0 = d := by
  simp [address, atOffset]

theorem addrStep (d : Address) (i : Nat) : address (d + 1#64) i = address d (i+1) := by
  simpa [address, atOffset, Nat.add_comm] using offset_add d 1 i

theorem mappedWordAgrees (s : Guest) (m t : RAMMachine) (a : Address) (n : Nat)
    (h : ∀ i < n, liveByte s t (address a i) = liveByte s m (address a i)) :
    mappedBytes (view s t) a n = mappedBytes (view s m) a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h0 : liveByte s t a = liveByte s m a := by simpa [addrZero] using h 0 (by omega)
    cases n with
    | zero => exact h0
    | succ n =>
      have r : mappedBytes (view s t) (a + 1#64) (n+1) =
          mappedBytes (view s m) (a + 1#64) (n+1) := by
        apply ih
        intro i hi
        have shifted : address (a + 1#64) i = address a (i+1) := addrStep a i
        rw [shifted]
        exact h _ (by omega)
      unfold mappedBytes
      rw [r]
      exact congrArg _ h0


private theorem argsWord {l s} (entry : Loaded l s) {t : RAMMachine}
    (fr : MachineFrame s t) (off : Nat) (within : off + 8 ≤ 32) :
    mappedBytes (view s t) (address (key l s).args off) 8 = read64 s (address (key l s).args off) := by
  apply mappedWordAgrees
  intro j hj
  change liveByte s t (atOffset (atOffset (key l s).args off) j) =
    liveByte s s.machine (atOffset (atOffset (key l s).args off) j)
  rw [offset_add]
  have good : (argsRegion (key l s)).Contains (address (key l s).args (off+j)) :=
    inside_offset (entry.geometry.validReads _ (by simp [reads])) (by change off+j < 32; omega)
  unfold liveByte
  rw [← fr.1.2 _ (entry.argsProtected _ good)]

private theorem argAligned {l s} (h : Loaded l s) (off : Nat) (mul : off % 8 = 0) :
    (address (key l s).args off).toNat % 8 = 0 := by
  have base := h.geometry.argsAligned
  simp [address, atOffset, BitVec.toNat_add]
  omega

def validation (k : Public) : List Access :=
  [readAt k.entry 0 (address k.args 0) 8, event k.entry 4] ++
    if k.count = 0 then [] else
    [event k.entry 8, event k.entry 12] ++
    if maxCertificate < k.count then [] else
    [readAt k.entry 16 (address k.args 8) 8, event k.entry 20] ++
    if k.sourceExtent < k.count then [] else
    [readAt k.entry 24 (address k.args 16) 8, readAt k.entry 28 (address k.args 24) 8, event k.entry 32] ++
    if k.destinationExtent < k.destinationOffset then [] else
    [event k.entry 36, event k.entry 40, event k.entry 44]

def validatedSite (k : Public) : Nat :=
  if expectedStatus k = 2 then 176 else if expectedStatus k = 1 then 168 else 48

structure ValidationResult (l : Load .linuxRV) (s : Guest) (t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (address l.actualEntry (validatedSite (key l s)))
  memory : t.mem = s.machine.mem
  source : t.regs.get? .x10 = some (key l s).src
  destination : t.regs.get? .x12 = some (key l s).dst
  written : t.regs.get? .x13 = some (key l s).written
  count : t.regs.get? .x14 = some (BitVec.ofNat 64 (key l s).count)
  offset : successful (key l s) → t.regs.get? .x15 = some (BitVec.ofNat 64 (key l s).destinationOffset)
  total : successful (key l s) → t.regs.get? .x17 = some (BitVec.ofNat 64 (size (key l s)))
  frame : MachineFrame s t

theorem validate {l s} (h : Loaded l s) :
    ∃ t, Executes (validation (key l s)) s.machine t ∧ ValidationResult l s t := by
  let b := l.actualEntry
  let k := key l s
  let n := read64 s (address k.args 0)
  let cap := read64 s (address k.args 8)
  let off := read64 s (address k.args 16)
  let ext := read64 s (address k.args 24)
  have hn : n.toNat = k.count := by simp [n, addrZero]; rfl
  have hcap : cap.toNat = k.sourceExtent := by
    unfold cap
    rw [h.sourceExtentEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s.sourceExtent < 2^64 from h.geometry.sourceExtentWord)]
    rfl
  have hoff : off.toNat = k.destinationOffset := rfl
  have hext : ext.toNat = k.destinationExtent := by
    unfold ext
    rw [h.destinationExtentEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show s.destinationExtent < 2^64 from h.geometry.destinationExtentWord)]
    rfl
  have countWord : n = BitVec.ofNat 64 k.count := by rw [← hn]; exact (BitVec.ofNat_toNat 64 n).symm
  have offsetWord : off = BitVec.ofNat 64 k.destinationOffset := by rw [← hoff]; exact (BitVec.ofNat_toNat 64 off).symm
  have totalWord : n + 13#64 = BitVec.ofNat 64 (size k) := by
    change n + 13#64 = BitVec.ofNat 64 (13 + k.count)
    rw [BitVec.ofNat_add, ← countWord]
    exact BitVec.add_comm ..
  have kn : k.entry = b := rfl
  have ar : s.machine.regs.get? .x11 = some k.args := startReg h .x11 (by decide)
  have src : s.machine.regs.get? .x10 = some k.src := startReg h .x10 (by decide)
  have dst : s.machine.regs.get? .x12 = some k.dst := startReg h .x12 (by decide)
  have written : s.machine.regs.get? .x13 = some k.written := startReg h .x13 (by decide)
  have start := MachineFrame.refl s
  have scope (o : Nat) (member : o ∈ ([0,8,16,24] : List Nat)) :
      ReadScope k (address k.args o) 8 := Or.inl ⟨rfl, ⟨o, member, rfl⟩⟩
  let a := advance s.machine .x14 n (address b 4)
  have stepa : Executes [readAt b 0 (address k.args 0) 8] s.machine a := by
    have seen := stepRead h ReadAt.count rfl start.1 (by simpa only [addrZero] using h.pc) k.args
      (readX11 ar) (runX11 ar) (scope 0 (by decide)) (argAligned h 0 (by decide))
    have bits := argsWord h start 0 (by decide)
    change Executes [readAt b 0 (address k.args 0) 8] s.machine
      (advance s.machine .x14 (mappedBytes (view s s.machine) (address k.args 0) 8) (address b 4)) at seen
    rw [bits] at seen
    exact seen
  have aF : MachineFrame s a := start.advance _ _ _ (by simp [ScratchRegister])
  have zero : n = 0#64 ↔ k.count = 0 := by rw [← hn, ← BitVec.toNat_inj]; rfl
  have opc := stepBranch h BranchAt.empty aF.1 (atAdvance _ _ _ _) (n) (0)
    (runX14 (show a.regs.get? .x14 = some (n) by simp [a, advance, setPCs, read_put, read_put_other, ar, src, dst, written])) (runZero _)
  by_cases empty : k.count = 0
  · let c := setPCs a (address b 176)
    have stepc : Executes [event b 4] a c := by
      simpa [hn, hcap, hoff, hext, maxCertificate, branchTest, beq_iff_eq, zero, empty, c, b] using opc
    have cF : MachineFrame s c := aF.pcs _
    refine ⟨c, ?_, ?_⟩
    · change Executes (validation k) _ _
      simpa only [validation, maxCertificate, kn, empty, if_pos, if_neg, List.cons_append, List.nil_append] using
        ((stepa).append stepc)
    · have code : expectedStatus k = 2 := by
        simp [expectedStatus, status, maxCertificate, empty]
      refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, cF⟩
      · change c.regs.get? .PC = some (address b (validatedSite k))
        simp [c, setPCs, read_put, validatedSite, code]
      · change c.regs.get? .x10 = some k.src
        simp [c, a, advance, setPCs, read_put, read_put_other, src]
      · change c.regs.get? .x12 = some k.dst
        simp [c, a, advance, setPCs, read_put, read_put_other, dst]
      · change c.regs.get? .x13 = some k.written
        simp [c, a, advance, setPCs, read_put, read_put_other, written]
      · change c.regs.get? .x14 = some (BitVec.ofNat 64 k.count)
        simp [c, a, advance, setPCs, read_put, read_put_other, countWord]
      · intro ok
        change expectedStatus k = 0 at ok
        exact Nat.noConfusion (code.symm.trans ok)
      · intro ok
        change expectedStatus k = 0 at ok
        exact Nat.noConfusion (code.symm.trans ok)
  let c := setPCs a (address b 8)
  have stepc : Executes [event b 4] a c := by
    simpa [hn, hcap, hoff, hext, maxCertificate, branchTest, beq_iff_eq, zero, empty, c, b] using opc
  have cF : MachineFrame s c := aF.pcs _
  let d := advance c .x15 (512) (address b 12)
  have stepd : Executes [event b 8] c d :=
    stepAdd h AddAt.maxCert rfl cF.1 (atSetPCs _ _) 0 (runZero _ _)
  have dF : MachineFrame s d := cF.advance _ _ _ (by simp [ScratchRegister])
  have ope := stepBranch h BranchAt.oversized dF.1 (atAdvance _ _ _ _) (512) (n)
    (runX15 (show d.regs.get? .x15 = some (512) by simp [d, c, a, advance, setPCs, read_put, read_put_other, ar, src, dst, written])) (runX14 (show d.regs.get? .x14 = some (n) by simp [d, c, a, advance, setPCs, read_put, read_put_other, ar, src, dst, written]))
  by_cases big : 512 < k.count
  · let e := setPCs d (address b 176)
    have stepe : Executes [event b 12] d e := by
      simpa [hn, hcap, hoff, hext, maxCertificate, branchTest, show (512 : Address).toNat = 512 by rfl, big, e, b] using ope
    have eF : MachineFrame s e := dF.pcs _
    refine ⟨e, ?_, ?_⟩
    · change Executes (validation k) _ _
      simpa only [validation, maxCertificate, kn, empty, big, if_pos, if_neg, List.cons_append, List.nil_append] using
        ((((stepa).append stepc).append stepd).append stepe)
    · have code : expectedStatus k = 2 := by
        simp [expectedStatus, status, maxCertificate, empty, big]
      refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, eF⟩
      · change e.regs.get? .PC = some (address b (validatedSite k))
        simp [e, setPCs, read_put, validatedSite, code]
      · change e.regs.get? .x10 = some k.src
        simp [e, d, c, a, advance, setPCs, read_put, read_put_other, src]
      · change e.regs.get? .x12 = some k.dst
        simp [e, d, c, a, advance, setPCs, read_put, read_put_other, dst]
      · change e.regs.get? .x13 = some k.written
        simp [e, d, c, a, advance, setPCs, read_put, read_put_other, written]
      · change e.regs.get? .x14 = some (BitVec.ofNat 64 k.count)
        simp [e, d, c, a, advance, setPCs, read_put, read_put_other, countWord]
      · intro ok
        change expectedStatus k = 0 at ok
        exact Nat.noConfusion (code.symm.trans ok)
      · intro ok
        change expectedStatus k = 0 at ok
        exact Nat.noConfusion (code.symm.trans ok)
  let e := setPCs d (address b 16)
  have stepe : Executes [event b 12] d e := by
    simpa [hn, hcap, hoff, hext, maxCertificate, branchTest, show (512 : Address).toNat = 512 by rfl, big, e, b] using ope
  have eF : MachineFrame s e := dF.pcs _
  let f := advance e .x15 cap (address b 20)
  have stepf : Executes [readAt b 16 (address k.args 8) 8] e f := by
    have seen := stepRead h ReadAt.sourceExtent rfl eF.1 (atSetPCs _ _) k.args
      (readX11 (show e.regs.get? .x11 = some k.args by simp [e, d, c, a, advance, setPCs, read_put, read_put_other, ar])) (runX11 (show e.regs.get? .x11 = some k.args by simp [e, d, c, a, advance, setPCs, read_put, read_put_other, ar])) (scope 8 (by decide)) (argAligned h 8 (by decide))
    have bits := argsWord h eF 8 (by decide)
    change Executes [readAt b 16 (address k.args 8) 8] e
      (advance e .x15 (mappedBytes (view s e) (address k.args 8) 8) (address b 20)) at seen
    rw [bits] at seen
    exact seen
  have fF : MachineFrame s f := eF.advance _ _ _ (by simp [ScratchRegister])
  have opg := stepBranch h BranchAt.sourceShort fF.1 (atAdvance _ _ _ _) (cap) (n)
    (runX15 (show f.regs.get? .x15 = some (cap) by simp [f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar, src, dst, written])) (runX14 (show f.regs.get? .x14 = some (n) by simp [f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar, src, dst, written]))
  by_cases short : k.sourceExtent < k.count
  · let g := setPCs f (address b 176)
    have stepg : Executes [event b 20] f g := by
      simpa [hn, hcap, hoff, hext, maxCertificate, branchTest, short, g, b] using opg
    have gF : MachineFrame s g := fF.pcs _
    refine ⟨g, ?_, ?_⟩
    · change Executes (validation k) _ _
      simpa only [validation, maxCertificate, kn, empty, big, short, if_pos, if_neg, List.cons_append, List.nil_append] using
        ((((((stepa).append stepc).append stepd).append stepe).append stepf).append stepg)
    · have code : expectedStatus k = 2 := by
        simp [expectedStatus, status, maxCertificate, empty, big, short]
      refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, gF⟩
      · change g.regs.get? .PC = some (address b (validatedSite k))
        simp [g, setPCs, read_put, validatedSite, code]
      · change g.regs.get? .x10 = some k.src
        simp [g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, src]
      · change g.regs.get? .x12 = some k.dst
        simp [g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, dst]
      · change g.regs.get? .x13 = some k.written
        simp [g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, written]
      · change g.regs.get? .x14 = some (BitVec.ofNat 64 k.count)
        simp [g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, countWord]
      · intro ok
        change expectedStatus k = 0 at ok
        exact Nat.noConfusion (code.symm.trans ok)
      · intro ok
        change expectedStatus k = 0 at ok
        exact Nat.noConfusion (code.symm.trans ok)
  let g := setPCs f (address b 24)
  have stepg : Executes [event b 20] f g := by
    simpa [hn, hcap, hoff, hext, maxCertificate, branchTest, short, g, b] using opg
  have gF : MachineFrame s g := fF.pcs _
  let i := advance g .x15 off (address b 28)
  have stepi : Executes [readAt b 24 (address k.args 16) 8] g i := by
    have seen := stepRead h ReadAt.destinationOffset rfl gF.1 (atSetPCs _ _) k.args
      (readX11 (show g.regs.get? .x11 = some k.args by simp [g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar])) (runX11 (show g.regs.get? .x11 = some k.args by simp [g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar])) (scope 16 (by decide)) (argAligned h 16 (by decide))
    have bits := argsWord h gF 16 (by decide)
    change Executes [readAt b 24 (address k.args 16) 8] g
      (advance g .x15 (mappedBytes (view s g) (address k.args 16) 8) (address b 28)) at seen
    rw [bits] at seen
    exact seen
  have iF : MachineFrame s i := gF.advance _ _ _ (by simp [ScratchRegister])
  let j := advance i .x16 ext (address b 32)
  have stepj : Executes [readAt b 28 (address k.args 24) 8] i j := by
    have seen := stepRead h ReadAt.destinationExtent rfl iF.1 (atAdvance _ _ _ _) k.args
      (readX11 (show i.regs.get? .x11 = some k.args by simp [i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar])) (runX11 (show i.regs.get? .x11 = some k.args by simp [i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar])) (scope 24 (by decide)) (argAligned h 24 (by decide))
    have bits := argsWord h iF 24 (by decide)
    change Executes [readAt b 28 (address k.args 24) 8] i
      (advance i .x16 (mappedBytes (view s i) (address k.args 24) 8) (address b 32)) at seen
    rw [bits] at seen
    exact seen
  have jF : MachineFrame s j := iF.advance _ _ _ (by simp [ScratchRegister])
  have opm := stepBranch h BranchAt.offsetOutside jF.1 (atAdvance _ _ _ _) (ext) (off)
    (runX16 (show j.regs.get? .x16 = some (ext) by simp [j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar, src, dst, written])) (runX15 (show j.regs.get? .x15 = some (off) by simp [j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar, src, dst, written]))
  by_cases skipped : k.destinationExtent < k.destinationOffset
  · let m := setPCs j (address b 176)
    have stepm : Executes [event b 32] j m := by
      simpa [hn, hcap, hoff, hext, maxCertificate, branchTest, skipped, m, b] using opm
    have mF : MachineFrame s m := jF.pcs _
    refine ⟨m, ?_, ?_⟩
    · change Executes (validation k) _ _
      simpa only [validation, maxCertificate, kn, empty, big, short, skipped, if_pos, if_neg, List.cons_append, List.nil_append] using
        (((((((((stepa).append stepc).append stepd).append stepe).append stepf).append stepg).append stepi).append stepj).append stepm)
    · have code : expectedStatus k = 2 := by
        simp [expectedStatus, status, maxCertificate, empty, big, short, skipped]
      refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, mF⟩
      · change m.regs.get? .PC = some (address b (validatedSite k))
        simp [m, setPCs, read_put, validatedSite, code]
      · change m.regs.get? .x10 = some k.src
        simp [m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, src]
      · change m.regs.get? .x12 = some k.dst
        simp [m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, dst]
      · change m.regs.get? .x13 = some k.written
        simp [m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, written]
      · change m.regs.get? .x14 = some (BitVec.ofNat 64 k.count)
        simp [m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, countWord]
      · intro ok
        change expectedStatus k = 0 at ok
        exact Nat.noConfusion (code.symm.trans ok)
      · intro ok
        change expectedStatus k = 0 at ok
        exact Nat.noConfusion (code.symm.trans ok)
  let m := setPCs j (address b 36)
  have stepm : Executes [event b 32] j m := by
    simpa [hn, hcap, hoff, hext, maxCertificate, branchTest, skipped, m, b] using opm
  have mF : MachineFrame s m := jF.pcs _
  let p := advance m .x16 (ext - off) (address b 40)
  have stepp : Executes [event b 36] m p :=
    stepRegOp h RegOpAt.capacity rfl mF.1 (atSetPCs _ _) ext off
      (runX16 (show m.regs.get? .x16 = some (ext) by simp [m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar, src, dst, written])) (runX15 (show m.regs.get? .x15 = some (off) by simp [m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar, src, dst, written]))
  have pF : MachineFrame s p := mF.advance _ _ _ (by simp [ScratchRegister])
  let q := advance p .x17 (n + 13#64) (address b 44)
  have stepq : Executes [event b 40] p q :=
    stepAdd h AddAt.total rfl pF.1 (atAdvance _ _ _ _) n (runX14 (show p.regs.get? .x14 = some (n) by simp [p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar, src, dst, written]) _)
  have qF : MachineFrame s q := pF.advance _ _ _ (by simp [ScratchRegister])
  have diff : (ext - off).toNat = k.destinationExtent - k.destinationOffset := by
    rw [BitVec.toNat_sub_of_le (show off.toNat ≤ ext.toNat by rw [hoff, hext]; exact Nat.le_of_not_gt skipped), hext, hoff]
  have sizeBits : (n + 13#64).toNat = size k := by
    have small : k.count ≤ 512 := by simpa [maxCertificate] using Nat.le_of_not_gt big
    rw [BitVec.toNat_add, hn, show (13#64).toNat = 13 by rfl, Nat.mod_eq_of_lt (by omega)]
    unfold size messageSize
    omega
  have opu := stepBranch h BranchAt.destShort qF.1 (atAdvance _ _ _ _) (ext - off) (n + 13#64)
    (runX16 (show q.regs.get? .x16 = some (ext - off) by simp [q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar, src, dst, written])) (runX17 (show q.regs.get? .x17 = some (n + 13#64) by simp [q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, ar, src, dst, written]))
  by_cases room : k.destinationExtent - k.destinationOffset < size k
  · let u := setPCs q (address b 168)
    have stepu : Executes [event b 44] q u := by
      simpa [hn, hcap, hoff, hext, maxCertificate, branchTest, diff, sizeBits, room, u, b] using opu
    have uF : MachineFrame s u := qF.pcs _
    refine ⟨u, ?_, ?_⟩
    · change Executes (validation k) _ _
      simpa only [validation, maxCertificate, kn, empty, big, short, skipped, room, if_pos, if_neg, List.cons_append, List.nil_append] using
        ((((((((((((stepa).append stepc).append stepd).append stepe).append stepf).append stepg).append stepi).append stepj).append stepm).append stepp).append stepq).append stepu)
    · have code : expectedStatus k = 1 := by
        simp [expectedStatus, status, maxCertificate, empty, big, short, skipped, show k.destinationExtent - k.destinationOffset < messageSize k.count from room]
      refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, uF⟩
      · change u.regs.get? .PC = some (address b (validatedSite k))
        simp [u, setPCs, read_put, validatedSite, code]
      · change u.regs.get? .x10 = some k.src
        simp [u, q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, src]
      · change u.regs.get? .x12 = some k.dst
        simp [u, q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, dst]
      · change u.regs.get? .x13 = some k.written
        simp [u, q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, written]
      · change u.regs.get? .x14 = some (BitVec.ofNat 64 k.count)
        simp [u, q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, countWord]
      · intro ok
        change expectedStatus k = 0 at ok
        exact Nat.noConfusion (code.symm.trans ok)
      · intro ok
        change expectedStatus k = 0 at ok
        exact Nat.noConfusion (code.symm.trans ok)
  let u := setPCs q (address b 48)
  have stepu : Executes [event b 44] q u := by
    simpa [hn, hcap, hoff, hext, maxCertificate, branchTest, diff, sizeBits, room, u, b] using opu
  have uF : MachineFrame s u := qF.pcs _

  refine ⟨u, ?_, ?_⟩
  · change Executes (validation k) _ _
    simpa only [validation, maxCertificate, kn, empty, big, short, skipped, room, if_pos, if_neg, List.cons_append, List.nil_append] using
      ((((((((((((stepa).append stepc).append stepd).append stepe).append stepf).append stepg).append stepi).append stepj).append stepm).append stepp).append stepq).append stepu)
  · have code : expectedStatus k = 0 := by
      simp [expectedStatus, status, maxCertificate, empty, big, short, skipped, show ¬ k.destinationExtent - k.destinationOffset < messageSize k.count from room]
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, uF⟩
    · change u.regs.get? .PC = some (address b (validatedSite k))
      simp [u, setPCs, read_put, validatedSite, code]
    · change u.regs.get? .x10 = some k.src
      simp [u, q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, src]
    · change u.regs.get? .x12 = some k.dst
      simp [u, q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, dst]
    · change u.regs.get? .x13 = some k.written
      simp [u, q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, written]
    · change u.regs.get? .x14 = some (BitVec.ofNat 64 k.count)
      simp [u, q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, countWord]
    · intro _
      change u.regs.get? .x15 = some (BitVec.ofNat 64 k.destinationOffset)
      simp [u, q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, offsetWord]
    · intro _
      change u.regs.get? .x17 = some (BitVec.ofNat 64 (size k))
      simp [u, q, p, m, j, i, g, f, e, d, c, a, advance, setPCs, read_put, read_put_other, totalWord]

theorem outputWritable {l s} (h : Loaded l s) (ok : successful (key l s)) (i : Nat)
    (hi : i < size (key l s)) : Writable (key l s) (address (output (key l s)) i) :=
  Or.inl (output_contains h.geometry ok (inside_offset (output_valid h.geometry ok) (by rwa [output_size ok])))

end Quic.CertMessage.RISCV64
