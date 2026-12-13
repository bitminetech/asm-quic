import Proofs.QuicDerIntGetRISCV64Values

set_option maxRecDepth 100000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerIntGet.RISCV64
open Sail.ConcurrencyInterfaceV1.PreSail
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

/-- Content validation starts after the four fields, the tag and the length
have passed their checks. The register equalities describe that join point. -/
private theorem verifyContent {l s f} (h : Loaded l s)
    (b88 : Block l s s.machine ((List.range 22).map fun j => prefixEvent (key l s) (4*j)) 88 f)
    (cursor : f .x10 = address (key l s).input (key l s).start)
    (next : f .x12 = (key l s).next) (magnitude : f .x13 = (key l s).magnitude)
    (start : f .x14 = BitVec.ofNat 64 (key l s).start)
    (len : f .x16 = BitVec.ofNat 64 (key l s).lengthOctet)
    (ns : ¬ (key l s).nextCapacity < 8) (ms : ¬ (key l s).magnitudeCapacity < 32)
    (os : ¬ (key l s).count < (key l s).start)
    (ss : ¬ (key l s).count - (key l s).start < 3)
    (ts : ¬ (key l s).octet 0 ≠ 2) (es : ¬ (key l s).lengthOctet = 0)
    (ls : ¬ 33 < (key l s).lengthOctet)
    (tr : ¬ (key l s).count - (key l s).start - 2 < (key l s).lengthOctet) :
    let p := key l s
    let route := path p
    ∃ f, Block l s s.machine ((prefixSites route).map (prefixEvent p)) (publishSite route) f ∧
      f .x12 = p.next ∧ f .x13 = p.magnitude ∧
      (∀ sign, route = .accepted sign →
        f .x10 = address p.input (p.start+2) ∧ f .x14 = BitVec.ofNat 64 p.start ∧
          f .x16 = BitVec.ofNat 64 p.lengthOctet) := by
  change ∃ f, Block l s s.machine ((prefixSites (path (key l s))).map (prefixEvent (key l s))) (publishSite (path (key l s))) f ∧ _
  have ge : (key l s).count ≤ s.extents.input := h.geometry.declaredInput
  have octBound (j : Nat) : ((key l s).octet j).toNat < 2^64 :=
    Nat.lt_trans ((key l s).octet j).toNat_lt (by decide)
  have lenBound : (key l s).lengthOctet < 2^64 := octBound 1
  have imm0 : sign_extend (m := 64) (0#12) = 0#64 := by decide
  have imm1 : sign_extend (m := 64) (1#12) = 1#64 := by decide
  have imm2 : sign_extend (m := 64) (2#12) = 2#64 := by decide
  have imm32 : sign_extend (m := 64) (32#12) = 32#64 := by decide
  have imm128 : sign_extend (m := 64) (128#12) = 128#64 := by decide
  have b92 := (b88.append fun a => a.add h .x10 (some .x10) (2#12) .i88 (by decide)).normalize
    (new := address (key l s).input ((key l s).start+2)) (by simp [Assignment.set, rvOperand, cursor, imm2, nextAddress])
  have inCount2 : (key l s).start+2 < (key l s).count := by omega
  have asByte2 := byteWord (l := l) (s := s) 2 inCount2
  change (liveByte s s.machine (address (key l s).input ((key l s).start+2))).zeroExtend 64 = BitVec.ofNat 64 ((key l s).octet 2).toNat at asByte2
  have b96 := (b92.append fun a => a.input h .x5 ((key l s).start+2) .lead (by decide) (by omega) (by
    simp [Assignment.set, rvOperand, imm0, imm1, nextAddress])).normalize
    (new := BitVec.ofNat 64 ((key l s).octet 2).toNat) asByte2
  have b100 := (b96.append fun a => a.add h .x6 none (128#12) .i96 (by decide)).normalize
    (new := 128#64) (by simp [rvOperand, imm128])
  by_cases ng : 128 ≤ ((key l s).octet 2).toNat
  ·
    have out := b100.append fun a => a.branch h (some .x5) (some .x6) .BGEU (j := 224) .i100 (by
      simp [branchGe, rvOperand, Assignment.set, wordNat (octBound 2), ng] <;> omega)
    have route : path (key l s) = .negative := by simp [path, ns, ms, os, ss, ts, es, ls, tr, ng] <;> omega
    rw [route]
    refine ⟨_, out, ?_, ?_, ?_⟩
    · simp [Assignment.set, next]
    · simp [Assignment.set, magnitude]
    · intro sign accepted
      exact Path.noConfusion accepted
  ·
    have b104 := b100.append fun a => a.branch h (some .x5) (some .x6) .BGEU (j := 104) .i100 (by
      simp [branchGe, rvOperand, Assignment.set, wordNat (octBound 2), ng] <;> omega)
    by_cases lead : (key l s).octet 2 = 0
    ·
      have leadZ : ((key l s).octet 2).toNat = 0 := by simp [lead]
      have b108 := b104.append fun a => a.branch h (some .x5) none .BNE (j := 108) .i104 (by
        simp [branchNe, rvOperand, Assignment.set, wordNat (octBound 2), leadZ] <;> omega)
      have b112 := (b108.append fun a => a.add h .x7 none (1#12) .i108 (by decide)).normalize
        (new := 1#64) (by simp [rvOperand, imm1])
      by_cases zz : (key l s).lengthOctet = 1
      ·
        have out := b112.append fun a => a.branch h (some .x16) (some .x7) .BEQ (j := 224) .i112 (by
          simp [branchEq, rvOperand, Assignment.set, len, wordNat lenBound, zz] <;> omega)
        have route : path (key l s) = .zero := by simp [path, ns, ms, os, ss, ts, es, ls, tr, ng, lead, zz] <;> omega
        rw [route]
        refine ⟨_, out, ?_, ?_, ?_⟩
        · simp [Assignment.set, next]
        · simp [Assignment.set, magnitude]
        · intro sign accepted
          exact Path.noConfusion accepted
      ·
        have b116 := b112.append fun a => a.branch h (some .x16) (some .x7) .BEQ (j := 116) .i112 (by
          simp [branchEq, rvOperand, Assignment.set, len, wordNat lenBound, zz] <;> omega)
        have inCount3 : (key l s).start+3 < (key l s).count := by omega
        have asByte3 := byteWord (l := l) (s := s) 3 inCount3
        change (liveByte s s.machine (address (key l s).input ((key l s).start+3))).zeroExtend 64 = BitVec.ofNat 64 ((key l s).octet 3).toNat at asByte3
        have b120 := (b116.append fun a => a.input h .x5 ((key l s).start+3) .second (by decide) (by omega) (by
          simp [Assignment.set, rvOperand, imm0, imm1, nextAddress])).normalize
          (new := BitVec.ofNat 64 ((key l s).octet 3).toNat) asByte3
        by_cases un : ((key l s).octet 3).toNat < 128
        ·
          have out := b120.append fun a => a.branch h (some .x5) (some .x6) .BLTU (j := 224) .i120 (by
            simp [branchLt, rvOperand, Assignment.set, wordNat (octBound 3), un] <;> omega)
          have route : path (key l s) = .unnecessary := by simp [path, ns, ms, os, ss, ts, es, ls, tr, ng, lead, zz, un] <;> omega
          rw [route]
          refine ⟨_, out, ?_, ?_, ?_⟩
          · simp [Assignment.set, next]
          · simp [Assignment.set, magnitude]
          · intro sign accepted
            exact Path.noConfusion accepted
        ·
          have b124 := b120.append fun a => a.branch h (some .x5) (some .x6) .BLTU (j := 124) .i120 (by
            simp [branchLt, rvOperand, Assignment.set, wordNat (octBound 3), un] <;> omega)
          have out := b124.append fun a => a.jump h
          have route : path (key l s) = .accepted true := by simp [path, ns, ms, os, ss, ts, es, ls, tr, ng, lead, zz, un] <;> omega
          rw [route]
          refine ⟨_, out, ?_, ?_, ?_⟩
          · simp [Assignment.set, next]
          · simp [Assignment.set, magnitude]
          · intro sign accepted
            simp [Assignment.set, start, len]
    ·
      have leadNZ : ((key l s).octet 2).toNat ≠ 0 := fun z => lead (UInt8.toNat.inj z)
      have b128 := b104.append fun a => a.branch h (some .x5) none .BNE (j := 128) .i104 (by
        simp [branchNe, rvOperand, Assignment.set, wordNat (octBound 2), leadNZ] <;> omega)
      have b132 := (b128.append fun a => a.add h .x5 none (32#12) .i128 (by decide)).normalize
        (new := 32#64) (by simp [rvOperand, imm32])
      by_cases ov : 32 < (key l s).lengthOctet
      ·
        have out := b132.append fun a => a.branch h (some .x5) (some .x16) .BLTU (j := 224) .i132 (by
          simp [branchLt, rvOperand, Assignment.set, len, wordNat lenBound, ov] <;> omega)
        have route : path (key l s) = .oversized := by simp [path, ns, ms, os, ss, ts, es, ls, tr, ng, lead, ov] <;> omega
        rw [route]
        refine ⟨_, out, ?_, ?_, ?_⟩
        · simp [Assignment.set, next]
        · simp [Assignment.set, magnitude]
        · intro sign accepted
          exact Path.noConfusion accepted
      ·
        have b136 := b132.append fun a => a.branch h (some .x5) (some .x16) .BLTU (j := 136) .i132 (by
          simp [branchLt, rvOperand, Assignment.set, len, wordNat lenBound, ov] <;> omega)
        have route : path (key l s) = .accepted false := by simp [path, ns, ms, os, ss, ts, es, ls, tr, ng, lead, ov] <;> omega
        rw [route]
        refine ⟨_, b136, ?_, ?_, ?_⟩
        · simp [Assignment.set, next]
        · simp [Assignment.set, magnitude]
        · intro sign accepted
          simp [Assignment.set, start, len]

/-- Check the tag and declared content length after the capacity and range guards. -/
private theorem verifyLength {l s f} (h : Loaded l s)
    (b48 : Block l s s.machine ((List.range 12).map fun j => prefixEvent (key l s) (4*j)) 48 f)
    (input : f .x10 = (key l s).input)
    (next : f .x12 = (key l s).next) (magnitude : f .x13 = (key l s).magnitude)
    (start : f .x14 = BitVec.ofNat 64 (key l s).start)
    (remaining : f .x15 = BitVec.ofNat 64 ((key l s).count - (key l s).start))
    (ns : ¬ (key l s).nextCapacity < 8) (ms : ¬ (key l s).magnitudeCapacity < 32)
    (os : ¬ (key l s).count < (key l s).start)
    (ss : ¬ (key l s).count - (key l s).start < 3) :
    let p := key l s
    let route := path p
    ∃ f, Block l s s.machine ((prefixSites route).map (prefixEvent p)) (publishSite route) f ∧
      f .x12 = p.next ∧ f .x13 = p.magnitude ∧
      (∀ sign, route = .accepted sign →
        f .x10 = address p.input (p.start+2) ∧ f .x14 = BitVec.ofNat 64 p.start ∧
          f .x16 = BitVec.ofNat 64 p.lengthOctet) := by
  change ∃ f, Block l s s.machine ((prefixSites (path (key l s))).map (prefixEvent (key l s))) (publishSite (path (key l s))) f ∧ _
  have ge : (key l s).count ≤ s.extents.input := h.geometry.declaredInput
  have countBound : (key l s).count < 2^64 := (word s (key l s).bounds).isLt
  have octBound (j : Nat) : ((key l s).octet j).toNat < 2^64 := Nat.lt_trans ((key l s).octet j).toNat_lt (by decide)
  have lenBound : (key l s).lengthOctet < 2^64 := octBound 1
  have tagTest : (((key l s).octet 0).toNat ≠ 2) = ((key l s).octet 0 ≠ 2) := by
    exact propext ⟨fun h' e => h' (congrArg UInt8.toNat e), fun h' e => h' (UInt8.toNat.inj e)⟩
  have imm0 : sign_extend (m := 64) (0#12) = 0#64 := by decide
  have imm1 : sign_extend (m := 64) (1#12) = 1#64 := by decide
  have imm2 : sign_extend (m := 64) (2#12) = 2#64 := by decide
  have imm33 : sign_extend (m := 64) (33#12) = 33#64 := by decide
  have imm128 : sign_extend (m := 64) (128#12) = 128#64 := by decide
  have b52 := (b48.append fun a => a.math h .x10 .x10 .x14 .ADD .i48 (by decide)).normalize
    (new := address (key l s).input (key l s).start) (by simp [Assignment.set, mathResult, input, start, address])
  have inCount0 : (key l s).start+0 < (key l s).count := by omega
  have asByte0 := byteWord (l := l) (s := s) 0 inCount0
  change (liveByte s s.machine (address (key l s).input ((key l s).start+0))).zeroExtend 64 = BitVec.ofNat 64 ((key l s).octet 0).toNat at asByte0
  have b56 := (b52.append fun a => a.input h .x5 ((key l s).start+0) .tag (by decide) (by omega) (by
    simp [Assignment.set, rvOperand, imm0, imm1, nextAddress])).normalize
    (new := BitVec.ofNat 64 ((key l s).octet 0).toNat) asByte0
  have b60 := (b56.append fun a => a.add h .x6 none (2#12) .i56 (by decide)).normalize
    (new := 2#64) (by simp [rvOperand, imm2])
  by_cases ts : (key l s).octet 0 ≠ 2
  ·
    have out := b60.append fun a => a.branch h (some .x5) (some .x6) .BNE (j := 224) .i60 (by
      simp [branchNe, rvOperand, Assignment.set, wordNat (octBound 0), tagTest, ts] <;> omega)
    have route : path (key l s) = .tag := by simp [path, ns, ms, os, ss, ts] <;> omega
    rw [route]
    refine ⟨_, out, ?_, ?_, ?_⟩
    · simp [Assignment.set, next]
    · simp [Assignment.set, magnitude]
    · intro sign accepted
      exact Path.noConfusion accepted
  ·
    have b64 := b60.append fun a => a.branch h (some .x5) (some .x6) .BNE (j := 64) .i60 (by
      simp [branchNe, rvOperand, Assignment.set, wordNat (octBound 0), tagTest, ts] <;> omega)
    have inCount1 : (key l s).start+1 < (key l s).count := by omega
    have asByte1 := byteWord (l := l) (s := s) 1 inCount1
    change (liveByte s s.machine (address (key l s).input ((key l s).start+1))).zeroExtend 64 = BitVec.ofNat 64 ((key l s).octet 1).toNat at asByte1
    have b68 := (b64.append fun a => a.input h .x16 ((key l s).start+1) .len (by decide) (by omega) (by
      simp [Assignment.set, rvOperand, imm0, imm1, nextAddress])).normalize
      (new := BitVec.ofNat 64 ((key l s).octet 1).toNat) asByte1
    by_cases es : (key l s).lengthOctet = 0
    ·
      have out := b68.append fun a => a.branch h (some .x16) none .BEQ (j := 224) .i68 (by
        simp [branchEq, rvOperand, Assignment.set, wordNat (octBound 1), show ((key l s).octet 1).toNat = (key l s).lengthOctet from rfl, es] <;> omega)
      have route : path (key l s) = .empty := by simp [path, ns, ms, os, ss, ts, es] <;> omega
      rw [route]
      refine ⟨_, out, ?_, ?_, ?_⟩
      · simp [Assignment.set, next]
      · simp [Assignment.set, magnitude]
      · intro sign accepted
        exact Path.noConfusion accepted
    ·
      have b72 := b68.append fun a => a.branch h (some .x16) none .BEQ (j := 72) .i68 (by
        simp [branchEq, rvOperand, Assignment.set, wordNat (octBound 1), show ((key l s).octet 1).toNat = (key l s).lengthOctet from rfl, es] <;> omega)
      have b76 := (b72.append fun a => a.add h .x5 none (33#12) .i72 (by decide)).normalize
        (new := 33#64) (by simp [rvOperand, imm33])
      by_cases ls : 33 < (key l s).lengthOctet
      ·
        have out := b76.append fun a => a.branch h (some .x5) (some .x16) .BLTU (j := 224) .i76 (by
          simp [branchLt, rvOperand, Assignment.set, wordNat (octBound 1), show ((key l s).octet 1).toNat = (key l s).lengthOctet from rfl, ls] <;> omega)
        have route : path (key l s) = .long := by simp [path, ns, ms, os, ss, ts, es, ls] <;> omega
        rw [route]
        refine ⟨_, out, ?_, ?_, ?_⟩
        · simp [Assignment.set, next]
        · simp [Assignment.set, magnitude]
        · intro sign accepted
          exact Path.noConfusion accepted
      ·
        have b80 := b76.append fun a => a.branch h (some .x5) (some .x16) .BLTU (j := 80) .i76 (by
          simp [branchLt, rvOperand, Assignment.set, wordNat (octBound 1), show ((key l s).octet 1).toNat = (key l s).lengthOctet from rfl, ls] <;> omega)
        have subTwo : BitVec.ofNat 64 ((key l s).count-(key l s).start) + sign_extend (m := 64) (4094#12) = BitVec.ofNat 64 ((key l s).count-(key l s).start-2) := by
          change BitVec.ofNat 64 ((key l s).count-(key l s).start) + (-2#64) = _
          rw [← BitVec.sub_eq_add_neg]
          exact wordSub (by omega) (by omega)
        have b84 := (b80.append fun a => a.add h .x15 (some .x15) (-2#12) .i80 (by decide)).normalize
          (new := BitVec.ofNat 64 ((key l s).count-(key l s).start-2)) (by simp [Assignment.set, rvOperand, remaining, subTwo])
        by_cases tr : (key l s).count-(key l s).start-2 < (key l s).lengthOctet
        ·
          have out := b84.append fun a => a.branch h (some .x15) (some .x16) .BLTU (j := 224) .i84 (by
            simp [branchLt, rvOperand, Assignment.set, wordNat (show (key l s).count-(key l s).start-2 < 2^64 from by omega), wordNat (octBound 1), show ((key l s).octet 1).toNat = (key l s).lengthOctet from rfl, tr] <;> omega)
          have route : path (key l s) = .truncated := by simp [path, ns, ms, os, ss, ts, es, ls, tr] <;> omega
          rw [route]
          refine ⟨_, out, ?_, ?_, ?_⟩
          · simp [Assignment.set, next]
          · simp [Assignment.set, magnitude]
          · intro sign accepted
            exact Path.noConfusion accepted
        ·
          have b88 := b84.append fun a => a.branch h (some .x15) (some .x16) .BLTU (j := 88) .i84 (by
            simp [branchLt, rvOperand, Assignment.set, wordNat (show (key l s).count-(key l s).start-2 < 2^64 from by omega), wordNat (octBound 1), show ((key l s).octet 1).toNat = (key l s).lengthOctet from rfl, tr] <;> omega)
          exact verifyContent h b88
            (by simp [Assignment.set]) (by simp [Assignment.set, next])
            (by simp [Assignment.set, magnitude]) (by simp [Assignment.set, start])
            (by simp [Assignment.set, Public.lengthOctet]) ns ms os ss ts es ls tr


theorem verifyPrefix {l s} (h : Loaded l s) :
    let p := key l s
    let route := path p
    ∃ f, Block l s s.machine ((prefixSites route).map (prefixEvent p)) (publishSite route) f ∧
      f .x12 = p.next ∧ f .x13 = p.magnitude ∧
      (∀ sign, route = .accepted sign →
        f .x10 = address p.input (p.start+2) ∧ f .x14 = BitVec.ofNat 64 p.start ∧
          f .x16 = BitVec.ofNat 64 p.lengthOctet) := by
  change ∃ f, Block l s s.machine ((prefixSites (path (key l s))).map (prefixEvent (key l s))) (publishSite (path (key l s))) f ∧ _
  have caps0 : (key l s).nextCapacity < 2^64 := (word s (address (key l s).bounds 16)).isLt
  have caps1 : (key l s).magnitudeCapacity < 2^64 := (word s (address (key l s).bounds 24)).isLt
  have countBound : (key l s).count < 2^64 := (word s (key l s).bounds).isLt
  have startBound : (key l s).start < 2^64 := (word s (address (key l s).bounds 8)).isLt
  have field0 : word s (address (key l s).bounds 0) = BitVec.ofNat 64 (key l s).count := by simp [address_zero]; exact wordID _
  have field0z : word s (key l s).bounds = BitVec.ofNat 64 (key l s).count := wordID _
  have field1 : word s (address (key l s).bounds 8) = BitVec.ofNat 64 (key l s).start := wordID _
  have field2 : word s (address (key l s).bounds 16) = BitVec.ofNat 64 (key l s).nextCapacity := wordID _
  have field3 : word s (address (key l s).bounds 24) = BitVec.ofNat 64 (key l s).magnitudeCapacity := wordID _
  have input : entryRegs s .x10 = (key l s).input := by simp [key, reg, entryRegs, GPR.register, GPR.type, Option.getD_map] <;> rfl
  have bounds : entryRegs s .x11 = (key l s).bounds := by simp [key, reg, entryRegs, GPR.register, GPR.type, Option.getD_map] <;> rfl
  have next : entryRegs s .x12 = (key l s).next := by simp [key, reg, entryRegs, GPR.register, GPR.type, Option.getD_map] <;> rfl
  have magnitude : entryRegs s .x13 = (key l s).magnitude := by simp [key, reg, entryRegs, GPR.register, GPR.type, Option.getD_map] <;> rfl
  have imm3 : sign_extend (m := 64) (3#12) = 3#64 := by decide
  have imm8 : sign_extend (m := 64) (8#12) = 8#64 := by decide
  have imm32 : sign_extend (m := 64) (32#12) = 32#64 := by decide
  have first := Located.entry h
  have b4 := first.bound h .x5 2 .next (by decide) bounds
  have b8 := (b4.append fun a => a.add h .x6 none (8#12) .i4 (by decide)).normalize
    (new := 8#64) (by simp [rvOperand, imm8])
  by_cases ns : (key l s).nextCapacity < 8
  ·
    have out := b8.append fun a => a.branch h (some .x5) (some .x6) .BLTU (j := 236) .i8 (by
      simp [branchLt, rvOperand, Assignment.set, wordNat, field2, caps0, ns] <;> omega)
    have route : path (key l s) = .needNext := by simp [path, ns] <;> omega
    rw [route]
    refine ⟨_, out, ?_, ?_, ?_⟩
    · simp [Assignment.set, next]
    · simp [Assignment.set, magnitude]
    · intro sign accepted
      exact Path.noConfusion accepted
  ·
    have b12 := b8.append fun a => a.branch h (some .x5) (some .x6) .BLTU (j := 12) .i8 (by
      simp [branchLt, rvOperand, Assignment.set, wordNat, field2, caps0, ns] <;> omega)
    have b16 := b12.append fun a => a.bound h .x5 3 .magnitude (by decide) (by simp [Assignment.set, bounds])
    have b20 := (b16.append fun a => a.add h .x6 none (32#12) .i16 (by decide)).normalize
      (new := 32#64) (by simp [rvOperand, imm32])
    by_cases ms : (key l s).magnitudeCapacity < 32
    ·
      have out := b20.append fun a => a.branch h (some .x5) (some .x6) .BLTU (j := 236) .i20 (by
        simp [branchLt, rvOperand, Assignment.set, wordNat, field3, caps1, ms] <;> omega)
      have route : path (key l s) = .needMagnitude := by simp [path, ns, ms] <;> omega
      rw [route]
      refine ⟨_, out, ?_, ?_, ?_⟩
      · simp [Assignment.set, next]
      · simp [Assignment.set, magnitude]
      · intro sign accepted
        exact Path.noConfusion accepted
    ·
      have b24 := b20.append fun a => a.branch h (some .x5) (some .x6) .BLTU (j := 24) .i20 (by
        simp [branchLt, rvOperand, Assignment.set, wordNat, field3, caps1, ms] <;> omega)
      have b28 := b24.append fun a => a.bound h .x14 1 .start (by decide) (by simp [Assignment.set, bounds])
      have b32 := b28.append fun a => a.bound h .x15 0 .count (by decide) (by simp [Assignment.set, bounds])
      by_cases os : (key l s).count < (key l s).start
      ·
        have out := b32.append fun a => a.branch h (some .x15) (some .x14) .BLTU (j := 224) .i32 (by
          simp [branchLt, rvOperand, Assignment.set, wordNat, field0, field0z, field1, startBound, countBound, address_zero, os] <;> omega)
        have route : path (key l s) = .offset := by simp [path, ns, ms, os] <;> omega
        rw [route]
        refine ⟨_, out, ?_, ?_, ?_⟩
        · simp [Assignment.set, next]
        · simp [Assignment.set, magnitude]
        · intro sign accepted
          exact Path.noConfusion accepted
      ·
        have b36 := b32.append fun a => a.branch h (some .x15) (some .x14) .BLTU (j := 36) .i32 (by
          simp [branchLt, rvOperand, Assignment.set, wordNat, field0, field0z, field1, startBound, countBound, address_zero, os] <;> omega)
        have b40 := (b36.append fun a => a.math h .x15 .x15 .x14 .SUB .i36 (by decide)).normalize
          (new := BitVec.ofNat 64 ((key l s).count-(key l s).start)) (by simp [Assignment.set, mathResult, field0, field0z, field1, countBound, wordSub, address_zero, show (key l s).start ≤ (key l s).count from by omega])
        have b44 := (b40.append fun a => a.add h .x5 none (3#12) .i40 (by decide)).normalize
          (new := 3#64) (by simp [rvOperand, imm3])
        by_cases ss : (key l s).count - (key l s).start < 3
        ·
          have out := b44.append fun a => a.branch h (some .x15) (some .x5) .BLTU (j := 224) .i44 (by
            simp [branchLt, rvOperand, Assignment.set, wordNat (show (key l s).count-(key l s).start < 2^64 from by omega), ss] <;> omega)
          have route : path (key l s) = .short := by simp [path, ns, ms, os, ss] <;> omega
          rw [route]
          refine ⟨_, out, ?_, ?_, ?_⟩
          · simp [Assignment.set, next]
          · simp [Assignment.set, magnitude]
          · intro sign accepted
            exact Path.noConfusion accepted
        ·
          have b48 := b44.append fun a => a.branch h (some .x15) (some .x5) .BLTU (j := 48) .i44 (by
            simp [branchLt, rvOperand, Assignment.set, wordNat (show (key l s).count-(key l s).start < 2^64 from by omega), ss] <;> omega)
          exact verifyLength h b48
            (by simp [Assignment.set, input]) (by simp [Assignment.set, next])
            (by simp [Assignment.set, magnitude]) (by simp [Assignment.set, field1])
            (by simp [Assignment.set]) ns ms os ss


end Quic.DerIntGet.RISCV64
