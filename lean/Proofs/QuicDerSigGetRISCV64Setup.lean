import Proofs.QuicDerSigGetRISCV64Header
import Proofs.QuicDerSigGetRISCV64Nested

namespace Quic.DerSigGet.RISCV64

set_option maxRecDepth 1000000
set_option maxHeartbeats 600000

open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.DerIntGet (Access address address_zero callReturn region)
open Quic.DerIntGet.RISCV64 (branchTest)
open Quic.DerIntGet.RISCV64 (r GPR Assignment)

def firstSetupTrace (p : Public) : List Access :=
  [writeAt p.entry 88 (stackSlot p 0) 8, event p.entry 92,
   writeAt p.entry 96 (stackSlot p 1) 8, event p.entry 100,
   writeAt p.entry 104 (stackSlot p 2) 8, event p.entry 108,
   writeAt p.entry 112 (stackSlot p 3) 8, event p.entry 116, event p.entry 120]

theorem SavedArgs.keep {p g s t} (a : SavedArgs p g s)
    (same : ∀ k, 5 ≤ k → k ≤ 8 → savedWord p g t k = savedWord p g s k) :
    SavedArgs p g t :=
  ⟨(same 5 (by decide) (by decide)).trans a.input, (same 6 (by decide) (by decide)).trans a.found,
    (same 7 (by decide) (by decide)).trans a.signature, (same 8 (by decide) (by decide)).trans a.link⟩

theorem firstSetup {l g s f} (a : Stage l g s 88 f (callReturn l)) (h : Loaded l g)
    (ready : HeaderRegisters (key l g) f) (args : SavedArgs (key l g) g s)
    (bounded : (key l g).count ≤ 72) :
    let p := key l g
    ∃ t f', Executes (firstSetupTrace p) s t ∧ Stage l g t 124 f' (callReturn l) ∧
      Prepared p g t 2 0 ∧ SavedArgs p g t ∧ ByteFrame g p.stackWritable.Contains s t := by
  let p := key l g
  change p.count ≤ 72 at bounded
  obtain ⟨u, w0, a92, frame0, count, keep0⟩ :=
    a.storeStack h 5 0 (by decide) (BitVec.ofNat 64 p.count) (by decide) rfl ready.stack (fun next => by
      rw [← ready.count]; exact (a.regs.stage next).at .x5)
  obtain ⟨v, c2, a96, memV⟩ := a92.add' h .x5 none 2 2 (by decide) rfl rfl
  obtain ⟨w, w1, a100, frame1, offset, keep1⟩ :=
    a96.storeStack h 5 1 (by decide) 2 (by decide) rfl ready.stack
      (fun next => (a96.regs.stage next).at .x5)
  obtain ⟨x, c8, a104, memX⟩ := a100.add' h .x5 none 8 8 (by decide) rfl rfl
  obtain ⟨y, w2, a108, frame2, nextCap, keep2⟩ :=
    a104.storeStack h 5 2 (by decide) 8 (by decide) rfl ready.stack
      (fun next => (a104.regs.stage next).at .x5)
  obtain ⟨z, c32, a112, memZ⟩ := a108.add' h .x5 none 32 32 (by decide) rfl rfl
  obtain ⟨j, w3, a116, frame3, magCap, keep3⟩ :=
    a112.storeStack h 5 3 (by decide) 32 (by decide) rfl ready.stack
      (fun next => (a112.regs.stage next).at .x5)
  obtain ⟨k, cb, a120, memK⟩ := a116.add' h .x11 (some .x2) 0 (frameAddress p) (by decide) rfl
    (show f .x2 + 0#64 = frameAddress p by rw [BitVec.add_zero, ready.stack])
  obtain ⟨t, cn, a124, memT⟩ := a120.add' h .x12 (some .x2) 32 (address (frameAddress p) 32) (by decide) rfl
    (show f .x2 + 32 = address (frameAddress p) 32 by rw [ready.stack]; rfl)
  have finalMem := memT.trans memK
  have path := w0.append (c2.append (w1.append (c8.append (w2.append (c32.append (w3.append (cb.append cn)))))))
  refine ⟨t, _, path, a124, ?_, ?_, ?_⟩
  · have h0 := (liveWord_mem finalMem).trans ((keep3 0 (by decide) (by decide)).trans
        ((liveWord_mem memZ).trans ((keep2 0 (by decide) (by decide)).trans
          ((liveWord_mem memX).trans ((keep1 0 (by decide) (by decide)).trans
            ((liveWord_mem memV).trans count))))))
    have h1 := (liveWord_mem finalMem).trans ((keep3 1 (by decide) (by decide)).trans
        ((liveWord_mem memZ).trans ((keep2 1 (by decide) (by decide)).trans
          ((liveWord_mem memX).trans offset))))
    have h2 := (liveWord_mem finalMem).trans ((keep3 2 (by decide) (by decide)).trans
        ((liveWord_mem memZ).trans nextCap))
    have h3 := (liveWord_mem finalMem).trans magCap
    have hi : t.regs.get? .x10 = some p.input := (a124.keep .x10).trans (congrArg some ready.input)
    have hs : t.regs.get? .x2 = some (frameAddress p) := (a124.keep .x2).trans (congrArg some ready.stack)
    have hm : t.regs.get? .x13 = some p.signature := (a124.keep .x13).trans (congrArg some ready.signature)
    refine ⟨hi, hs, a124.keep .x11, a124.keep .x12, by simpa only [address_zero] using hm, ?_, ?_, ?_, ?_⟩
    · have eq : liveWord g t (frameAddress p) = BitVec.ofNat 64 p.count := by
        simpa only [savedWord, stackSlot, Nat.mul_zero, address_zero] using h0
      rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    · exact congrArg BitVec.toNat h1
    · exact congrArg BitVec.toNat h2
    · exact congrArg BitVec.toNat h3
  · exact (((((((args.keep (fun k lo hi => keep0 k (by omega) (by omega))).mem memV).keep
      (fun k lo hi => keep1 k (by omega) (by omega))).mem memX).keep
      (fun k lo hi => keep2 k (by omega) (by omega))).mem memZ).keep
      (fun k lo hi => keep3 k (by omega) (by omega))).mem finalMem
  · exact ((((frame0.memRight memV).trans frame1).memRight memX).trans
      (frame2.memRight memZ)).trans (frame3.memRight finalMem)

theorem keepStackAfterInteger {l g s t ret start slot} (h : Loaded l g)
    (which : slot = 0 ∨ slot = 32) (enough : 64 ≤ (key l g).signatureCapacity)
    (scope : ByteFrame g (Quic.DerIntGet.Published (integerPublic (key l g) ret start slot)) s t)
    (j : Nat) (hj : j < 10) (apart : j ≠ 4) :
    savedWord (key l g) g t j = savedWord (key l g) g s j := by
  let p := key l g
  let q := integerPublic p ret start slot
  apply wordCongr
  intro i hi
  apply scope
  have outNext : ¬ (region q.next 8).Contains (address (stackSlot p j) i) :=
    stackWordsSeparate h (by decide : 4 < 10) hj apart hi
  have outMag : ¬ (region q.magnitude 32).Contains (address (stackSlot p j) i) := by
    intro hit
    have fits : slot + 32 ≤ g.extents.signature := by
      have upper := h.geometry.declared.2.2
      change p.signatureCapacity ≤ g.extents.signature at upper
      change 64 ≤ p.signatureCapacity at enough
      rcases which with rfl | rfl <;> omega
    have mag := containedAt (h.geometry.valid (region p.signature g.extents.signature) (by simp [p]))
      fits (by decide : 0 < 32) hit
    have actual := stackSlotByte h hj (Quic.DerIntGet.contains_of_index _ (stackSlotValid h j hj) hi)
    exact h.geometry.writableDisjoint.2.2 _ mag actual
  intro write
  change Quic.DerIntGet.Published q _ at write
  unfold Quic.DerIntGet.Published at write
  split at write
  · exact write
  · exact write.elim outNext (fun b => outMag b.2)

def nextTrace (p : Public) : List Access :=
  [readAt p.entry 128 (stackSlot p 4) 8, event p.entry 132]

theorem firstNext {l g s f link} (a : Stage l g s 128 f link) (h : Loaded l g)
    (sp : f .x2 = frameAddress (key l g)) :
    let p := key l g
    let n := savedWord p g s 4
    ∃ t, Executes (nextTrace p) s t ∧
      Stage l g t (if n = 0 then 192 else 136) (f.set .x5 n) link ∧ t.mem = s.mem := by
  let p := key l g
  let n := savedWord p g s 4
  obtain ⟨u, rd, a132, memU⟩ := a.loadStack h .x5 4 (by decide) (by decide) rfl sp
  have route : (if branchTest .BEQ n 0 then 192 else 136) = (if n = 0 then 192 else 136) := by
    by_cases z : n = 0 <;> simp [branchTest, z]
  obtain ⟨t, br, stage, memT⟩ := a132.branch' h (some .x5) none _ .next route
  exact ⟨t, rd.append br, stage, memT.trans memU⟩

def secondSetupTrace (p : Public) : List Access :=
  [writeAt p.entry 136 (stackSlot p 1) 8, readAt p.entry 140 (stackSlot p 5) 8,
   event p.entry 144, event p.entry 148, readAt p.entry 152 (stackSlot p 7) 8, event p.entry 156]

theorem secondSetup {l g s f link} (a : Stage l g s 136 f link) (h : Loaded l g)
    (sp : f .x2 = frameAddress (key l g)) (args : SavedArgs (key l g) g s)
    (count : (savedWord (key l g) g s 0).toNat = (key l g).count)
    (nextCap : (savedWord (key l g) g s 2).toNat = 8)
    (magCap : (savedWord (key l g) g s 3).toNat = 32) :
    let p := key l g
    ∃ t f', Executes (secondSetupTrace p) s t ∧ Stage l g t 160 f' link ∧
      Prepared p g t (f .x5).toNat 32 ∧ SavedArgs p g t ∧ ByteFrame g p.stackWritable.Contains s t := by
  let p := key l g
  obtain ⟨u, w1, a140, frame, offset, keep⟩ :=
    a.storeStack h 5 1 (by decide) (f .x5) (by decide) rfl sp
      (fun next => (a.regs.stage next).at .x5)
  have saved := args.keep (fun k lo hi => keep k (by omega) (by omega))
  obtain ⟨v, ri, a144, memV⟩ := a140.loadStack h .x10 5 (by decide) (by decide) rfl sp
  obtain ⟨w, cb, a148, memW⟩ := a144.add' h .x11 (some .x2) 0 (frameAddress p) (by decide) rfl
    (show f .x2 + 0#64 = frameAddress p by rw [BitVec.add_zero, sp])
  obtain ⟨x, cn, a152, memX⟩ := a148.add' h .x12 (some .x2) 32 (address (frameAddress p) 32) (by decide) rfl
    (show f .x2 + 32 = address (frameAddress p) 32 by rw [sp]; rfl)
  have xMem := memX.trans (memW.trans memV)
  obtain ⟨y, rm, a156, memY⟩ := a152.loadStack h .x13 7 (by decide) (by decide) rfl sp
  obtain ⟨t, cm, a160, memT⟩ := a156.add' h .x13 (some .x13) 32 (address p.signature 32) (by decide) rfl
    (show savedWord p g x 7 + 32 = address p.signature 32 by rw [(saved.mem xMem).signature]; rfl)
  have finalMem := memT.trans (memY.trans xMem)
  have hi : t.regs.get? .x10 = some p.input := (a160.keep .x10).trans (congrArg some saved.input)
  have hs : t.regs.get? .x2 = some (frameAddress p) := (a160.keep .x2).trans (congrArg some sp)
  have word (k : Nat) (hk : k < 10) (ne : k ≠ 1) :
      savedWord p g t k = savedWord p g s k := (liveWord_mem finalMem).trans (keep k hk ne)
  refine ⟨t, _, w1.append (ri.append (cb.append (cn.append (rm.append cm)))), a160,
    ⟨hi, hs, a160.keep .x11, a160.keep .x12, a160.keep .x13, ?_, ?_, ?_, ?_⟩,
    saved.mem finalMem, frame.memRight finalMem⟩
  · have eq : liveWord g t (frameAddress p) = liveWord g s (frameAddress p) := by
      simpa only [savedWord, stackSlot, Nat.mul_zero, address_zero] using word 0 (by decide) (by decide)
    rw [eq]
    change (liveWord g s (frameAddress p)).toNat = p.count
    simpa only [savedWord, stackSlot, Nat.mul_zero, address_zero] using count
  · exact congrArg BitVec.toNat ((liveWord_mem finalMem).trans offset)
  · exact (congrArg BitVec.toNat (word 2 (by decide) (by decide))).trans nextCap
  · exact (congrArg BitVec.toNat (word 3 (by decide) (by decide))).trans magCap

end Quic.DerSigGet.RISCV64
