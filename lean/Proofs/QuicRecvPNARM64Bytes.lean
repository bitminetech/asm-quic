import Proofs.QuicRecvPNARM64Safety

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

theorem writeWordByte (m : Memory) (p a : Address) (v : Word)
    (fits : p.toNat + 8 ≤ 2^64) :
    (m.write64 p v).read8 a =
      if p.toNat ≤ a.toNat ∧ a.toNat < p.toNat + 8 then
        (byteOf v.toNat (a.toNat - p.toNat)).toBitVec
      else m.read8 a := by
  let r : Region := ⟨p, 8⟩
  have valid : r.Valid := fits
  split
  · rename_i inside
    let i := a.toNat - p.toNat
    have bound : i < 8 := by dsimp [i]; omega
    have absolute : a = addr p i := by
      apply BitVec.eq_of_toNat_eq
      have eq := addrNat (r := r) (i := i) valid bound
      change (addr p i).toNat = p.toNat + i at eq
      rw [eq]
      dsimp [i]
      omega
    rw [show a.toNat - p.toNat = i from rfl]
    rw [absolute, byteOnWrite64 _ _ _ _ bound]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb', byteOf, UInt8.toBitVec_ofNat', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    rw [show 256^i = 2^(8*i) from by rw [show 256 = 2^8 by decide, Nat.pow_mul]]
  · rename_i outside
    simp only [Memory.read8]
    rw [write64StableCell]
    intro j hj he
    apply outside
    have inside : r.Contains (addr p j) := regionAt (r := r) valid hj
    exact he.symm ▸ inside

theorem invalidRefines {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t)
    (bad : 12 < (machineCount s).toNat) : Refines (model os) s t := by
  have result : outcome (model os) s = .invalid := by
    change Quic.RecvPN.result (entryBytes s) s.layout.space.base.toNat s.layout.packet.base.toNat = _
    simp [Quic.RecvPN.result, receive, ← readCountBytes, capacity, bad]
  intro a outside
  rw [result]
  have nonzero : (model os).status t ≠ 0 := by
    rw [referenceStatus loaded run, result]
    decide
  simpa [memoryAfter, bytes, model] using executionRollback loaded run nonzero a outside

theorem duplicateOutcome {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (legal : (machineCount s).toNat ≤ 12)
    (duplicate : (recvPlan s).2 = .duplicate) :
    outcome (model os) s = .recorded true (machineRanges s) := by
  have selected : select (machinePacket s).toNat (machineRanges s) = .duplicate := by
    rw [← recvPlanReference loaded legal]
    cases plan : recvPlan s with
    | mk i action => simp [plan, fromPlan] at duplicate ⊢; rw [duplicate]
  have canon := loaded.valid.2 (readCountBytes s ▸ legal)
  change Canonical (decode (entryBytes s) s.layout.space.base.toNat _) at canon
  rw [← readCountBytes] at canon
  change Quic.RecvPN.result (entryBytes s) s.layout.space.base.toNat s.layout.packet.base.toNat = _
  unfold Quic.RecvPN.result
  rw [← readCountBytes, ← readPacketBytes]
  change receive (machineCount s).toNat (machineRanges s) (machinePacket s).toNat = _
  rw [← rangeLength s, receive_selected (show Canonical (machineRanges s) from canon),
    if_neg (by rw [rangeLength]; exact Nat.not_lt.mpr legal), if_pos selected]

def baseEvents {os : OS} (l : Load os.profile) (s : Guest) : List Access :=
  entryEvents l.actualEntry (localStack os.profile s.machine.sp).base
    s.layout.space.base s.layout.packet.base (machineCount s).toNat

def returnEvents {os : OS} (l : Load os.profile) (s : Guest) : List Access :=
  epilogueEvents l.actualEntry (localStack os.profile s.machine.sp).base

def duplicateStoreEvents (base seen : Address) : List Access :=
  [plain base 232, storedWord (addr base 236) seen, plain base 240, plain base 244]

theorem duplicateExecution {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) (legal : (machineCount s).toNat ≤ 12)
    (duplicate : (recvPlan s).2 = .duplicate) :
    ∃ actual, Executes l s.machine
        (((baseEvents l s ++ recvWalkEvents l s) ++ duplicateStoreEvents l.actualEntry s.layout.seen.base) ++
          returnEvents l s) [] actual ∧
      actual.mem = (frameSavedMemory s.machine).write64 s.layout.seen.base 1 := by
  obtain ⟨q, head, ready, pc, mem, stack, _, _, output, _⟩ := legalWalk loaded legal
  rw [duplicate] at pc
  have body : InBody l s q := ⟨mem.symm ▸ .nil _, stack, ready.2.1, output⟩
  have canWrite : q.mem.canWrite s.layout.seen.base 8 = true := by
    rw [(body.memory.frameReady loaded body.stack body.live).write]
    exact loaded.write _ _ (Or.inl rfl) (Or.inr (Or.inl ⟨Nat.le_refl _, Nat.le_refl _⟩))
  obtain ⟨p, outputRun, atExit, pm, psp, live, _⟩ :=
    publishDuplicate loaded.geom ready pc output canWrite
  have upd : Updates s (frameSavedMemory s.machine) p.mem :=
    pm.symm ▸ body.memory.store _ _ (Or.inr (Or.inl rfl))
  have atFrame := psp.trans stack
  obtain ⟨actual, returned, _, am, _, _, _, _, _⟩ := epilogue
    (upd.frameReady loaded atFrame (live.trans ready.2.1)).text atExit (upd.returnFrame loaded atFrame).1
    (upd.returnFrame loaded atFrame).2
  rw [atFrame] at returned
  exact ⟨actual, (head.append outputRun).finish returned, am.trans (pm.trans (by rw [mem]))⟩

theorem duplicateRefines {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t)
    (legal : (machineCount s).toNat ≤ 12)
    (duplicate : (recvPlan s).2 = .duplicate) : Refines (model os) s t := by
  obtain ⟨actual, ran, ram⟩ := duplicateExecution loaded legal duplicate
  have eq := (deterministic run.2.2 ran).2.2
  intro a outside
  rw [duplicateOutcome loaded legal duplicate]
  change t.machine.mem.read8 a =
    (if s.layout.seen.base.toNat ≤ a.toNat ∧ a.toNat < s.layout.seen.base.toNat + 8 then
      byteOf 1 (a.toNat - s.layout.seen.base.toNat) else entryBytes s a.toNat).toBitVec
  rw [eq, ram, writeWordByte]
  · split <;> simp [entryBytes, frameRead8Outside loaded a outside]
  · have full := loaded.geom.valid s.layout.seen (by simp)
    have part := loaded.geom.extent.2.2
    exact Nat.le_trans (Nat.add_le_add_left part _) full

end Quic.RecvPN.ARM64
