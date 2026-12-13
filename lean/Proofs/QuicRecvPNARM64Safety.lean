import Proofs.QuicRecvPNARM64Result

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 20000

theorem fetchBound {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (geom : Geometry l b sp) {s : State} {i : Instr} {text : Slice}
    (fetched : fetch l s = some (text, i)) :
    ∃ r ∈ codeRegions l, Fits r s.pc 4 ∧ r.Contains s.pc := by
  have fromSite (base : Address) (code : Linked.Code)
      (members : ∀ off ∈ code.starts, off + 4 ≤ code.bytes.length)
      (member : (⟨base, code.bytes.length⟩ : Region) ∈ codeRegions l)
      (fetched : fetchAt base code s = some i) :
      ∃ r ∈ codeRegions l, Fits r s.pc 4 ∧ r.Contains s.pc := by
    let r : Region := ⟨base, code.bytes.length⟩
    have site : (s.pc - base).toNat ∈ code.starts := by
      unfold fetchAt at fetched
      split at fetched
      · exact List.contains_iff_mem.mp ‹_›
      · contradiction
    have absolute : s.pc = addr base (s.pc - base).toNat := by
      unfold addr
      rw [BitVec.ofNat_toNat]
      bv_omega
    refine ⟨r, member, ?_, ?_⟩
    · rw [absolute]
      exact fitsAt (codeValid geom _ member) (by decide) (members _ site)
    · rw [absolute]
      exact regionAt (codeValid geom _ member) (by have h := members _ site; change (s.pc - base).toNat < code.bytes.length; omega)
  have recv : ∀ off ∈ (Linked.recvCode os.profile).starts,
      off + 4 ≤ (Linked.recvCode os.profile).bytes.length := by
    have sites : (Linked.recvCode os.profile).starts = (List.range 70).map (4 * ·) := by cases os <;> rfl
    have len : (Linked.recvCode os.profile).bytes.length = 280 := by cases os <;> decide
    rw [sites, len]
    intro off inSites
    obtain ⟨j, jBound, rfl⟩ := List.mem_map.mp inSites
    have bound := List.mem_range.mp jBound
    omega
  have insert : ∀ off ∈ (Linked.insertCode os.profile).starts,
      off + 4 ≤ (Linked.insertCode os.profile).bytes.length := by
    have sites : (Linked.insertCode os.profile).starts = (List.range 32).map (4 * ·) := by cases os <;> rfl
    have len : (Linked.insertCode os.profile).bytes.length = 128 := by cases os <;> decide
    rw [sites, len]
    intro off inSites
    obtain ⟨j, jBound, rfl⟩ := List.mem_map.mp inSites
    have bound := List.mem_range.mp jBound
    omega
  have remove : ∀ off ∈ (Linked.removeCode os.profile).starts,
      off + 4 ≤ (Linked.removeCode os.profile).bytes.length := by
    have sites : (Linked.removeCode os.profile).starts = (List.range 23).map (4 * ·) := by cases os <;> rfl
    have len : (Linked.removeCode os.profile).bytes.length = 92 := by cases os <;> decide
    rw [sites, len]
    intro off inSites
    obtain ⟨j, jBound, rfl⟩ := List.mem_map.mp inSites
    have bound := List.mem_range.mp jBound
    omega
  unfold fetch at fetched
  cases h0 : fetchAt l.actualEntry (Linked.recvCode os.profile) s with
  | some inst =>
    simp [h0] at fetched
    exact fromSite _ _ recv (by simp [codeRegions]) (h0.trans (congrArg some fetched.2))
  | none =>
    cases h1 : fetchAt (Linked.insertEntry l) (Linked.insertCode os.profile) s with
    | some inst =>
      simp [h0, h1] at fetched
      exact fromSite _ _ insert (by simp [codeRegions]) (h1.trans (congrArg some fetched.2))
    | none =>
      cases h2 : fetchAt (Linked.removeEntry l) (Linked.removeCode os.profile) s with
      | some inst =>
        simp [h0, h1, h2] at fetched
        exact fromSite _ _ remove (by simp [codeRegions]) (h2.trans (congrArg some fetched.2))
      | none => simp [h0, h1, h2] at fetched

private theorem observationFetch (i : Instr) (s : State) :
    (observe i s).pc = s.pc ∧ (observe i s).fetch = s.pc ∧ (observe i s).fetchWidth = 4 := by
  unfold observe
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem executionFetchBounds {os : OS} {l : Load os.profile} {b : Layout} {sp : Address}
    (geom : Geometry l b sp) {s t : State} {es cs} (run : Executes l s es cs t) :
    ∀ e ∈ es, ∃ r ∈ codeRegions l, Fits r e.fetch e.fetchWidth ∧ r.Contains e.pc := by
  induction run with
  | done => simp
  | @step s t i text es cs _ _ fetched _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | tail
    · obtain ⟨pc, fetch, width⟩ := observationFetch i s
      rw [pc, fetch, width]
      exact fetchBound geom fetched
    · exact ih e tail

private theorem traceSimdLoad (sz : SimdMemSize) (m : Memory) (n : Nat)
    (vt : BitVec 5) (ea : Address) (s : State) :
    (simdLoadRegs sz m n vt ea s).trace = s.trace := by
  induction n generalizing vt ea s with
  | zero => rfl
  | succ n ih => simp only [simdLoadRegs, ih]; rfl

private theorem traceAdvance (s : State) : s.advancePC.trace = s.trace := rfl
private theorem traceWrite (s : State) (r : Reg) (v : Word) : (s.writeReg64 r v).trace = s.trace := by
  cases r <;> rfl

private theorem traceSimdResult (s : State) (rd : BitVec 5) (r : Except String (BitVec 128)) :
    (applySimdResult s rd r).trace = s.trace := by
  cases r <;> rfl

private theorem traceSimdSatResult (s : State) (rd : BitVec 5)
    (r : Except String (BitVec 128)) (flags : Option (BitVec 32)) :
    (applySimdSatResult s rd r flags).trace = s.trace := by
  cases r <;> cases flags <;> rfl

private theorem traceWidthWrite (s : State) (width : Width) (r : Reg) (v : Word) :
    (s.writeReg width r v).trace = s.trace := by
  cases width <;> cases r <;> rfl

private theorem traceVectorWrite (s : State) (r : BitVec 5) (v : BitVec 128) :
    (s.writeVReg128 r v).trace = s.trace := rfl

private theorem traceIte (p : Prop) [Decidable p] (s t : State) :
    (if p then s else t).trace = if p then s.trace else t.trace := by
  split <;> rfl

set_option maxHeartbeats 1000000 in
private theorem evalTrace (base : Address) (image : Linked.Code) (i : Instr) (s : State) :
    ((program base image).evalInst i s).trace = s.trace := by
  cases i <;>
    simp only [program, Program.ofWords, Program.evalInst, execInstWithSvc, evalSvc,
      noSyscalls, execAddSubImm, execAddSubExt, execAddSubShift, execAddSubCarry, execLogicalImm,
      execLogicalShift, execMoveWide, execBitfield, execCondSelect, execCondCompare, execDataProc1,
      execDataProc2, execDataProc3, execLdr, execLdrLit, execStr, execLdp, execStp] <;>
    repeat' first | rfl | simp (config := {failIfUnchanged := true}) only
      [traceAdvance, traceWrite, traceWidthWrite, traceVectorWrite, traceSimdLoad, traceSimdResult, traceSimdSatResult, traceIte, ite_self] | split

theorem executionTraceStable {os : OS} {l : Load os.profile} {s t : State} {es cs}
    (run : Executes l s es cs t) : t.trace = s.trace := by
  induction run with
  | done => rfl
  | @step s t i text es cs _ _ _ _ ih =>
    refine ih.trans ?_
    cases text <;> exact evalTrace _ _ i s

private theorem framePermissions (s : State) (a : Address) :
    (frameSavedMemory s).perm a = s.mem.perm a := by
  have keeps (base : Address) (m : Memory) (xs : List (Nat × Word)) :
      (writeFrame base m xs).perm a = m.perm a := by
    induction xs generalizing m with
    | nil => rfl
    | cons slot rest ih =>
      rcases slot with ⟨offset, value⟩
      change (writeFrame base (m.write64 (addr base offset) value) rest).perm a = _
      rw [ih, write64Permission]
  exact keeps _ _ _

private theorem updatesPermissions {s : Guest} {m n : Memory}
    (upd : Updates s m n) (a : Address) : n.perm a = m.perm a := by
  induction upd with
  | nil => rfl
  | store _ _ _ _ ih => rw [write64Permission, ih]

theorem executionPermissions {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t) :
    ∀ a, t.machine.mem.perm a = s.machine.mem.perm a := by
  intro a
  by_cases legal : (machineCount s).toNat ≤ 12
  · obtain ⟨_, _, _, ran, _, _, _, upd, _, _, _, _⟩ := legalExecution loaded legal
    rw [(deterministic run.2.2 ran).2.2, updatesPermissions upd a, framePermissions]
  · obtain ⟨_, ran, _, _, mem, _⟩ := invalidExecution loaded (Nat.lt_of_not_ge legal)
    rw [(deterministic run.2.2 ran).2.2, mem, framePermissions]

theorem executionStable {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {es cs t} (run : (model os).run l s es cs t) :
    (model os).stable s t :=
  ⟨executionPermissions loaded run, executionTraceStable run.2.2⟩

end Quic.RecvPN.ARM64
