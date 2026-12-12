import Proofs.QuicCryptoUnackedRISCV64Records

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000


def recordsTrace (base : Baseline.Address) (b : Layout) : Nat → List RecordShape → List Access
  | _, [] => []
  | j, shape :: rest => recordTrace base b j shape ++ advanceTrace base b j ++ recordsTrace base b (j+1) rest

theorem scanRecords {l : Load .linuxRV} {s : Guest} (e : Loaded l s)
    (rest : List Record) {j : Nat}
    (index : (occupied s.layout.head s.layout.count s.layout.capacity s.slots).drop j = rest)
    {m : RAMMachine} {best : UInt64}
    (h : RingRegs s l m (if rest.isEmpty then 142 else 58) j rest.length best) :
    ∃ t, Executes (recordsTrace l.actualEntry s.layout j (rest.map (recordShape s.layout.space))) m t ∧
      Framed s t ∧ At l.actualEntry t 142 ∧ t.mem = s.machine.mem ∧ Holds t .x12 s.layout.result ∧
      Holds t .x15 (rest.foldl (recordMin s.layout.space) best).toBitVec := by
  induction rest generalizing j m best with
  | nil =>
    exact ⟨m, .stop _, h.frame, h.pc, h.mem, h.fixed.result, h.best⟩
  | cons packet rest ih =>
    have len := congrArg List.length index
    rw [List.length_drop, occupied_length, List.length_cons] at len
    have row : j < s.layout.count := by omega
    have idx : j < (occupied s.layout.head s.layout.count s.layout.capacity s.slots).length := by
      rwa [occupied_length]
    rw [List.drop_eq_getElem_cons idx, occupied_get] at index
    obtain ⟨rfl, tail⟩ := List.cons.inj index
    obtain ⟨a, wa, ra⟩ := inspectRecord e row h
    obtain ⟨b, wb, rb⟩ := advanceSlot e row (by omega) ra
    have atNext : RingRegs s l b (if rest.isEmpty then 142 else 58) (j+1) rest.length
        (recordMin s.layout.space best (s.layout.record s.slots j)) := by
      cases rest <;> simpa using rb
    obtain ⟨t, wt, ft, pt, mt, rt, bt⟩ := ih tail atNext
    refine ⟨t, ?_, ft, pt, mt, rt, bt⟩
    simpa [recordsTrace, List.append_assoc, Layout.record] using append wa (append wb wt)

def bodyTrace (k : Public) : List Access :=
  if k.layout.count = 0 then [] else ringTrace k.entry k.layout ++ recordsTrace k.entry k.layout 0 k.records

def finishTrace (k : Public) : List Access :=
  [writeAt k.entry 142 2 k.layout.result, plain k.entry 144 2, plain k.entry 146 2]

def entireTrace (k : Public) : List Access :=
  prefixTrace k.entry k.layout ++ bodyTrace k ++ finishTrace k

theorem scanBody {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    (h : PrefixRegs s l m) :
    ∃ t, Executes (bodyTrace (key l s)) m t ∧
      Framed s t ∧ At l.actualEntry t 142 ∧ t.mem = s.machine.mem ∧ Holds t .x12 s.layout.result ∧
      Holds t .x15 (expected s.layout s.sent s.slots).toBitVec := by
  let b := s.layout
  let all := occupied b.head b.count b.capacity s.slots
  have len : all.length = b.count := occupied_length ..
  have exp : expected b s.sent s.slots = all.foldl (recordMin b.space) s.sent := rfl
  by_cases empty : b.count = 0
  · have nil : all = [] := List.eq_nil_of_length_eq_zero (len.trans empty)
    refine ⟨m, ?_, h.frame, ?_, h.mem, h.result, ?_⟩
    · change Executes (if b.count = 0 then [] else _) m m
      rw [if_pos empty]
      exact .stop _
    · simpa only [show s.layout.count = 0 from empty, if_true] using h.pc
    · rw [exp, nil]; exact h.best
  · have nonempty : 0 < b.count := Nat.pos_of_ne_zero empty
    obtain ⟨a, wa, ra⟩ := ringStart e h nonempty
    have start : RingRegs s l a (if all.isEmpty then 142 else 58) 0 all.length s.sent := by
      rw [len]
      cases allEq : all with
      | nil =>
        rw [allEq] at len
        exact False.elim (empty len.symm)
      | cons f rest => exact ra
    obtain ⟨t, wt, ft, pt, mt, rt, bt⟩ := scanRecords e all List.drop_zero start
    refine ⟨t, ?_, ft, pt, mt, rt, bt⟩
    change Executes (if b.count = 0 then [] else
      ringTrace l.actualEntry b ++ recordsTrace l.actualEntry b 0 (all.map (recordShape b.space))) m t
    rw [if_neg empty]
    exact append wa wt

private theorem patchWord_mem_eq {m t : RAMMachine} (memory : m.mem = t.mem)
    (p v : Baseline.Address) : (patchWord m p v).mem = (patchWord t p v).mem := by
  unfold patchWord
  generalize List.range 8 = is
  induction is generalizing m t with
  | nil => exact memory
  | cons i is ih =>
    simp only [List.foldl_cons]
    apply ih
    change m.mem.insert _ _ = t.mem.insert _ _
    rw [memory]

theorem publish {l : Load .linuxRV} {s : Guest} (e : Loaded l s) {m : RAMMachine}
    (f : Framed s m) (pc : At l.actualEntry m 142)
    (memory : m.mem = s.machine.mem) (result : Holds m .x12 s.layout.result)
    (best : Holds m .x15 (expected s.layout s.sent s.slots).toBitVec) :
    ∃ t, Executes (finishTrace (key l s)) m t ∧ Framed s t ∧
      t.regs.get? .PC = some (returnPC l) ∧ Holds t .x10 0 ∧
      t.mem = (patchWord s.machine (s.physicalAt s.layout.result)
        (expected s.layout s.sent s.slots).toBitVec).mem := by
  let v := (expected s.layout s.sent s.slots).toBitVec
  let q := staged l.actualEntry m 142 2
  let a := retired (patchWord q (s.physicalAt s.layout.result) v) (address l.actualEntry 144)
  have wa := storeStep e f 142 2 (by decide) (by decide) pc (r 15) (r 12) 0
    s.layout.result s.layout.result v (BitVec.add_zero _) rfl rfl
    (read12 result) (read12 (read_staged result (by decide))) (read15 (read_staged best (by decide)))
  have pa : At l.actualEntry a 144 := read_put _ _ _
  have fa : Framed s a :=
    frame_trans (outputFrame e (afterStaging f) v) (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have ma : a.mem = (patchWord s.machine (s.physicalAt s.layout.result) v).mem := by
    change (patchWord m (s.physicalAt s.layout.result) v).mem = _
    exact patchWord_mem_eq memory _ _
  obtain ⟨b, wb, ub⟩ := alu144 e fa pa
  let d := staged l.actualEntry b 146 2
  let t := retired (put d .nextPC (returnPC l)) (returnPC l)
  have wt := retStep e ub.frame ub.pc
  have ft : Framed s t := frame_trans
    (frame_trans (afterStaging ub.frame) (frame_put _ _ _ _ (by simp [ScratchRegister])))
    (frame_put _ _ _ _ (by simp [ScratchRegister]))
  have status : Holds t .x10 0 :=
    (read_put_other _ _ _ _ (by decide)).trans
      ((read_put_other _ _ _ _ (by decide)).trans (read_staged ub.value (by decide)))
  exact ⟨t, append wa (append wb wt), ft, read_put _ _ _, status, ub.mem.trans ma⟩

theorem replay {l : Load .linuxRV} {s : Guest} (e : Loaded l s) :
    ∃ t, Executes (entireTrace (key l s)) s.machine t ∧ Framed s t ∧
      t.regs.get? .PC = some (returnPC l) ∧ Holds t .x10 0 ∧
      t.mem = (patchWord s.machine (s.physicalAt s.layout.result)
        (expected s.layout s.sent s.slots).toBitVec).mem := by
  obtain ⟨a, wa, ha⟩ := runPrefix e
  obtain ⟨b, wb, fb, pb, mb, rb, bb⟩ := scanBody e ha
  obtain ⟨t, wt, ft, pt, st, mt⟩ := publish e fb pb mb rb bb
  exact ⟨t, append (append wa wb) wt, ft, pt, st, mt⟩

end Quic.CryptoUnacked.RISCV64
