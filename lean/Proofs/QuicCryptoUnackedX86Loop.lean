import Proofs.QuicCryptoUnackedX86Records
import Proofs.QuicCryptoUnackedReference

namespace Quic.CryptoUnacked.X86_64

open X86 Baseline
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

structure RingRegs (t : Cpu) (b : Layout) (j n : Nat) (best : UInt64) : Prop where
  space : t.regs.r8 = b.space.toBitVec.setWidth 64
  best : t.regs.r9 = best.toBitVec
  remaining : t.regs.r10 = BitVec.ofNat 64 n
  start : t.regs.rsi = b.ring
  finish : t.regs.r11 = address b.ring (recordSize * b.capacity)
  cursor : t.regs.rdi = b.slot j

def recordsTrace (base : Address) (b : Layout) : Nat → List RecordShape → List Access
  | _, [] => []
  | j, shape :: rest => recordTrace base b j shape ++
      recordAdvanceTrace base ++ recordsTrace base b (j+1) rest

theorem scanRecords {os : OS} {l : Load os.profile} {s : Guest} (h : Loaded os l s)
    (rest : List Record) {j : Nat} (row : j ≤ s.layout.count)
    (index : (occupied s.layout.head s.layout.count s.layout.capacity s.slots).drop j = rest)
    {a : Cpu} (ready : Ready l.actualEntry (returnPC l) a)
    (here : a.rip = site l.actualEntry (if rest.isEmpty then 40 else 17))
    (mem : a.mem = savedMemory s.machine)
    {best : UInt64} (r : RingRegs a s.layout j rest.length best) :
    ∃ t, Walk l.actualEntry (returnPC l)
      (recordsTrace l.actualEntry s.layout j (rest.map (recordShape s.layout.space))) a t ∧
      Ready l.actualEntry (returnPC l) t ∧ t.rip = site l.actualEntry 40 ∧ t.mem = a.mem ∧
      t.regs.r9 = (rest.foldl (recordMin s.layout.space) best).toBitVec ∧ controlled a t := by
  induction rest generalizing j a best with
  | nil =>
    exact ⟨a, .nil _, ready, here, rfl, r.best, controlledRefl _⟩
  | cons packet rest ih =>
    have len := congrArg List.length index
    rw [List.length_drop, occupied_length, List.length_cons] at len
    have row' : j < s.layout.count := by omega
    have idx : j < (occupied s.layout.head s.layout.count s.layout.capacity s.slots).length := by
      rwa [occupied_length]
    rw [List.drop_eq_getElem_cons idx, occupied_get] at index
    obtain ⟨rfl, tail⟩ := List.cons.inj index
    obtain ⟨b, wb, rb, pb, mb, bv, kb, fb⟩ :=
      inspectRecord h ready here mem row' r.cursor r.space r.best
    obtain ⟨c, wc, rc, pc, mc, cv, kc, fc⟩ := nextPointer h rb pb row'
      ((kb .rdi (by simp [frameTouched])).trans r.cursor)
      ((kb .rsi (by simp [frameTouched])).trans r.start)
      ((kb .r11 (by simp [frameTouched])).trans r.finish)
    have rem : c.regs.r10 = .ofNat 64 (rest.length + 1) :=
      (kc .r10 (by simp)).trans ((kb .r10 (by simp [frameTouched])).trans r.remaining)
    obtain ⟨d, wd, rd, pd, md, dv, kd, fd⟩ := nextRecord h rc pc (by omega) rem
    have atNext : d.rip = site l.actualEntry (if rest.isEmpty then 40 else 17) := by
      cases rest <;> simpa using pd
    have kept : Kept a d [.rdi, .r10, .rax, .r9, .rcx, .rbx] :=
      keptCompose (keepMore kb (by simp [frameTouched])) (keptCompose
        (keepMore kc (by simp)) (keepMore kd (by simp)))
    have new : RingRegs d s.layout (j+1) rest.length
        (recordMin s.layout.space best (s.layout.record s.slots j)) := by
      refine ⟨(kept .r8 (by simp)).trans r.space, ?_, dv, ?_, ?_, ?_⟩
      · exact (kd .r9 (by simp)).trans ((kc .r9 (by simp)).trans bv)
      · exact (kept .rsi (by simp)).trans r.start
      · exact (kept .r11 (by simp)).trans r.finish
      · exact (kd .rdi (by simp)).trans cv
    have dm := md.trans (mc.trans mb)
    obtain ⟨t, wt, rt, pt, mt, tv, ft⟩ := ih (by omega) tail rd atNext (dm.trans mem) new
    refine ⟨t, ?_, rt, pt, mt.trans dm, tv, controlledTrans fb (controlledTrans fc (controlledTrans fd ft))⟩
    simpa [recordsTrace, List.append_assoc, recordAdvanceTrace, Layout.record] using
      wb.append (wc.append (wd.append wt))

end Quic.CryptoUnacked.X86_64
