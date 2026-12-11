import Expected.QuicSetLossTimerX86_64ProbeScan
import Proofs.QuicSetLossTimerX86_64ProbeIteration

namespace Quic.SetLossTimer.X86_64

open X86
open Quic.PTOPeriod (apart Event connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.X86_64 (address ambient)
open Quic.CloseTimer.X86_64 (subApart)

set_option maxRecDepth 4096

private theorem earlier_unset (v : Val) : earlier unset v = v := by
  have bound := v.isLt
  have max : unset.toNat = 2^64 - 1 := by decide
  unfold earlier
  rw [if_neg (by rw [max]; omega)]

private structure Part (base : Val) (s u : Cpu) (index : Fin 3) (trace : List Event) : Prop where
  steps : AllFetched base s trace u
  bounded : trace.length ≤ 72
  loc : u.rip = base + (if index.val < 2 then 101 else 243)
  live : u.ms = none
  rsp : u.regs.rsp = s.regs.rsp
  conn : u.regs.rbx = s.regs.rbx
  next : u.regs.rbp = BitVec.ofNat 64 (index.val + 1)
  candidate : u.regs.r12 = earlier (probeContribution s) s.regs.r12
  preserved : ambient u = ambient s
  frame : ∀ a n, apart a n (periodFrame s) 24 →
    ∀ i, i < n → u.mem.read (address a i) = s.mem.read (address a i)

private theorem part (base : Val) (s : Cpu) (r w x : Val → Prop)
    (entry : ProbeIterationEntry base s r w x) (index : Fin 3)
    (ix : s.regs.rbp = BitVec.ofNat 64 index.val) : ∃ trace u, Part base s u index trace := by
  obtain ⟨trace, u, run, bound, loc, live, rsp, conn, next, chosen, mem, kept⟩ :=
    probe_iteration_equal base s r w x entry
  have nextIndex : s.regs.rbp + 1 = BitVec.ofNat 64 (index.val + 1) := by
    rw [ix, BitVec.ofNat_add]
    rfl
  have decision : (s.regs.rbp + 1 : Val).toNat < 3 ↔ index.val < 2 := by
    rw [nextIndex, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := index.isLt; omega)]
    omega
  refine ⟨trace, u, ⟨run, bound, ?_, live, rsp, conn, next.trans nextIndex, ?_, kept, ?_⟩⟩
  · simpa only [decision] using loc
  · rw [chosen]
    unfold probeContribution
    by_cases eligible : probeEligible s
    · rw [if_pos eligible, if_pos eligible]
    · rw [if_neg eligible, if_neg eligible, earlier_unset]
  · intro a n frame i bounded
    rw [mem]
    exact probe_iteration_frame base s a n frame i bounded

private theorem nextEntry {base : Val} {original s u : Cpu} {trace : List Event} {index : Fin 3}
    {r w x : Val → Prop}
    (prior : ProbeIterationEntry base s r w x) (e : ProbeScanEntry base original r w x)
    (h : Part base s u index trace) (more : index.val < 2)
    (stack : s.regs.rsp = original.regs.rsp) (conn : s.regs.rbx = original.regs.rbx) :
    ProbeIterationEntry base u r w x := by
  have frame : periodFrame u = periodFrame s := by simp only [periodFrame, h.rsp]
  have lookup : LookupEntry base true u := {
    live := h.live
    pc := by rw [h.loc, if_pos more]; rfl
    timerImage := by
      rw [← prior.lookup.timerImage]
      unfold memoryImage
      apply List.map_congr_left
      intro j hj
      exact congrArg UInt8.ofBitVec
        (h.frame base image.length prior.lookup.timerFrame j (List.mem_range.mp hj))
    leafImage := by
      rw [← prior.lookup.leafImage]
      unfold Quic.Space.X86_64.memoryImage
      apply List.map_congr_left
      intro j hj
      exact congrArg UInt8.ofBitVec
        (h.frame (spaceBase base) 22 prior.lookup.leafFrame j (List.mem_range.mp hj))
    timerFrame := by simpa only [h.rsp] using prior.lookup.timerFrame
    leafFrame := by simpa only [h.rsp] using prior.lookup.leafFrame
    index := by
      unfold Quic.Space.Registered.validIndex
      rw [h.next, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    target := prior.lookup.target
    continuation := prior.lookup.continuation }
  have direction : u.flags.df = s.flags.df := congrArg (·.2.2.2.2.2) h.preserved
  let c := {u with rip := periodAt base false 0}
  have pto : PeriodEntry base false c r w x := {
    live := h.live
    pc := rfl
    timerImage := lookup.timerImage
    periodImage := by
      change Quic.PTOPeriod.X86_64.memoryImage (ptoBase base) u.mem = _
      rw [← prior.pto.periodImage]
      unfold Quic.PTOPeriod.X86_64.memoryImage
      apply List.map_congr_left
      intro j hj
      exact congrArg UInt8.ofBitVec (h.frame (ptoBase base)
        Quic.PTOPeriod.X86_64.byteImage.length prior.pto.periodFrameSeparate j (List.mem_range.mp hj))
    timerFrame := by simpa only [c, periodFrame, h.rsp] using prior.pto.timerFrame
    periodFrameSeparate := by simpa only [c, periodFrame, h.rsp] using prior.pto.periodFrameSeparate
    connFrame := by simpa only [c, periodFrame, h.rsp, h.conn] using prior.pto.connFrame
    target := prior.pto.target
    continuation := prior.pto.continuation
    codeExtent := prior.pto.codeExtent
    codeExecutable := prior.pto.codeExecutable
    canonicalCode := prior.pto.canonicalCode
    stackExtent := by simpa only [c, periodFrame, h.rsp] using prior.pto.stackExtent
    stackAligned := by simpa only [c, periodFrame, h.rsp] using prior.pto.stackAligned
    inputCanonical := by simpa only [c, h.rsp] using prior.pto.inputCanonical
    outputCanonical := by simpa only [c, h.rsp] using prior.pto.outputCanonical
    connExtent := by simpa only [c, h.conn] using prior.pto.connExtent
    inputExtent := by simpa only [c, h.rsp] using prior.pto.inputExtent
    outputExtent := by simpa only [c, h.rsp] using prior.pto.outputExtent
    directionClear := by simpa only [c, direction] using prior.pto.directionClear
    inputReadable := by simpa only [c, h.rsp] using prior.pto.inputReadable
    stackReadable := by simpa only [c, periodFrame, h.rsp] using prior.pto.stackReadable
    outputWritable := by simpa only [c, h.rsp] using prior.pto.outputWritable
    connReadable := by simpa only [c, h.conn] using prior.pto.connReadable }
  let next : Fin 3 := ⟨index.val + 1, by omega⟩
  have nextSpace : probeSpace u = probeSpace (atIndex original next) := by
    simp only [probeSpace, h.conn, conn, h.next, atIndex, next]
  refine ⟨lookup, pto, ?_, ?_, ?_, prior.tryPto, prior.skipPto, prior.again, prior.statusTarget,
    prior.ready, prior.addTarget, prior.doneTarget⟩
  · rw [nextSpace, frame]
    simpa only [periodFrame, stack] using e.allFlight next
  · rw [nextSpace, frame]
    simpa only [periodFrame, stack] using e.allSent next
  · simpa only [h.conn, frame] using prior.flagsFrame

private theorem stableContribution {base : Val} {s u : Cpu} {r w x : Val → Prop}
    (e : ProbeScanEntry base s r w x) (j : Fin 3)
    (idx : u.regs.rbp = BitVec.ofNat 64 j.val) (conn : u.regs.rbx = s.regs.rbx)
    (same : ∀ loc width, apart loc width (periodFrame s) 24 →
      ∀ i, i < width → u.mem.read (address loc i) = s.mem.read (address loc i)) :
    probeContribution u = probeContribution (atIndex s j) := by
  have word (loc : Val) (apartWord : apart loc 8 (periodFrame s) 24) :
      u.mem.readSize .q loc = s.mem.readSize .q loc := by
    apply Mem.readN_congr
    exact same loc 8 apartWord
  have field (off : Nat) (bounded : off + 8 ≤ connectionSize) :
      u.mem.readSize .q (s.regs.rbx + BitVec.ofNat 64 off) =
        s.mem.readSize .q (s.regs.rbx + BitVec.ofNat 64 off) := by
    apply word
    simpa only [periodFrame, BitVec.add_zero] using subApart e.pto.connFrame
      (i := off) (j := 0) (m := 8) (n := 24) bounded (by decide)
  have selected : probeSpace u = probeSpace (atIndex s j) := by
    simp only [probeSpace, atIndex, conn, idx]
  have tested : probeEligible u ↔ probeEligible (atIndex s j) := by
    unfold probeEligible
    rw [conn, idx, selected, word _ (e.allFlight j), word _ e.flagsFrame]
    rfl
  have origin : u.mem.readSize .q (probeSpace u + spaceSentOffset) =
      s.mem.readSize .q (probeSpace (atIndex s j) + spaceSentOffset) := by
    rw [selected]
    exact word _ (e.allSent j)
  have words : periodWords u false = periodWords (atIndex s j) false := by
    simp only [periodWords, callIndex, Bool.false_eq_true, if_false, conn, idx, atIndex]
    rw [show u.mem.readSize .q (s.regs.rbx + smoothOffset) = _ from field 0x8e0 (by decide),
      show u.mem.readSize .q (s.regs.rbx + varianceOffset) = _ from field 0x8e8 (by decide),
      show u.mem.readSize .q (s.regs.rbx + delayOffset) = _ from field 0x830 (by decide),
      show u.mem.readSize .q (s.regs.rbx + countOffset) = _ from field 0x8f8 (by decide)]
    rfl
  unfold probeContribution probeValue
  simp only [tested, origin, words]
  rfl

theorem probe_scan_equal : ProbeScanExpected := by
  intro base s r w x e
  obtain ⟨a, u, initial⟩ := part base s r w x e.toProbeIterationEntry 0 e.firstIndex
  have handshakeEntry := nextEntry e.toProbeIterationEntry e initial (by decide) rfl rfl
  obtain ⟨b, v, handshake⟩ := part base u r w x handshakeEntry 1 initial.next
  have appEntry := nextEntry handshakeEntry e handshake (by decide) initial.rsp initial.conn
  obtain ⟨c, t, application⟩ := part base v r w x appEntry 2 handshake.next
  have stackU : periodFrame u = periodFrame s := by simp only [periodFrame, initial.rsp]
  have stackV : periodFrame v = periodFrame s := by simp only [periodFrame, handshake.rsp, initial.rsp]
  have throughU := initial.frame
  have throughV : ∀ p n, apart p n (periodFrame s) 24 →
      ∀ i, i < n → v.mem.read (address p i) = s.mem.read (address p i) := by
    intro p n separate i bounded
    exact (handshake.frame p n (stackU.symm ▸ separate) i bounded).trans (throughU p n separate i bounded)
  refine ⟨a ++ b ++ c, t, (initial.steps.append handshake.steps).append application.steps,
    ?_, application.loc, application.live, application.rsp.trans (handshake.rsp.trans initial.rsp),
    application.conn.trans (handshake.conn.trans initial.conn), application.next, ?_,
    application.preserved.trans (handshake.preserved.trans initial.preserved), ?_⟩
  · simp only [List.length_append]
    have := initial.bounded
    have := handshake.bounded
    have := application.bounded
    omega
  · have initialValue := stableContribution (u := s) e 0 e.firstIndex rfl (fun _ _ _ _ _ => rfl)
    have handshakeValue := stableContribution e 1 initial.next initial.conn throughU
    have appValue := stableContribution e 2 handshake.next (handshake.conn.trans initial.conn) throughV
    rw [application.candidate, handshake.candidate, initial.candidate, e.initialMinimum,
      initialValue, handshakeValue, appValue]
    unfold probeMinimum
    have minimum : earlier (probeContribution (atIndex s 0)) unset = probeContribution (atIndex s 0) := by
      unfold earlier
      split
      · rfl
      · rename_i tooLarge
        have max : unset.toNat = 2^64 - 1 := by decide
        have upper := (probeContribution (atIndex s 0)).isLt
        rw [BitVec.toNat_eq]
        omega
    rw [minimum]
  · intro p n separate i bounded
    exact (application.frame p n (stackV.symm ▸ separate) i bounded).trans (throughV p n separate i bounded)

end Quic.SetLossTimer.X86_64
