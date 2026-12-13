import Proofs.QuicDerSigPutRISCV64Trace
import Proofs.QuicDerSigPutRISCV64Result
import Proofs.QuicDerSigPutBaseline

set_option maxRecDepth 3500
set_option maxHeartbeats 6000000

noncomputable section

namespace Quic.DerSigPut.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.DerIntPut (Access address callReturn region slice)
open Quic.DerIntPut.RISCV64 (Guest liveByte reg view mappedWordAgrees)
open Quic.Put24.Contract (Load)

private theorem traceShape (p : Public) :
    traceRV p =
      startTrace p.entry (p.stackBase .linuxRV) ++
      Quic.DerIntPut.traceRV (integerKey .linuxRV p false 18) ++
      middleTrace p.entry (p.stackBase .linuxRV) ++
      Quic.DerIntPut.traceRV (integerKey .linuxRV p true 38) ++
      finishTrace p.entry (p.stackBase .linuxRV) p.dst p.written := by
  simp only [traceRV, startTrace, middleTrace, finishTrace, List.cons_append, List.nil_append, List.append_assoc]

structure Verified (l : Load .linuxRV) (s t : Guest) : Prop where
  run : registered.run l s (traceRV (key l s)) t
  status : reg t.machine .x10 = 0
  abi : registered.abi l s t
  loadedCalls : registered.mappedCalls l s (traceRV (key l s)) t
  safe : ∀ e ∈ traceRV (key l s), Safe (key l s) e
  bounded : (traceRV (key l s)).length ≤ 576
  result : ∃ m, PairBytes s (key l s) m ∧ t.machine.mem = (signatureMemory s (key l s) m).mem

theorem witness {l : Load .linuxRV} {s : Guest} (e : Loaded l s) : ∃ t, Verified l s t := by
  let p := key l s
  obtain ⟨a,b,linked⟩ := e.linked
  obtain ⟨u, start, ready, saved, stack⟩ := prologue e
  obtain ⟨t, first⟩ := invoke e linked ready
  change Called l a s u t false at first
  have savedFirst := calleeSaves e first saved
  obtain ⟨v, mid, readySecond, noWrites⟩ := middle e first ready savedFirst
  obtain ⟨z, second⟩ := invoke e linked readySecond
  change Called l b s v z true at second
  have savedSecond : SavedWords p s z.machine := by
    apply calleeSaves e second
    have same (a : Quic.Baseline.Address) : mappedBytes (view s v) a 8 =
        mappedBytes (view s t.machine) a 8 := by
      apply mappedWordAgrees s t.machine v
      intro i hi
      unfold liveByte
      rw [noWrites]
    exact ⟨(same _).trans savedFirst.first, (same _).trans savedFirst.dst,
      (same _).trans savedFirst.written, (same _).trans savedFirst.returnWord⟩
  have countR : mappedBytes (view s z.machine) (address (p.stackBase .linuxRV) 24) 8 =
      BitVec.ofNat 64 p.r.bytes := by
    have keep := calleeKeptWord e second 3 (by decide) (by decide)
    dsimp only at keep
    rw [keep]
    have same : mappedBytes (view s v) (address (p.stackBase .linuxRV) 24) 8 =
        mappedBytes (view s t.machine) (address (p.stackBase .linuxRV) 24) 8 := by
      apply mappedWordAgrees s t.machine v
      intro i hi
      unfold liveByte
      rw [noWrites]
    exact same.trans first.count
  obtain ⟨out, lastRun, pc, nextPC, status, frame, memory⟩ := finish e second savedSecond countR
  let last : Guest := {s with machine := out}
  have rk := first.loaded.geometry
  rw [first.sameKey] at rk
  have sk := second.loaded.geometry
  rw [second.sameKey] at sk
  have hr := Quic.DerIntPut.RISCV64.sourceBound a (GuestAt s u)
  rw [first.sameKey] at hr
  have hs := Quic.DerIntPut.RISCV64.sourceBound b (GuestAt s v)
  rw [second.sameKey] at hs
  have safe (x : Access) (hx : x ∈ traceRV p) : Safe p x := by
    rw [traceShape] at hx
    simp only [List.mem_append] at hx
    rcases hx with (((r | c) | m) | d) | f
    · exact prefixSafe e.geometry x r
    · exact innerSafe e.geometry false 18 (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2 hr rk x c
    · exact middleSafe e.geometry x m
    · exact innerSafe e.geometry true 38 (scalar_size (Quic.DerIntPut.length_slice _ _ 32)).2.2 hs sk x d
    · exact finishSafe e.geometry x f
  have isolated (x : Access) (hx : x ∈ traceRV p) : x.pc ≠ callReturn l := by
    intro atReturn
    have hx' := (safe x hx).1
    rw [atReturn] at hx'
    exact hx'.elim e.geometry.returnOutside.1 e.geometry.returnOutside.2
  have bounded : (traceRV p).length ≤ 576 := by
    rw [traceShape]
    simp only [List.length_append]
    have bR := Quic.DerIntPut.RISCV64.traceBound _ hr
    have bS := Quic.DerIntPut.RISCV64.traceBound _ hs
    change (Quic.DerIntPut.traceRV (integerKey .linuxRV p false 18)).length ≤ 272 at bR
    change (Quic.DerIntPut.traceRV (integerKey .linuxRV p true 38)).length ≤ 272 at bS
    rw [show (startTrace p.entry (p.stackBase .linuxRV)).length = 8 from rfl,
      show (middleTrace p.entry (p.stackBase .linuxRV)).length = 8 from rfl,
      show (finishTrace p.entry (p.stackBase .linuxRV) p.dst p.written).length = 14 from rfl]
    omega
  have full : Executes (traceRV p) s.machine last.machine := by
    rw [traceShape]
    exact (((start.append first.lifted).append mid).append second.lifted).append lastRun
  have calls : MappedCalls l s (traceRV p) last := by
    exact ⟨a, b, GuestAt s u, t, GuestAt s v, z, _, _, _, _, _, linked,
      traceShape p, start, first.loaded, first.run, mid, second.loaded, second.run, lastRun, rfl, rfl⟩
  exact ⟨last, ⟨rfl, full, pc, isolated⟩, status, ⟨pc, nextPC, frame⟩, calls,
    safe, bounded, ⟨z.machine, pairBytes e first second stack noWrites, memory⟩⟩

theorem allRuns {l : Load .linuxRV} {s t : Guest} {es : List Access}
    (entry : Loaded l s) (run : registered.run l s es t) :
    es = traceRV (key l s) ∧ Verified l s t := by
  obtain ⟨z, proof⟩ := witness entry
  obtain ⟨trace, final⟩ := run.2.1.unique proof.run.2.1 run.2.2.1 proof.run.2.2.1 run.2.2.2 proof.run.2.2.2
  have states : t = z := run.1.trans
    ((congrArg (fun m : RAMMachine => {s with machine := m}) final).trans proof.run.1.symm)
  exact ⟨trace, states.symm ▸ proof⟩

theorem linux_equal : LinuxExpected := by
  apply completed
  · intro l s t es h run
    exact (allRuns h run).2.status
  · intro l s t es h run
    have w := (allRuns h run).2
    obtain ⟨m, content, writes⟩ := w.result
    have lengths := reference_size (Quic.DerIntPut.length_slice (liveByte s s.machine) (key l s).src 64)
    have ⟨count, bytes, unaffected⟩ := memoryResult h content
    have sameView := activeView run.1 t.machine
    have sameByte : liveByte t t.machine = liveByte s t.machine := congrArg LinuxMapping.byteAt sameView
    have transferred (a : Quic.Baseline.Address) : liveByte s t.machine a =
        liveByte s (signatureMemory s (key l s) m) a := by
      unfold liveByte
      rw [writes]
    refine ⟨lengths.1, lengths.2, ?_, ?_, ?_, w.abi.2.2⟩
    · change mappedBytes (view t t.machine) _ 8 = _
      rw [sameView]
      exact (mappedWordAgrees s (signatureMemory s (key l s) m) t.machine _ 8
        (fun i hi => transferred _)).trans count
    · change slice (liveByte t t.machine) (key l s).dst
        (reference (slice (liveByte s s.machine) (key l s).src 64)).length =
          reference (slice (liveByte s s.machine) (key l s).src 64)
      rw [sameByte]
      exact (Quic.DerIntPut.slice_ext _ _ _ _ (fun i _ => transferred _)).trans bytes
    · intro a hs hw ht
      change liveByte t t.machine a = liveByte s s.machine a
      rw [sameByte]
      exact (transferred a).trans (unaffected a hs hw ht)
  · intro l s es t h run x hx
    obtain ⟨rfl, proof⟩ := allRuns h run
    have safe := proof.safe x hx
    exact ⟨safe.1, safe.2.1, safe.2.2.1⟩
  · intro l s t es h run
    exact (allRuns h run).2.abi
  · constructor
    · intro l s h
      obtain ⟨t, w⟩ := witness h
      exact ⟨_, t, w.run⟩
    · intro l s es t h run
      obtain ⟨rfl, proof⟩ := allRuns h run
      exact proof.bounded
  · intro l s es t h run
    exact (allRuns h run).1
  · intro l s es t h run
    obtain ⟨rfl, proof⟩ := allRuns h run
    exact proof.loadedCalls
  · intro l s es t h run
    obtain ⟨rfl, proof⟩ := allRuns h run
    apply List.filterMap_eq_nil_iff.mpr
    intro x hx
    exact if_pos (proof.safe x hx).2.2.2

end Quic.DerSigPut.RISCV64
