import Proofs.QuicCheckEventRISCV64Admit

noncomputable section
namespace Quic.CheckEvent.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


set_option linter.unusedSimpArgs false

variable {i j : Nat}
open Quic.CheckAddr.RISCV64 (registered)

theorem nestedRun (w : Window c.g.d i j 8) (h : Passed c i j s)
    (even : Sail.BitVec.access (atByte c.g.d.a.entry j+4) 0 = 0#1) :
    ∃ t, Route c s (addressLog c.g.d.a i) t ∧ t.regs.get? .PC = some (atByte c.g.d.a.entry j+4) ∧
      Returning c (CheckAddr.word (field c i) (field c (i+8))) t := by
  have entry := admitted w h even
  obtain ⟨t,run,result,ret,success⟩ := CheckAddr.RISCV64.fixedRun entry
  obtain ⟨pc,regs⟩ := ret
  have log : CheckAddr.RISCV64.fixedTrace (registered.publicKey w.child.nested (nested w h even)) =
      addressLog c.g.d.a i := by
    simp only [registered,w.child.callee];rfl
  rw [log] at run
  have path := Route.nested (c := c) w.chosen entry rfl rfl run (nestedInside c i)
  let v := CheckAddr.word (field c i) (field c (i+8))
  let q := patchWord s (c.g.physical c.g.d.a.output) v
  let u := t.machine
  have mem : u.mem = q.mem := by
    have eq : u.mem = (patchWord s (c.g.physical c.g.d.a.output)
        (CheckAddr.word (wordsAt c c.g.s (atByte c.g.d.a.event i))
          (wordsAt c c.g.s (atByte c.g.d.a.event i+8)))).mem := result.1
    have := w.size
    rw [eventPort,keptField (initial c) (by omega),keptField (initial c) (by omega)] at eq
    exact eq
  have f : Kept c q := h.kept.patch _ _ (outWrite c) (fun k hk =>
    .inl (member (r := c.g.d.a.result) (i := k) c.g.d.output hk))
  have kept : Kept c u := by
    refine ⟨?_,?_,?_,?_⟩
    · intro r no
      have ne (k : Register) (ok : scratch k) : r ≠ k := by rintro rfl;exact no ok
      exact (regs r (ne _ (by simp [scratch])) (ne _ (by simp [scratch]))
        (ne _ (by simp [scratch])) (ne _ (by simp [scratch])) (ne _ (by simp [scratch]))).trans
        (h.kept.regs r no)
    · intro k hk;rw [mem];exact f.footprint k hk
    · intro k out stk;rw [mem];exact f.outside k out stk
    · intro k hk;rw [mem];exact f.retains k hk
  have same : mapping c.g u = mapping c.g q := by
    have bytes : mappedRead c.g.physical u = mappedRead c.g.physical q := by
      funext x;unfold mappedRead;rw [mem]
    unfold mapping;rw [bytes]
  have height := (regs .x2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp
  refine ⟨u,path,pc.trans (by rw [w.call]),kept,height,?_,success,?_⟩
  · unfold wordsAt
    rw [same]
    exact (linkKept c s v).trans h.lr
  · unfold wordsAt
    rw [same]
    exact mappedWrite c s _ v (outWrite c)

end Quic.CheckEvent.RVBody
