import Proofs.QuicV3RISCV64State
import Proofs.QuicCloseTimerRISCV64Prefix

noncomputable section
namespace Quic.V3.RVBody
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
variable {vs : List Address} {i k j : Nat}

open Quic.Lookup.RVBody (viewEq)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

theorem loadWord (c : Call) (st : stable c.g s)
    (imm : BitVec 12) (rs : regidx) (rd : regidx) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (scope : canRead c.g (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0)
    (dest : (wX_bits rd (mappedBytes (mapping c.g s) (pointer+sign_extend (m := 64) imm) 8)).run s =
      .ok () t) :
    (execute_LOAD imm rs rd false 8).run s = .ok (.Retire_Success ()) t := by
  obtain ⟨ram,unmasked,_⟩ := c.grants.loads s st _ 8 scope
  obtain ⟨status, mode, atStatus, mp, translation⟩ := c.grants.translation s st
  have user := (c.grants.controls s st).2.2.2.1
  have access := registerWordRead rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : Address, extend_value false v = v from
    fun v => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  simp only [run_bind, dest, run_pure, RETIRE_SUCCESS]


def write (c : Call) (s : RAMMachine) (i : Nat) (r : Register) (v : RegisterType r) :=
  setReg (setReg (phase c s i) r v) .PC (atByte c.g.d.a.entry i)

theorem quiet {j i fall : Nat} {r : Register} {v : RegisterType r} {op : instruction}
    (hj : j < (sites).length) (off : (sites)[j].offset = i)
    (site : i ∈ Linked.offsets .linuxRV)
    (inc : i + (if isRVC (halfword i) then 2 else 4) = fall)
    (dec : (sites)[j].decoded = op)
    (empty : ∀ pc s, observe pc i s = (pc,Option.none,Option.none))
    (ok : scratch r)
    (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry i)) (h : Kept c s)
    (effect : (executeBody op).run (phase c s fall) =
      .ok (.Retire_Success ()) (setReg (phase c s fall) r v))
    (nr : Register.nextPC ≠ r := by decide) :
    Route c s [ev c.g.d.a i] (write c s fall r v) ∧ Kept c (write c s fall r v) := by
  refine ⟨tick (i := i) (t := setReg (phase c s fall) r v) j hj off site pc h.st fall inc _
      ?_ ?_ ?_ (by rw [dec];exact effect) ((read_put_other _ _ _ _ nr).trans (read_put _ _ _)),
    (((h.phaseAt _).set r v ok).set .PC _ (by simp [scratch]))⟩
  · simp only [ev,empty]
  · unfold ev;intro a n bad;cases bad
  · unfold ev;intro a n bad;cases bad


theorem start (c : Call) :
    ∃ t, Route c c.g.s (blocks c.g.d.a).enter t ∧ Ready c t [] 3 c.g.d.a.first := by
  let a := c.g.d.a
  let s := c.g.s
  let q := write c s 4 .x5 (num a.first)
  let u := write c q 6 .x11 (num a.stop)
  let v := write c u 8 .x6 3
  have h := (initial c).kept
  have pc : s.regs.get? .PC = some (atByte a.entry 0) := by simpa [atByte] using c.grants.pc
  have b : s.regs.get? .x11 = some a.bounds := c.grants.bounds
  have one : Route c s [load a 0 a.bounds 8] q ∧ Kept c q := by
    let z := phase c s 4
    have good := h.phaseAt 4
    have rd : (rX_bits (.Regidx 11)).run z = .ok a.bounds z := by
      have ptr : z.regs.get? .x11 = some a.bounds := (read_put_other _ _ _ _ (by decide)).trans b
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
    refine ⟨tick (i := 0) (t := setReg z .x5 (num a.first)) 0 (by decide) rfl
      (by decide) pc h.st 4 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
      ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
      (good.set .x5 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
    · unfold observe load reg;rw [b];rfl
    · intro x n eq
      change some (a.bounds,8) = some (x,n) at eq
      cases eq
      exact .inl ⟨rfl,.inl rfl⟩
    · have addr : a.bounds + sign_extend (m := 64) (0 : BitVec 12) = a.bounds := BitVec.add_zero _
      exact loadWord c good.st 0 _ (.Regidx 5) _ rd
        (by rw [addr];exact .inl ⟨rfl,.inl rfl⟩) (by rw [addr];exact c.g.d.aligned.2.1) (by
          rw [addr]
          have e : mappedBytes (mapping c.g z) a.bounds 8 = num a.first := c.grants.image.first
          rw [e];rfl)
  have bq : q.regs.get? .x11 = some a.bounds := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,b]
  have two : Route c q [load a 4 (a.bounds+8) 8] u ∧ Kept c u := by
    let z := phase c q 6
    have good := one.2.phaseAt 6
    have rd : (rX_bits (.Regidx 11)).run z = .ok a.bounds z := by
      have ptr : z.regs.get? .x11 = some a.bounds := (read_put_other _ _ _ _ (by decide)).trans bq
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
    refine ⟨tick (i := 4) (t := setReg z .x11 (num a.stop)) 1 (by decide) rfl
      (by decide) (read_put _ _ _) one.2.st 6 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
      ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
      (good.set .x11 _ (by simp [scratch])).set .PC _ (by simp [scratch])⟩
    · change (atByte c.g.d.a.entry 4,some (((q.regs.get? .x11).getD 0)+8,8),none) = load a 4 (a.bounds+8) 8
      rw [bq];rfl
    · intro x n eq
      change some (a.bounds+8,8) = some (x,n) at eq
      cases eq
      exact .inl ⟨rfl,.inr (.inl rfl)⟩
    · have addr : a.bounds + sign_extend (m := 64) (8 : BitVec 12) = a.bounds+8 := rfl
      have align : (a.bounds+8).toNat % 8 = 0 := by
        have size : a.bounds.toNat + 16 ≤ 2^64 := c.g.d.bounds
        have al : a.bounds.toNat % 8 = 0 := c.g.d.aligned.2.1
        have loc : (a.bounds+8).toNat = a.bounds.toNat + 8 := disp (n := 8) (by omega)
        omega
      exact loadWord c good.st 8 _ (.Regidx 11) _ rd
        (by rw [addr];exact .inl ⟨rfl,.inr (.inl rfl)⟩) (by rw [addr];exact align) (by
          rw [addr]
          have e : mappedBytes (mapping c.g z) (a.bounds+8) 8 = num a.stop := c.grants.image.stop
          rw [e];rfl)
  have three : Route c u [ev a 6] v ∧ Kept c v := by
    refine quiet (i := 6) (j := 2) (fall := 8) (r := .x6) (op := .C_LI (3,.Regidx 6))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) (read_put _ _ _) two.2 ?_
    exact add_immediate 3 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live : Live c v [] := ⟨three.2,by intro i h;cases h⟩
  refine ⟨v,(one.1.append two.1).append three.1,⟨⟨live,rfl,Nat.le_refl _,c.g.d.ordered,
    ?_,?_,?_,?_,?_⟩,read_put _ _ _⟩⟩
  all_goals simp (disch := decide) only [v,u,q,write,phase,setReg,read_put,read_put_other]
  · exact c.grants.packet
  all_goals try rfl
  simpa [Args.slot,atByte] using c.grants.output

end Quic.V3.RVBody
