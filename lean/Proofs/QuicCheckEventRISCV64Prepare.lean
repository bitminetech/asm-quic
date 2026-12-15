import Proofs.QuicCheckEventRISCV64State
import Proofs.QuicCloseTimerRISCV64Prefix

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



theorem Live.writeReg (h : Live c s) (i : Nat) (r : Register) (v : RegisterType r)
    (ok : scratch r) (tmp : r ≠ .x2 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12) :
    Live c (write c s i r v) := by
  refine ⟨((h.kept.phaseAt i).set r v ok).set .PC _ (by simp [scratch]),?_,h.lr,?_,?_,?_⟩
  all_goals
    have ⟨u,w,y,z⟩ := tmp
    simp (disch := first | decide | exact Ne.symm u | exact Ne.symm w | exact Ne.symm y | exact Ne.symm z)
      only [write,phase,setReg,read_put_other,h.sp,h.event,h.room,h.output]

theorem roomValue (h : Live c s) : wordsAt c s c.g.d.a.room = num c.g.d.a.count := by
  have eq : wordsAt c s c.g.d.a.room = wordsAt c c.g.s c.g.d.a.room := by
    apply viewEq
    intro j hj
    simp only [mapping,mappedRead]
    rw [h.kept.footprint (c.g.physical (atByte c.g.d.a.room j)).toNat (c.grants.code c.g.d.a.header (by simp) _
      (member c.g.d.room (i := j) hj))]
  exact eq.trans c.grants.image.room

theorem fieldValue (h : Live c s) {i : Nat} (fits : i+8 ≤ c.g.d.a.count) :
    wordsAt c s (atByte c.g.d.a.event i) = field c i := by
  unfold field fields bounded
  rw [if_pos (show i + 8 ≤ (args model c).count from fits)]
  change wordsAt c s (atByte c.g.d.a.event i) = wordsAt c c.g.s (atByte c.g.d.a.event i)
  apply viewEq
  intro j hj
  simp only [mapping,mappedRead]
  apply Eq.symm
  apply congrArg (fun x : Option (BitVec 8) => x.getD 0)
  apply h.kept.footprint
  apply c.grants.code c.g.d.a.bytes (by simp)
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact member c.g.d.event (i := i+j) (by change i+j < c.g.d.a.count;omega)

end Quic.CheckEvent.RVBody
