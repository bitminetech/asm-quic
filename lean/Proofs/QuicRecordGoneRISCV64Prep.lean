import Proofs.QuicRecordGoneOwnership
import Proofs.QuicRecordGoneRISCV64Advance
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat}

structure Prepared (a : Invocation) (s : RAMMachine) (i off : Nat) : Prop extends Cursor a s i off where
  stateArg : HasWord s 10 (buffers a).state
  requestArg : HasWord s 11 ((buffers a).arg .linuxRV)
  first : getLocal (buffers a) (bytes a s) 0 = offsetWord a i

structure LossArgs (a : Invocation) (s : RAMMachine) (i : Nat) : Prop
    extends Prepared a s i (callOffset .loss) where
  second : getLocal (buffers a) (bytes a s) 8 = conn a
  third : getLocal (buffers a) (bytes a s) 16 = pn a

def frameSite (a : Invocation) := if (req a).acknowledged then Site.ack else Site.loss

def decision (a : Invocation) : Nat := if (req a).acknowledged then 178 else 184

theorem ack_test (a : Invocation) :
    decide (acked a = 0) = (!(req a).acknowledged) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.not_eq_true']
  exact ack_mode a

theorem slot8 (p : Buffers) : p.arg .linuxRV + 8 = localWord p 8 :=
  local_output p

theorem slot16 (p : Buffers) : p.arg .linuxRV + 16 = localWord p 16 := by
  rw [local_arg]
  unfold localWord slot
  rw [BitVec.add_assoc];rfl

theorem fresh_view {m : Bytes} (v : View (buffers a) (arena a t) m) {old : List Nat}
    (prev : Progress (buffers a).extent (arena a a.initial) (input a) i old m) :
    Progress (buffers a).extent (arena a a.initial) (input a) i old (arena a t) :=
  progress_transport prev v

theorem cursorWord (a : Invocation) (i : Nat) :
    framePtr a i - (buffers a).state = offsetWord a i := by
  unfold framePtr;bv_omega

theorem connOffset (a : Invocation) : connection a - (buffers a).state = conn a := by
  change (buffers a).state + conn a - (buffers a).state = _
  bv_omega

theorem Cursor.writeReg (h : Cursor a s i off) (e : Loaded l a)
    {dst next : Nat} {v : Address} (ok : dst = 5 ∨ dst = 10 ∨ dst = 11 ∨ dst = 12)
    (pos : At (a := a) l (regStep l.actualEntry off s dst v) next) :
    Cursor a (regStep l.actualEntry off s dst v) i next := by
  rcases ok with rfl|rfl|rfl|rfl
  all_goals
    exact ⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),pos.frame,h.saved,h.writes⟩,
      by unfold AtSite;rw [buffer_entry e];exact pos.pc,
      regStep_keeps (h.base) (by decide) (by decide) (by decide),
      regStep_keeps (h.recPtr) (by decide) (by decide) (by decide),
      regStep_keeps (h.connPtr) (by decide) (by decide) (by decide),
      regStep_keeps (h.ack) (by decide) (by decide) (by decide),
      h.scratch.regStep,
      regStep_keeps (h.cursor) (by decide) (by decide) (by decide),
      regStep_keeps (h.remaining) (by decide) (by decide) (by decide)⟩

theorem one_sub {lhs rhs dst : Nat} (e : Loaded l a)
    (h : At (a := a) l s off) (site : off ∈ rvSites)
    (lk : ReadableReg lhs) (rk : ReadableReg rhs) (wr : WritesReg dst)
    (x y : Address) (lval : HasWord s lhs x) (rval : HasWord s rhs y)
    (op : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) =
      .RTYPE (r (BitVec.ofNat 5 rhs),r (BitVec.ofNat 5 lhs),r (BitVec.ofNat 5 dst),.SUB)) :
    let t := regStep l.actualEntry off s dst (x-y)
    Steps l.actualEntry [observe (address l.actualEntry off) off s] s t ∧
      At (a := a) l t (off + instructionWidth off) := by
  apply one_reg e h site wr
  unfold executeLeaf execute
  rw [op]
  simp only [execute_RTYPE,run_bind,stage_reads _ _ _ _ lk lval,
    stage_reads _ _ _ _ rk rval,run_pure]
  erw [xregWrite _ _ wr];rfl

end Quic.RecordGone.RISCV64