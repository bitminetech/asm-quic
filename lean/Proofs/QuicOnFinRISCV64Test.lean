import Proofs.QuicOnFinRISCV64Save
import Proofs.QuicOnFinRestore
noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


theorem At.branch (h : At p base s t off) (e : Entry p base s perm)
    (r : HasWord t k x) (kr : ReadableReg k) (r2 : HasWord t j y) (kr2 : ReadableReg j) (cond : Condition) (imm : BitVec 13)
    (site : Certified off n (.BTYPE (imm,rx j,rx k,cond.op)))
    (dst : offset base off + sign_extend (m:=64) imm = offset base dest)
    (even : dest % 2 = 0) :
    let u := if cond.holds x y then jumped t (offset base (off+n)) (offset base dest)
      else skipped t (offset base (off+n))
    Path base t [observe (offset base off) off t] u ∧
      At p base s u (if cond.holds x y then dest else off+n) := by
  have f := stageFrame h (offset base (off+n))
  have br := branch_effect _ _ _ x y imm (rx k) (rx j) cond (stagePC h (offset base (off+n)))
    (stage_reads _ k _ kr r) (stage_reads _ j _ kr2 r2) dst (aligned e even) (e.controls _ f).1
  by_cases take : cond.holds x y
  · simp only [take,if_true] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,
      frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩
  · simp only [take,if_false] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,frame_put f .PC _ rfl⟩


theorem initializedSkip {next : Address} (h : Native.Initialized t) :
    Native.Initialized (skipped t next) := by
  unfold skipped stage
  repeat apply Native.initialized_put
  exact h

structure Checked (p : Placement) (base : Address) (s t : RAMMachine) (off : Nat) : Prop where
  pos : At p base s t off
  sp : HasWord t 2 (stack s)
  arg : HasWord t 19 (wire s)
  key : HasWord t 12 (secret s)
  tlsPtr : HasWord t 18 (tls s)
  init : Native.Initialized t
  slots : Slots p s t
  data : Outside (bottom s) 2112 (view p s).byteAt (view p t).byteAt

def testLog (base : Address) (s : RAMMachine) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++
  [quiet base 28,quiet base 30,quiet base 34,quiet base 38]

theorem test (e : Entry p base s perm) :
    ∃ t, Path base s (testLog base s) t ∧ Checked p base s t
      (if Quic.OnFin.length (pointers base s) = 32 then 42 else 156) := by
  obtain ⟨a,run,h⟩ := pushAll (i:=13) e (by decide)
  obtain ⟨p28,b⟩ := h.pos.addReg e (zero _) h.arg (.inl rfl) (.inr (valid 10 (by decide)))
    19 (valid 19 (by decide)) site28
  rw [show ∀ x : Address, 0+x = x from fun _ => BitVec.zero_add _] at p28 b
  obtain ⟨p30,c⟩ := b.subReg e (carried b h.stopPtr (by decide)) (carried b h.arg (by decide))
    (.inr (valid 11 (by decide))) (.inr (valid 10 (by decide))) 5 (valid 5 (by decide)) site30
  obtain ⟨p34,d⟩ := c.addi e (zero _) (.inl rfl) 6 (valid 6 (by decide)) 32 site34
  have lhs := carried d (written c (by decide)) (by decide)
  have rhs := written d (by decide)
  have dest : offset base 38 + sign_extend (m:=64) (118 : BitVec 13) = offset base 156 := by
    rw [offset,BitVec.add_assoc];rfl
  obtain ⟨p38,f⟩ := d.branch e lhs (.inr (valid 5 (by decide))) rhs (.inr (valid 6 (by decide)))
    .ne 118 site38 dest (by decide)
  have flag : Condition.ne.holds (stop s-wire s) (0 + sign_extend (m:=64) (32 : BitVec 12)) =
      decide (Quic.OnFin.length (pointers base s) ≠ 32) := by
    change decide (stop s-wire s ≠ (32 : Address)) = _
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,Quic.OnFin.length,pointers]
    exact not_congr (BitVec.toNat_inj (x:=stop s-wire s) (y:=32)).symm
  have sp := carried d (carried c (carried b h.sp (by decide)) (by decide)) (by decide)
  have arg := carried d (carried c (written b (by decide)) (by decide)) (by decide)
  have key := carried d (carried c (carried b h.keyPtr (by decide)) (by decide)) (by decide)
  have tlsPtr := carried d (carried c (carried b h.tlsPtr (by decide)) (by decide)) (by decide)
  have data : Outside (bottom s) 2112 (view p s).byteAt (view p a).byteAt :=
    fun x hx => h.same e x (fun w => hx (narrow e w))
  rw [flag] at p38 f
  by_cases ok : Quic.OnFin.length (pointers base s) = 32
  · simp only [ok,ne_eq,not_true,decide_false,Bool.false_eq_true,if_false] at p38 f
    rw [if_pos ok]
    exact ⟨_,run.trans (p28.trans (p30.trans (p34.trans p38))),f,
      sp.skip,arg.skip,key.skip,tlsPtr.skip,
      initializedSkip (initializedSet (initializedSet (initializedSet h.init))),h.slots,data⟩
  · simp only [decide_eq_true ok,if_true] at p38 f
    rw [if_neg ok]
    refine ⟨_,run.trans (p28.trans (p30.trans (p34.trans p38))),f,
      sp.jump,arg.jump,key.jump,tlsPtr.jump,?_,h.slots,data⟩
    unfold jumped stage
    repeat apply Native.initialized_put
    exact h.init

end Quic.OnFin.RISCV64
