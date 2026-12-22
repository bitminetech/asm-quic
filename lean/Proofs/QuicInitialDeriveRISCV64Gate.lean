import Proofs.QuicInitialDeriveWindow
import Proofs.QuicInitialDeriveRISCV64Issued

noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}


theorem hiSlot (s : RAMMachine) (i : Nat) : atByte (bottom s) (1632 + 8 * i) = slot s i := by
  rw [← plus,stackAt];rfl

theorem ForExpand.low (r : ForExpand p base s t side ra done) :
    Quic.ExpandLabel.RISCV64.bottom t = atByte (bottom s) 112 := by
  rw [Quic.ExpandLabel.RISCV64.bottom,r.pointer,← stackAt]
  unfold atByte;bv_omega

theorem Issued.align (r : Issued p base s t ra done) (e : Entry p base s perm) :
    (stackPointer t).toNat%16 = 0 := by rw [r.pointer];exact (floor e).aligned

theorem Issued.room (r : Issued p base s t ra done) (e : Entry p base s perm) (le : i ≤ 1632) :
    i ≤ (stackPointer t).toNat := by
  rw [r.pointer,stackNat e];have := e.lower;omega

theorem ForExpand.entry (r : ForExpand p base s t side ra done) (e : Entry p base s perm)
    (g : Grants p base s perm) (le : done.length ≤ 96) (even : ra%2=0) :
    Quic.ExpandLabel.RISCV64.Entry p (expandPC base) t perm := by
  have h := g.expand t (r.available le) side r.args
  have al : (expandPC base).toNat % 4 = 0 := by
    have := e.aligned
    simp [expandPC,BitVec.toNat_sub]
    omega
  refine ⟨r.pc,al,h.extent,h.before,h.loaded,h.code,r.init,by rw [r.pointer];exact r.sp,
    ?_,?_,?_,?_,?_,?_,?_,r.align e,r.room e (by decide),by rw [r.returnEq];exact addEven e even,?_,
    h.unique,h.contiguous,h.controls,h.fetchRAM,h.readProfile,
    h.reads,h.stores,h.shaAlign,h.shaEnd,h.shaLoaded,
    h.shaSep,h.routines,h.lease,h.stackRead,h.stackWrite,
    h.outputWrite,h.imageRead,h.textExecute,h.imageReadOnly⟩
  · obtain ⟨v,z⟩ := r.init .x10 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x11 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x12 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x13 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x14 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x15 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · obtain ⟨v,z⟩ := r.init .x16 (by decide) (by decide) (by decide)
    simp only [Quic.ExpandLabel.RISCV64.pointers,z,Option.getD_some]
  · rw [r.low,r.args,← hiSlot,← hiSlot]
    exact (riscvLayout (total e)).expandArgs e.buffers side

theorem ForDerive.low (r : ForDerive p base s t side ra done) :
    Quic.DeriveKeys.RISCV64.bottom t = bottom s := by
  rw [Quic.DeriveKeys.RISCV64.bottom,r.pointer,← stackAt]
  unfold atByte;bv_omega

theorem ForDerive.dest (r : ForDerive p base s t side ra done) :
    Quic.DeriveKeys.RISCV64.dstPtr t = atByte (dst s) side.start := congrArg Quic.DeriveKeys.Args.dst r.args

theorem ForDerive.entry (r : ForDerive p base s t side ra done) (e : Entry p base s perm)
    (g : Grants p base s perm) (le : done.length ≤ 96) (even : ra%2=0) :
    Quic.DeriveKeys.RISCV64.Entry p (derivePC base) t perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (derivePC base) t perm := by
  obtain ⟨b,grant⟩ := g.derive t (r.available le) side r.args
  have al : (derivePC base).toNat%4 = 0 := by
    have := e.aligned
    simp [derivePC,BitVec.toNat_sub]
    omega
  refine ⟨⟨r.pc,al,b.extent,b.loaded,b.code,r.init,?_,?_,r.align e,r.room e (by decide),
    by rw [r.returnEq];exact addEven e even,b.unique,b.contiguous,b.controls,b.fetchRAM,b.readProfile,
    b.reads,b.stores,?_,?_,b.expandAlign,b.expandSep,b.stackAlias⟩,grant⟩
  · rw [r.pointer];exact r.sp
  · rw [r.dest,atByte,BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat]
    have := e.dstAligned
    cases side <;> simp [Side.start] <;> omega
  · rw [r.low,r.args,← hiSlot]
    exact (riscvLayout (total e)).deriveArgs e.buffers side
  · rw [r.args];exact packetLabels (r.progress.pool e.buffers le e.literal)

#print axioms ForExpand.entry
#print axioms ForDerive.entry
end Quic.InitialDerive.RISCV64
