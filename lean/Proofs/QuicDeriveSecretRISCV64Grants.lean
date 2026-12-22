import Proofs.QuicDeriveSecretRISCV64Setup

noncomputable section
namespace Quic.DeriveSecret.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

theorem Ready.spEq (r : Ready p base s t u) : stackPointer u = stack s := by
  simp [stackPointer,r.sp]

theorem Ready.linkEq (r : Ready p base s t u) : link u = offset base 66 := by
  simp [link,r.ra]

theorem Ready.args (r : Ready p base s t u) :
    Quic.ExpandLabel.RISCV64.pointers u = expandArgs (pointers s) := by
  simp only [Quic.ExpandLabel.RISCV64.pointers,r.secret,r.label,r.length,r.ctx,r.cnt,r.size,r.dst,
    Option.getD_some]
  rfl

theorem Ready.low (r : Ready p base s t u) : Quic.ExpandLabel.RISCV64.bottom u = bottom s := by
  rw [Quic.ExpandLabel.RISCV64.bottom,r.spEq,stack,BitVec.sub_sub];rfl

theorem Ready.writes (r : Ready p base s t u) :
    Quic.ExpandLabel.RISCV64.writes p u = extra p s := by
  unfold Quic.ExpandLabel.RISCV64.writes
  rw [r.low,r.args];rfl

theorem Ready.entry (r : Ready p base s t u) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.ExpandLabel.RISCV64.Entry p (expandPC base) u perm := by
  have b := g u r.frame r.spEq r.args
  have args := r.args
  refine ⟨r.pc,e.expandAlign,b.extent,b.before,b.loaded,b.code,r.init,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    b.unique,b.contiguous,b.controls,b.fetchRAM,b.readProfile,b.reads,b.stores,b.shaAlign,b.shaEnd,
    b.shaLoaded,b.shaSep,b.routines,b.lease,b.stackRead,b.stackWrite,b.outputWrite,b.imageRead,
    b.textExecute,b.imageReadOnly⟩
  · rw [r.spEq];exact r.sp
  · rw [args];exact r.secret
  · rw [args];exact r.label
  · rw [args];exact r.length
  · rw [args];exact r.ctx
  · rw [args];exact r.cnt
  · rw [args];exact r.size
  · rw [args];exact r.dst
  · rw [r.spEq,stackNat e];have := e.lower;have := e.spAligned;omega
  · rw [r.spEq,stackNat e];have := e.lower;omega
  · have := e.extent
    rw [r.linkEq,offset,offset_nat _ _ (by omega)]
    have := e.aligned;omega
  · rw [r.low,args];exact narrow e.inputs (by decide)

theorem Ready.visible (r : Ready p base s t u) {x y z : RAMMachine} (q : Ready p base x y z)
    (pub : Public p s x) : Quic.ExpandLabel.RISCV64.Public p u z := by
  unfold Quic.ExpandLabel.RISCV64.Public
  rw [r.spEq,q.spEq,r.linkEq,q.linkEq,r.args,q.args,pub.2.2.2.2,stack,stack,pub.1]
  exact ⟨rfl,rfl,rfl⟩

end Quic.DeriveSecret.RISCV64
