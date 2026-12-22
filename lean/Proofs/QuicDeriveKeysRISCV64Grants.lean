import Proofs.QuicDeriveKeysRISCV64Ready

noncomputable section
namespace Quic.DeriveKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

variable {k : Part} {done other : List UInt8}

theorem Ready.spEq (r : Ready p base s u k done) : stackPointer u = stack s := by
  have sp : u.regs.get? .x2 = some (stack s) := r.sp
  simp [stackPointer,sp]

theorem Ready.linkEq (r : Ready p base s u k done) : link u = offset base (phase k) := by
  simp [link,r.ra]

theorem Ready.args (r : Ready p base s u k done) :
    Quic.ExpandLabel.RISCV64.pointers u = Quic.DeriveKeys.args (pointers base s) k := by
  simp only [Quic.ExpandLabel.RISCV64.pointers,r.secret,r.label,r.length,r.ctx,r.cnt,r.size,r.out,
    Option.getD_some]
  rfl

theorem Ready.low (r : Ready p base s u k done) : Quic.ExpandLabel.RISCV64.bottom u = bottom s := by
  rw [Quic.ExpandLabel.RISCV64.bottom,r.spEq,stack,BitVec.sub_sub];rfl

theorem Ready.writes {i : Nat} (r : Ready p base s u k done) :
    Quic.ExpandLabel.RISCV64.writes p u i → extra p s i := by
  unfold Quic.ExpandLabel.RISCV64.writes
  rw [r.low,r.args]
  rintro (w|⟨j,hj,eq⟩)
  · exact .inl w
  · change j < (BitVec.ofNat 64 k.length).toNat at hj
    rw [show (BitVec.ofNat 64 k.length).toNat = k.length by cases k <;> decide] at hj
    have fit : k.start+k.length ≤ 48 := by cases k <;> decide
    refine .inr ⟨k.start+j,by omega,?_⟩
    change (p.physical (offset (dstPtr s) k.start + BitVec.ofNat 64 j)).toNat = i at eq
    rw [addOffset] at eq
    exact eq

theorem Ready.entry (r : Ready p base s u k done) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.ExpandLabel.RISCV64.Entry p (expandPC base) u perm := by
  have b := g k u r.frame r.spEq r.args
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
  · rw [args];exact r.out
  · rw [r.spEq,stackNat e];have := e.lower;have := e.spAligned;omega
  · rw [r.spEq,stackNat e];have := e.lower;omega
  · have := e.extent
    have fit : phase k ≤ 112 := by cases k <;> decide
    have even : phase k % 2 = 0 := by cases k <;> decide
    rw [r.linkEq,offset,offset_nat _ _ (by omega)]
    have := e.aligned;omega
  · rw [r.low,args];exact e.inputs.narrow (by decide) k

theorem Ready.visible (r : Ready p base s u k done) {x z : RAMMachine} (q : Ready p base x z k other)
    (pub : Public s x) : Quic.ExpandLabel.RISCV64.Public p u z := by
  unfold Quic.ExpandLabel.RISCV64.Public
  rw [r.spEq,q.spEq,r.linkEq,q.linkEq,r.args,q.args,pointers,pointers,pub.2.1,pub.2.2.1,stack,stack,pub.1]
  exact ⟨rfl,rfl,rfl⟩

end Quic.DeriveKeys.RISCV64
