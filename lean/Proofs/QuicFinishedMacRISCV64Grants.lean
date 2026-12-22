import Proofs.QuicFinishedMacRISCV64Setup
import Expected.QuicFinishedMacRISCV64Supply
import Proofs.QuicFinishedMacMemory

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem Ready.spEq (r : Ready p base s u) : stackPointer u = stack s := by
  have sp : u.regs.get? .x2 = some (stack s) := r.held.sp
  simp [stackPointer,sp]

theorem Ready.linkEq (r : Ready p base s u) : link u = offset base 88 := by
  simp [link,r.ra]

theorem Ready.args (r : Ready p base s u) :
    Quic.ExpandLabel.RISCV64.pointers u = expandArgs (pointers base s) := by
  have r10 : u.regs.get? .x10 = some (secret s) := r.key
  have r11 : u.regs.get? .x11 = some (base+14647) := r.literal
  have r12 : u.regs.get? .x12 = some (8) := r.len
  have r13 : u.regs.get? .x13 = some (0) := r.ctx
  have r14 : u.regs.get? .x14 = some (0) := r.cnt
  have r15 : u.regs.get? .x15 = some (32) := r.size
  have r16 : u.regs.get? .x16 = some (offset (bottom s) 1656) := r.dst
  simp only [Quic.ExpandLabel.RISCV64.pointers,r10,r11,r12,r13,r14,r15,r16,Option.getD_some]
  rfl

theorem Ready.low (r : Ready p base s u) : Quic.ExpandLabel.RISCV64.bottom u = bottom s := by
  rw [Quic.ExpandLabel.RISCV64.bottom,r.spEq,stack,BitVec.sub_sub];rfl

theorem Ready.entry (r : Ready p base s u) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.ExpandLabel.RISCV64.Entry p (expandPC base) u perm := by
  have b := g.expand u r.frame r.spEq r.args
  have args := r.args
  have al : (expandPC base).toNat % 4 = 0 := by
    have := e.aligned
    simp [expandPC,BitVec.toNat_sub]
    omega
  refine ⟨r.pc,al,b.extent,b.before,b.loaded,b.code,r.held.init,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    b.unique,b.contiguous,b.controls,b.fetchRAM,b.readProfile,b.reads,b.stores,b.shaAlign,b.shaEnd,
    b.shaLoaded,b.shaSep,b.routines,b.lease,b.stackRead,b.stackWrite,b.outputWrite,b.imageRead,
    b.textExecute,b.imageReadOnly⟩
  · rw [r.spEq];exact r.held.sp
  · rw [args];exact r.key
  · rw [args];exact r.literal
  · rw [args];exact r.len
  · rw [args];exact r.ctx
  · rw [args];exact r.cnt
  · rw [args];exact r.size
  · rw [args];exact r.dst
  · rw [r.spEq,stackNat e];have := e.lower;have := e.spAligned;omega
  · rw [r.spEq,stackNat e];have := e.lower;omega
  · rw [r.linkEq];exact addEven e (by decide)
  · rw [r.low,args]
    have shrink {a n} (h : Quic.ExpandLabel.Span (bottom s) 1920 a n) :
        Quic.ExpandLabel.Span (bottom s) 1520 a n :=
      ⟨h.bound,fun x hit bad => h.apart x hit ⟨bad.1,by have := bad.2; omega⟩⟩
    refine ⟨by change 8 ≤ 32;decide,by change 0 ≤ 32;decide,by change 32 ≤ 64;decide,shrink e.buffers.secret,shrink e.buffers.literal,?_,?_⟩
    · change Quic.ExpandLabel.Span (bottom s) 1520 0 0
      exact ⟨by decide,fun _ hit => by unfold within at hit;omega⟩
    · change Quic.ExpandLabel.Span (bottom s) 1520 (atByte (bottom s) 1656) 32
      have idx := (total e).index (i:=1656) (by decide)
      have := (total e).fits
      refine ⟨by omega,?_⟩
      unfold within
      intros
      omega

theorem Ready.visible (r : Ready p base s t) (q : Ready p base z w)
    (pub : Public p s z) : Quic.ExpandLabel.RISCV64.Public p t w := by
  refine ⟨?_,?_,r.linkEq.trans q.linkEq.symm⟩
  · rw [r.spEq,q.spEq,stack,stack,pub.1]
  · rw [r.args,q.args]
    simp only [expandArgs,pointers,bottom,pub.1,pub.2.1]

end Quic.FinishedMac.RISCV64
