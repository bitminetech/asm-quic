import Proofs.QuicInstallKeysRISCV64Ready
noncomputable section
namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Direction} {done : List UInt8}


theorem Ready.spEq (r : Ready p base s u k done) : stackPointer u = stack s := by
  have sp : u.regs.get? .x2 = some (stack s) := r.sp
  simp [stackPointer,sp]

theorem Ready.linkEq (r : Ready p base s u k done) : link u = offset base (phase k) := by
  simp [link,r.ra]


theorem Ready.params (r : Ready p base s t k done) :
    Quic.DeriveKeys.RISCV64.pointers (childPC base) t = args (pointers base s) (view p s).byteAt k := by
  simp only [Quic.DeriveKeys.RISCV64.pointers,Quic.DeriveKeys.RISCV64.srcPtr,
    Quic.DeriveKeys.RISCV64.dstPtr,r.secret,r.out,Option.getD_some]
  rfl

theorem Ready.low (r : Ready p base s t k done) : Quic.DeriveKeys.RISCV64.bottom t = bottom s := by
  rw [Quic.DeriveKeys.RISCV64.bottom,r.spEq,stack,BitVec.sub_sub];rfl

theorem Ready.dst (r : Ready p base s t k done) :
    Quic.DeriveKeys.RISCV64.dstPtr t = atByte (flagsAt s) k.start :=
  congrArg Quic.DeriveKeys.Args.dst r.params

theorem Ready.writes {i : Nat} (r : Ready p base s t k done) :
    Quic.DeriveKeys.RISCV64.writes p t i → extra p s i := by
  unfold Quic.DeriveKeys.RISCV64.writes Quic.DeriveKeys.RISCV64.outer Quic.DeriveKeys.RISCV64.extra
  rw [r.low,r.dst]
  rintro (⟨j,hj,eq⟩|⟨j,hj,eq⟩|⟨j,hj,eq⟩)
  · refine .inl ⟨1520+j,by omega,?_⟩
    have slot : Quic.DeriveKeys.RISCV64.stack t = offset (bottom s) 1520 := by
      rw [Quic.DeriveKeys.RISCV64.stack,r.spEq,stack,bottom,offset,BitVec.sub_sub,
        BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
    rw [slot,addOffset] at eq
    exact eq
  · exact .inl ⟨j,by omega,eq⟩
  · right;left
    have start : k.start = 272 + (k.start - 272) := by cases k <;> decide
    have fit : k.start ≤ 320 := by cases k <;> decide
    refine ⟨k.start - 272 + j,by omega,?_⟩
    change (p.physical (atByte (atByte (flagsAt s) k.start) j)).toNat = i at eq
    rw [Quic.HkdfExtract.plus] at eq
    change (p.physical (atByte (atByte (flagsAt s) 272) (k.start - 272 + j))).toNat = i
    rw [Quic.HkdfExtract.plus,← Nat.add_assoc,← start]
    exact eq

theorem Ready.entry (r : Ready p base s t k done) (e : Entry p base s perm)
    (g : Grants p base s perm) (atPos : 272 + done.length = k.start) :
    Quic.DeriveKeys.RISCV64.Entry p (childPC base) t perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (childPC base) t perm := by
  obtain ⟨b,grant⟩ := g k t r.frame r.spEq r.params
  have fit : phase k ≤ 78 := by cases k <;> decide
  have even : phase k % 2 = 0 := by cases k <;> decide
  refine ⟨⟨r.pc,e.childAlign,b.extent,b.loaded,b.code,r.init,?_,?_,?_,?_,?_,b.unique,
    b.contiguous,b.controls,b.fetchRAM,b.readProfile,b.reads,b.stores,?_,?_,b.expandAlign,
    b.expandSep,b.stackAlias⟩,grant⟩
  · rw [r.spEq];exact r.sp
  · rw [r.dst];exact e.padding k
  · rw [r.spEq,stackNat e];have := e.lower;have := e.spAligned;omega
  · rw [r.spEq,stackNat e];have := e.lower;omega
  · have := e.extent
    rw [r.linkEq,offset,offset_nat _ _ (by omega)]
    have := e.aligned;omega
  · rw [r.low,r.params];exact e.inputs.call (by decide) _ _
  · rw [r.params]
    have bound : k.start ≤ 320 := by cases k <;> decide
    exact r.progress.labels e.inputs (by omega) e.labels k

theorem Ready.visible {x y : RAMMachine} {other} (r : Ready p base s t k done)
    (q : Ready p base x y k other) (pub : Public p s x) : Quic.DeriveKeys.RISCV64.Public t y := by
  obtain ⟨sp,c,i,l,h,_,val⟩ := pub
  have same : pointers base s = pointers base x := by simp only [pointers,c,i,l,h]
  have value : role (pointers base s) (view p s).byteAt = role (pointers base x) (view p x).byteAt := val
  have params := r.params
  unfold args at params
  rw [value,same] at params
  have eq := params.trans q.params.symm
  refine ⟨?_,congrArg Quic.DeriveKeys.Args.secret eq,congrArg Quic.DeriveKeys.Args.dst eq,
    r.linkEq.trans q.linkEq.symm⟩
  rw [r.spEq,q.spEq,stack,stack,sp]

end Quic.InstallKeys.RISCV64
